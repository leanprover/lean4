// Lean compiler output
// Module: Lean.Elab.PreDefinition.Structural.BRecOn
// Imports: public import Lean.Util.HasConstCache public import Lean.Meta.PProdN public import Lean.Meta.Match.MatcherApp.Transform public import Lean.Elab.PreDefinition.Structural.Basic public import Lean.Elab.PreDefinition.Structural.RecArgInfo import Init.Data.Nat.Order import Init.Data.Order.Lemmas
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_RecArgInfo_pickIndicesMajor(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_zetaReduce(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVars(lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
extern lean_object* l_Lean_Core_instMonadTraceCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadTraceOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_pure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfPure___redArg(lean_object*);
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Meta_withLocalDeclsD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Meta_instAddMessageContextMetaM;
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_inferArgumentTypesN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_PProdN_packLambdas___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_Positions_mapMwith___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_addTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_Elab_Structural_Positions_numIndices(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getRecAppSyntax_x3f(lean_object*);
lean_object* l_Lean_mkMData(lean_object*, lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_arity(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getMotivePos(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_numAlts(lean_object*);
uint8_t l_Lean_isCasesOnRecursor(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_Elab_Structural_recArgHasLooseBVarsAt(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_MatcherApp_addArg_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_MatcherApp_altNumParams(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_MatcherApp_toExpr(lean_object*);
struct lean_results_1 l_Lean_Elab_ensureNoRecFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_HasConstCache_containsUnsafe(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_withLocalDeclNoLocalInstanceUpdate___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_IndGroupInfo_brecOnName(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_PProdN_projM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_arrowDomainsN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
extern lean_object* l_Lean_Elab_Structural_instInhabitedRecArgInfo_default;
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Meta_check___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mapErrorImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_IndGroupInfo_numMotives(lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "toBelow failed"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_searchPProd___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PProd"};
static const lean_object* l_Lean_Elab_Structural_searchPProd___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_searchPProd___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_Structural_searchPProd___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_Elab_Structural_searchPProd___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Structural_searchPProd___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Structural_searchPProd___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Structural_searchPProd___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_Elab_Structural_searchPProd___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Structural_searchPProd___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Structural_searchPProd___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Structural_searchPProd___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 14, 124, 134, 125, 191, 184, 142)}};
static const lean_object* l_Lean_Elab_Structural_searchPProd___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Structural_searchPProd___redArg___closed__3_value;
static const lean_string_object l_Lean_Elab_Structural_searchPProd___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PUnit"};
static const lean_object* l_Lean_Elab_Structural_searchPProd___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Structural_searchPProd___redArg___closed__4_value;
static const lean_string_object l_Lean_Elab_Structural_searchPProd___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Elab_Structural_searchPProd___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_Structural_searchPProd___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_searchPProd___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_searchPProd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_searchPProd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_searchPProd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "belowDict not an app:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "belowDict step 2:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "belowDict step 1:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "structural"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__2_value),LEAN_SCALAR_PTR_LITERAL(117, 73, 239, 7, 229, 151, 237, 199)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3_value;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3_value)} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__4_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "belowDict start:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__6;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "\narg:"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "C"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 87, 66, 208, 34, 24, 101, 135)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_PProdN_packLambdas___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "not type correct!"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__2;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "initial belowDict for "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__4;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofExpr, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__5_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___boxed(lean_object**);
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__6_value;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__8;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__9;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__10 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__10_value;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__11 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__11_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__12;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__13;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__14 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__14_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__15;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__16;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__4___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3_value)} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__17 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__17_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "numMotives: "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__18 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__18_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__19;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "unexpected 'below' type"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__20 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__20_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__21;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__22;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "belowType: "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__23 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__23_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__24;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Structural_toBelow_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Structural_toBelow_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_toBelow___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_toBelow___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_toBelow___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "searching IH for "};
static const lean_object* l_Lean_Elab_Structural_toBelow___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_toBelow___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Structural_toBelow___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_toBelow___lam__1___closed__1;
static const lean_string_object l_Lean_Elab_Structural_toBelow___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " in "};
static const lean_object* l_Lean_Elab_Structural_toBelow___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_Structural_toBelow___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Structural_toBelow___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_toBelow___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_toBelow___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_toBelow___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_toBelow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_toBelow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__5(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__6(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.Match.MatcherApp.Basic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.matchMatcherApp\?"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expected constructor"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__0;
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__1;
static const lean_ctor_object l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__2 = (const lean_object*)&l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "insufficient number of parameters at recursive application "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "failed to eliminate recursive application"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "unexpected matcher application alternative"};
static const lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__0 = (const lean_object*)&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__0_value;
static lean_once_cell_t l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__1;
static const lean_string_object l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "\nat application"};
static const lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__2 = (const lean_object*)&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__2_value;
static lean_once_cell_t l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__3;
static const lean_string_object l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "altNumParams: "};
static const lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__4 = (const lean_object*)&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__4_value;
static lean_once_cell_t l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__5;
static const lean_string_object l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = ", xs: "};
static const lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__6 = (const lean_object*)&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__6_value;
static lean_once_cell_t l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__7;
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "`matcherApp.addArg\?` failed"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__5;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "below before matcherApp.addArg: "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__7;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__8 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__0;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnMotive___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnMotive___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnMotive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnMotive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnF___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnF___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_mkBRecOnF___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "unexpected type of `brecOn` argument"};
static const lean_object* l_Lean_Elab_Structural_mkBRecOnF___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_mkBRecOnF___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Structural_mkBRecOnF___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_mkBRecOnF___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnF___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnF___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnF(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnF___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnConst___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Elab.PreDefinition.Structural.Basic"};
static const lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Elab.Structural.Positions.mapMwith"};
static const lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__1_value;
static const lean_string_object l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "assertion violation: positions.size = ys.size\n  "};
static const lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__3;
static const lean_string_object l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "assertion violation: positions.numIndices = xs.size\n  "};
static const lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__5;
static const lean_array_object l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Structural_mkBRecOnConst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Structural_mkBRecOnConst___lam__2___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Structural_mkBRecOnConst___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_mkBRecOnConst___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Structural_mkBRecOnConst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_mkBRecOnConst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnConst(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_inferBRecOnFTypes___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_inferBRecOnFTypes___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_inferBRecOnFTypes___lam__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_inferBRecOnFTypes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "brecOn is type incorrect"};
static const lean_object* l_Lean_Elab_Structural_inferBRecOnFTypes___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_inferBRecOnFTypes___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Structural_inferBRecOnFTypes___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_inferBRecOnFTypes___closed__1;
static lean_once_cell_t l_Lean_Elab_Structural_inferBRecOnFTypes___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_inferBRecOnFTypes___closed__2;
static lean_once_cell_t l_Lean_Elab_Structural_inferBRecOnFTypes___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_inferBRecOnFTypes___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_inferBRecOnFTypes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_inferBRecOnFTypes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_mkBRecOnApp___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "mkBRecOnApp: Could not find "};
static const lean_object* l_Lean_Elab_Structural_mkBRecOnApp___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_mkBRecOnApp___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Structural_mkBRecOnApp___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_mkBRecOnApp___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnApp___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnApp___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0_spec__0(lean_object* v_msgData_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_object* v___x_7_; lean_object* v_env_8_; uint8_t v___x_9_; lean_object* v_env_10_; lean_object* v___x_11_; lean_object* v_toCold_12_; lean_object* v_mctx_13_; lean_object* v_lctx_14_; lean_object* v_options_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v_tag_18_; 
v___x_7_ = lean_st_ref_get(v___y_5_);
v_env_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc_ref(v_env_8_);
lean_dec(v___x_7_);
v___x_9_ = 0;
v_env_10_ = l_Lean_Environment_setRecordingDeps(v_env_8_, v___x_9_);
v___x_11_ = lean_st_ref_get(v___y_3_);
v_toCold_12_ = lean_ctor_get(v___y_4_, 0);
v_mctx_13_ = lean_ctor_get(v___x_11_, 0);
lean_inc_ref(v_mctx_13_);
lean_dec(v___x_11_);
v_lctx_14_ = lean_ctor_get(v___y_2_, 2);
v_options_15_ = lean_ctor_get(v_toCold_12_, 2);
lean_inc_ref(v_options_15_);
lean_inc_ref(v_lctx_14_);
v___x_16_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_16_, 0, v_env_10_);
lean_ctor_set(v___x_16_, 1, v_mctx_13_);
lean_ctor_set(v___x_16_, 2, v_lctx_14_);
lean_ctor_set(v___x_16_, 3, v_options_15_);
v___x_17_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_msgData_1_);
v_tag_18_ = 0;
struct lean_results_1 _res = {v___x_17_, v_tag_18_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0_spec__0___boxed(lean_object* v_msgData_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0_spec__0(v_msgData_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0___redArg(lean_object* v_msg_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_ref_32_; lean_object* v___y_33_; uint8_t v___y_34_; lean_object* v___x_35_; uint8_t v_tag_36_; 
v_ref_32_ = lean_ctor_get(v___y_29_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0_spec__0(v_msg_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
lean_inc(v_ref_32_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v_ref_32_);
lean_ctor_set(v___x_35_, 1, v___y_33_);
v_tag_36_ = 1;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0___redArg___boxed(lean_object* v_msg_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0___redArg(v_msg_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
return v_res_43_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___closed__1(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___closed__0));
v___x_46_ = l_Lean_stringToMessageData(v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___closed__1);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0___redArg(v___x_52_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg___boxed(lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v_res_60_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(v_a_55_, v_a_56_, v_a_57_, v_a_58_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec(v_a_58_);
lean_dec_ref(v_a_57_);
lean_dec(v_a_56_);
lean_dec_ref(v_a_55_);
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed(lean_object* v_00_u03b1_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_){
_start:
{
return l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(v_a_62_, v_a_63_, v_a_64_, v_a_65_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___boxed(lean_object* v_00_u03b1_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
lean_object* v_res_75_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed(v_00_u03b1_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_);
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
lean_dec(v_a_73_);
lean_dec_ref(v_a_72_);
lean_dec(v_a_71_);
lean_dec_ref(v_a_70_);
return v_res_75_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0(lean_object* v_00_u03b1_76_, lean_object* v_msg_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0___redArg(v_msg_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0___boxed(lean_object* v_00_u03b1_85_, lean_object* v_msg_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0(v_00_u03b1_85_, v_msg_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
return v_res_92_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_searchPProd___redArg(lean_object* v_e_101_, lean_object* v_F_102_, lean_object* v_k_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
lean_object* v___x_109_; 
lean_inc_ref(v_e_101_);
v___x_109_ = lean_whnf(v_e_101_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
if (lean_ptr_tag(v___x_109_) == 0)
{
lean_object* v_a_110_; 
v_a_110_ = lean_ctor_get(v___x_109_, 0);
lean_inc(v_a_110_);
lean_dec_ref_known(v___x_109_, 1);
switch(lean_obj_tag(v_a_110_))
{
case 5:
{
lean_object* v_fn_111_; 
v_fn_111_ = lean_ctor_get(v_a_110_, 0);
lean_inc_ref(v_fn_111_);
if (lean_ptr_tag(v_fn_111_) == 5)
{
lean_object* v_fn_112_; 
v_fn_112_ = lean_ctor_get(v_fn_111_, 0);
if (lean_ptr_tag(v_fn_112_) == 4)
{
lean_object* v_declName_113_; 
v_declName_113_ = lean_ctor_get(v_fn_112_, 0);
lean_inc(v_declName_113_);
if (lean_obj_tag(v_declName_113_) == 1)
{
lean_object* v_pre_114_; 
v_pre_114_ = lean_ctor_get(v_declName_113_, 0);
if (lean_obj_tag(v_pre_114_) == 0)
{
lean_object* v_arg_115_; lean_object* v_arg_116_; lean_object* v_str_117_; lean_object* v___x_118_; uint8_t v___x_119_; 
v_arg_115_ = lean_ctor_get(v_a_110_, 1);
lean_inc_ref(v_arg_115_);
lean_dec_ref_known(v_a_110_, 2);
v_arg_116_ = lean_ctor_get(v_fn_111_, 1);
lean_inc_ref(v_arg_116_);
lean_dec_ref_known(v_fn_111_, 2);
v_str_117_ = lean_ctor_get(v_declName_113_, 1);
lean_inc_ref(v_str_117_);
lean_dec_ref_known(v_declName_113_, 2);
v___x_118_ = ((lean_object*)(l_Lean_Elab_Structural_searchPProd___redArg___closed__0));
v___x_119_ = lean_string_dec_eq(v_str_117_, v___x_118_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_120_ = ((lean_object*)(l_Lean_Elab_Structural_searchPProd___redArg___closed__1));
v___x_121_ = lean_string_dec_eq(v_str_117_, v___x_120_);
lean_dec_ref(v_str_117_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; 
lean_dec_ref(v_arg_116_);
lean_dec_ref(v_arg_115_);
lean_inc(v_a_107_);
lean_inc_ref(v_a_106_);
lean_inc(v_a_105_);
lean_inc_ref(v_a_104_);
v___x_122_ = lean_apply_7(v_k_103_, v_e_101_, v_F_102_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_122_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_122_);
lean_dec_ref(v___x_122_);
return _res;
}
else
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___y_126_; uint8_t v___y_127_; 
lean_dec_ref(v_e_101_);
v___x_123_ = ((lean_object*)(l_Lean_Elab_Structural_searchPProd___redArg___closed__2));
v___x_124_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_F_102_);
v___x_125_ = l_Lean_Expr_proj___override(v___x_123_, v___x_124_, v_F_102_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_105_, v_a_107_);
v___y_126_ = _res.v0;
v___y_127_ = _res.v1;
}
if (v___y_127_ == 0)
{
lean_object* v___y_128_; uint8_t v___y_129_; 
lean_inc_ref(v_k_103_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_searchPProd___redArg(v_arg_116_, v___x_125_, v_k_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
v___y_128_ = _res.v0;
v___y_129_ = _res.v1;
}
if (v___y_129_ == 0)
{
lean_dec(v___y_126_);
lean_dec_ref(v_arg_115_);
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
struct lean_results_1 _res = {v___y_128_, v___y_129_};
return _res;
}
else
{
uint8_t v___x_130_; 
v___x_130_ = l_Lean_Exception_isInterrupt(v___y_128_);
if (v___x_130_ == 0)
{
uint8_t v___x_131_; 
lean_inc(v___y_128_);
v___x_131_ = l_Lean_Exception_isRuntime(v___y_128_);
if (v___x_131_ == 0)
{
lean_object* v___y_132_; uint8_t v___y_133_; 
lean_dec(v___y_128_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_126_, v_a_105_, v_a_107_);
v___y_132_ = _res.v0;
v___y_133_ = _res.v1;
}
if (v___y_133_ == 0)
{
lean_object* v___x_134_; lean_object* v___x_135_; 
lean_dec(v___y_132_);
v___x_134_ = lean_unsigned_to_nat(1u);
v___x_135_ = l_Lean_Expr_proj___override(v___x_123_, v___x_134_, v_F_102_);
v_e_101_ = v_arg_115_;
v_F_102_ = v___x_135_;
goto _start;
}
else
{
uint8_t v_tag_138_; 
lean_dec_ref(v_arg_115_);
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
v_tag_138_ = 1;
struct lean_results_1 _res = {v___y_132_, v_tag_138_};
return _res;
}
}
else
{
lean_dec(v___y_126_);
lean_dec_ref(v_arg_115_);
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
struct lean_results_1 _res = {v___y_128_, v___y_129_};
return _res;
}
}
else
{
lean_dec(v___y_126_);
lean_dec_ref(v_arg_115_);
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
struct lean_results_1 _res = {v___y_128_, v___y_129_};
return _res;
}
}
}
else
{
uint8_t v_tag_139_; 
lean_dec_ref(v___x_125_);
lean_dec_ref(v_arg_116_);
lean_dec_ref(v_arg_115_);
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
v_tag_139_ = 1;
struct lean_results_1 _res = {v___y_126_, v_tag_139_};
return _res;
}
}
}
else
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___y_143_; uint8_t v___y_144_; 
lean_dec_ref(v_str_117_);
lean_dec_ref(v_e_101_);
v___x_140_ = ((lean_object*)(l_Lean_Elab_Structural_searchPProd___redArg___closed__3));
v___x_141_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_F_102_);
v___x_142_ = l_Lean_Expr_proj___override(v___x_140_, v___x_141_, v_F_102_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_105_, v_a_107_);
v___y_143_ = _res.v0;
v___y_144_ = _res.v1;
}
if (v___y_144_ == 0)
{
lean_object* v___y_145_; uint8_t v___y_146_; 
lean_inc_ref(v_k_103_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_searchPProd___redArg(v_arg_116_, v___x_142_, v_k_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
v___y_145_ = _res.v0;
v___y_146_ = _res.v1;
}
if (v___y_146_ == 0)
{
lean_dec(v___y_143_);
lean_dec_ref(v_arg_115_);
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
struct lean_results_1 _res = {v___y_145_, v___y_146_};
return _res;
}
else
{
uint8_t v___x_147_; 
v___x_147_ = l_Lean_Exception_isInterrupt(v___y_145_);
if (v___x_147_ == 0)
{
uint8_t v___x_148_; 
lean_inc(v___y_145_);
v___x_148_ = l_Lean_Exception_isRuntime(v___y_145_);
if (v___x_148_ == 0)
{
lean_object* v___y_149_; uint8_t v___y_150_; 
lean_dec(v___y_145_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_143_, v_a_105_, v_a_107_);
v___y_149_ = _res.v0;
v___y_150_ = _res.v1;
}
if (v___y_150_ == 0)
{
lean_object* v___x_151_; lean_object* v___x_152_; 
lean_dec(v___y_149_);
v___x_151_ = lean_unsigned_to_nat(1u);
v___x_152_ = l_Lean_Expr_proj___override(v___x_140_, v___x_151_, v_F_102_);
v_e_101_ = v_arg_115_;
v_F_102_ = v___x_152_;
goto _start;
}
else
{
uint8_t v_tag_155_; 
lean_dec_ref(v_arg_115_);
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
v_tag_155_ = 1;
struct lean_results_1 _res = {v___y_149_, v_tag_155_};
return _res;
}
}
else
{
lean_dec(v___y_143_);
lean_dec_ref(v_arg_115_);
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
struct lean_results_1 _res = {v___y_145_, v___y_146_};
return _res;
}
}
else
{
lean_dec(v___y_143_);
lean_dec_ref(v_arg_115_);
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
struct lean_results_1 _res = {v___y_145_, v___y_146_};
return _res;
}
}
}
else
{
uint8_t v_tag_156_; 
lean_dec_ref(v___x_142_);
lean_dec_ref(v_arg_116_);
lean_dec_ref(v_arg_115_);
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
v_tag_156_ = 1;
struct lean_results_1 _res = {v___y_143_, v_tag_156_};
return _res;
}
}
}
else
{
lean_object* v___x_157_; 
lean_dec_ref_known(v_declName_113_, 2);
lean_dec_ref_known(v_fn_111_, 2);
lean_dec_ref_known(v_a_110_, 2);
lean_inc(v_a_107_);
lean_inc_ref(v_a_106_);
lean_inc(v_a_105_);
lean_inc_ref(v_a_104_);
v___x_157_ = lean_apply_7(v_k_103_, v_e_101_, v_F_102_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_157_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_157_);
lean_dec_ref(v___x_157_);
return _res;
}
}
else
{
lean_object* v___x_158_; 
lean_dec(v_declName_113_);
lean_dec_ref_known(v_fn_111_, 2);
lean_dec_ref_known(v_a_110_, 2);
lean_inc(v_a_107_);
lean_inc_ref(v_a_106_);
lean_inc(v_a_105_);
lean_inc_ref(v_a_104_);
v___x_158_ = lean_apply_7(v_k_103_, v_e_101_, v_F_102_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_158_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_158_);
lean_dec_ref(v___x_158_);
return _res;
}
}
else
{
lean_object* v___x_159_; 
lean_dec_ref_known(v_fn_111_, 2);
lean_dec_ref_known(v_a_110_, 2);
lean_inc(v_a_107_);
lean_inc_ref(v_a_106_);
lean_inc(v_a_105_);
lean_inc_ref(v_a_104_);
v___x_159_ = lean_apply_7(v_k_103_, v_e_101_, v_F_102_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_159_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_159_);
lean_dec_ref(v___x_159_);
return _res;
}
}
else
{
lean_object* v___x_160_; 
lean_dec_ref_known(v_a_110_, 2);
lean_dec_ref(v_fn_111_);
lean_inc(v_a_107_);
lean_inc_ref(v_a_106_);
lean_inc(v_a_105_);
lean_inc_ref(v_a_104_);
v___x_160_ = lean_apply_7(v_k_103_, v_e_101_, v_F_102_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_160_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_160_);
lean_dec_ref(v___x_160_);
return _res;
}
}
case 4:
{
lean_object* v_declName_161_; 
v_declName_161_ = lean_ctor_get(v_a_110_, 0);
lean_inc(v_declName_161_);
lean_dec_ref_known(v_a_110_, 2);
if (lean_obj_tag(v_declName_161_) == 1)
{
lean_object* v_pre_162_; 
v_pre_162_ = lean_ctor_get(v_declName_161_, 0);
if (lean_obj_tag(v_pre_162_) == 0)
{
lean_object* v_str_163_; lean_object* v___x_164_; uint8_t v___x_165_; 
v_str_163_ = lean_ctor_get(v_declName_161_, 1);
lean_inc_ref(v_str_163_);
lean_dec_ref_known(v_declName_161_, 2);
v___x_164_ = ((lean_object*)(l_Lean_Elab_Structural_searchPProd___redArg___closed__4));
v___x_165_ = lean_string_dec_eq(v_str_163_, v___x_164_);
if (v___x_165_ == 0)
{
lean_object* v___x_166_; uint8_t v___x_167_; 
v___x_166_ = ((lean_object*)(l_Lean_Elab_Structural_searchPProd___redArg___closed__5));
v___x_167_ = lean_string_dec_eq(v_str_163_, v___x_166_);
lean_dec_ref(v_str_163_);
if (v___x_167_ == 0)
{
lean_object* v___x_168_; 
lean_inc(v_a_107_);
lean_inc_ref(v_a_106_);
lean_inc(v_a_105_);
lean_inc_ref(v_a_104_);
v___x_168_ = lean_apply_7(v_k_103_, v_e_101_, v_F_102_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_168_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_168_);
lean_dec_ref(v___x_168_);
return _res;
}
else
{
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
lean_dec_ref(v_e_101_);
return l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(v_a_104_, v_a_105_, v_a_106_, v_a_107_);
}
}
else
{
lean_dec_ref(v_str_163_);
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
lean_dec_ref(v_e_101_);
return l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(v_a_104_, v_a_105_, v_a_106_, v_a_107_);
}
}
else
{
lean_object* v___x_173_; 
lean_dec_ref_known(v_declName_161_, 2);
lean_inc(v_a_107_);
lean_inc_ref(v_a_106_);
lean_inc(v_a_105_);
lean_inc_ref(v_a_104_);
v___x_173_ = lean_apply_7(v_k_103_, v_e_101_, v_F_102_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_173_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_173_);
lean_dec_ref(v___x_173_);
return _res;
}
}
else
{
lean_object* v___x_174_; 
lean_dec(v_declName_161_);
lean_inc(v_a_107_);
lean_inc_ref(v_a_106_);
lean_inc(v_a_105_);
lean_inc_ref(v_a_104_);
v___x_174_ = lean_apply_7(v_k_103_, v_e_101_, v_F_102_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_174_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_174_);
lean_dec_ref(v___x_174_);
return _res;
}
}
default: 
{
lean_object* v___x_175_; 
lean_dec(v_a_110_);
lean_inc(v_a_107_);
lean_inc_ref(v_a_106_);
lean_inc(v_a_105_);
lean_inc_ref(v_a_104_);
v___x_175_ = lean_apply_7(v_k_103_, v_e_101_, v_F_102_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_175_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_175_);
lean_dec_ref(v___x_175_);
return _res;
}
}
}
else
{
lean_object* v_a_176_; uint8_t v_tag_177_; 
lean_dec_ref(v_k_103_);
lean_dec_ref(v_F_102_);
lean_dec_ref(v_e_101_);
v_a_176_ = lean_ctor_get(v___x_109_, 0);
lean_inc(v_a_176_);
lean_dec_ref_known(v___x_109_, 1);
v_tag_177_ = 1;
struct lean_results_1 _res = {v_a_176_, v_tag_177_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_searchPProd___redArg___boxed(lean_object* v_e_178_, lean_object* v_F_179_, lean_object* v_k_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_){
_start:
{
lean_object* v_res_186_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_searchPProd___redArg(v_e_178_, v_F_179_, v_k_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_);
v_res_186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_186_, 0, _res.v0);
}
lean_dec(v_a_184_);
lean_dec_ref(v_a_183_);
lean_dec(v_a_182_);
lean_dec_ref(v_a_181_);
return v_res_186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_searchPProd(lean_object* v_00_u03b1_187_, lean_object* v_e_188_, lean_object* v_F_189_, lean_object* v_k_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_){
_start:
{
return l_Lean_Elab_Structural_searchPProd___redArg(v_e_188_, v_F_189_, v_k_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_searchPProd___boxed(lean_object* v_00_u03b1_198_, lean_object* v_e_199_, lean_object* v_F_200_, lean_object* v_k_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_){
_start:
{
lean_object* v_res_207_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_searchPProd(v_00_u03b1_198_, v_e_199_, v_F_200_, v_k_201_, v_a_202_, v_a_203_, v_a_204_, v_a_205_);
v_res_207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_207_, 0, _res.v0);
}
lean_dec(v_a_205_);
lean_dec_ref(v_a_204_);
lean_dec(v_a_203_);
lean_dec_ref(v_a_202_);
return v_res_207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg___lam__0(lean_object* v_k_208_, lean_object* v_b_209_, lean_object* v_c_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v___x_216_; 
lean_inc(v___y_214_);
lean_inc_ref(v___y_213_);
lean_inc(v___y_212_);
lean_inc_ref(v___y_211_);
v___x_216_ = lean_apply_7(v_k_208_, v_b_209_, v_c_210_, v___y_211_, v___y_212_, v___y_213_, v___y_214_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_216_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_216_);
lean_dec_ref(v___x_216_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg___lam__0___boxed(lean_object* v_k_217_, lean_object* v_b_218_, lean_object* v_c_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg___lam__0(v_k_217_, v_b_218_, v_c_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
return v_res_225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg(lean_object* v_type_226_, lean_object* v_k_227_, uint8_t v_cleanupAnnotations_228_, uint8_t v_whnfType_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_){
_start:
{
lean_object* v___f_235_; lean_object* v___y_236_; uint8_t v___y_237_; 
v___f_235_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_235_, 0, v_k_227_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_226_, v___f_235_, v_cleanupAnnotations_228_, v_whnfType_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_);
v___y_236_ = _res.v0;
v___y_237_ = _res.v1;
}
if (v___y_237_ == 0)
{
uint8_t v_tag_238_; 
v_tag_238_ = 0;
struct lean_results_1 _res = {v___y_236_, v_tag_238_};
return _res;
}
else
{
uint8_t v_tag_239_; 
v_tag_239_ = 1;
struct lean_results_1 _res = {v___y_236_, v_tag_239_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg___boxed(lean_object* v_type_240_, lean_object* v_k_241_, lean_object* v_cleanupAnnotations_242_, lean_object* v_whnfType_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_249_; uint8_t v_whnfType_boxed_250_; lean_object* v_res_251_; 
v_cleanupAnnotations_boxed_249_ = lean_unbox(v_cleanupAnnotations_242_);
v_whnfType_boxed_250_ = lean_unbox(v_whnfType_243_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg(v_type_240_, v_k_241_, v_cleanupAnnotations_boxed_249_, v_whnfType_boxed_250_, v___y_244_, v___y_245_, v___y_246_, v___y_247_);
v_res_251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_251_, 0, _res.v0);
}
lean_dec(v___y_247_);
lean_dec_ref(v___y_246_);
lean_dec(v___y_245_);
lean_dec_ref(v___y_244_);
return v_res_251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1(lean_object* v_00_u03b1_252_, lean_object* v_type_253_, lean_object* v_k_254_, uint8_t v_cleanupAnnotations_255_, uint8_t v_whnfType_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg(v_type_253_, v_k_254_, v_cleanupAnnotations_255_, v_whnfType_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___boxed(lean_object* v_00_u03b1_264_, lean_object* v_type_265_, lean_object* v_k_266_, lean_object* v_cleanupAnnotations_267_, lean_object* v_whnfType_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_274_; uint8_t v_whnfType_boxed_275_; lean_object* v_res_276_; 
v_cleanupAnnotations_boxed_274_ = lean_unbox(v_cleanupAnnotations_267_);
v_whnfType_boxed_275_ = lean_unbox(v_whnfType_268_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1(v_00_u03b1_264_, v_type_265_, v_k_266_, v_cleanupAnnotations_boxed_274_, v_whnfType_boxed_275_, v___y_269_, v___y_270_, v___y_271_, v___y_272_);
v_res_276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_276_, 0, _res.v0);
}
lean_dec(v___y_272_);
lean_dec_ref(v___y_271_);
lean_dec(v___y_270_);
lean_dec_ref(v___y_269_);
return v_res_276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0(lean_object* v_cls_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
lean_object* v_toCold_286_; lean_object* v_options_287_; uint8_t v_hasTrace_288_; 
v_toCold_286_ = lean_ctor_get(v___y_283_, 0);
v_options_287_ = lean_ctor_get(v_toCold_286_, 2);
v_hasTrace_288_ = lean_ctor_get_uint8(v_options_287_, sizeof(void*)*1);
if (v_hasTrace_288_ == 0)
{
uint8_t v_tag_289_; lean_object* v___x_290_; 
lean_dec(v_cls_280_);
v_tag_289_ = 0;
v___x_290_ = lean_box(v_hasTrace_288_);
struct lean_results_1 _res = {v___x_290_, v_tag_289_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_291_; lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; uint8_t v_tag_295_; lean_object* v___x_296_; 
v_inheritedTraceOptions_291_ = lean_ctor_get(v_toCold_286_, 11);
v___x_292_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__1));
v___x_293_ = l_Lean_Name_append(v___x_292_, v_cls_280_);
v___x_294_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_291_, v_options_287_, v___x_293_);
lean_dec(v___x_293_);
v_tag_295_ = 0;
v___x_296_ = lean_box(v___x_294_);
struct lean_results_1 _res = {v___x_296_, v_tag_295_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___boxed(lean_object* v_cls_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0(v_cls_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0(lean_object* v_cls_307_, lean_object* v_msg_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_){
_start:
{
lean_object* v_ref_314_; lean_object* v___y_315_; uint8_t v___y_316_; lean_object* v___x_317_; lean_object* v_traceState_318_; lean_object* v_env_319_; lean_object* v_nextMacroScope_320_; lean_object* v_ngen_321_; lean_object* v_auxDeclNGen_322_; lean_object* v_cache_323_; lean_object* v_recordedDeps_324_; lean_object* v_messages_325_; lean_object* v_infoState_326_; lean_object* v_snapshotTasks_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_355_; 
v_ref_314_ = lean_ctor_get(v___y_311_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0_spec__0(v_msg_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v___y_315_ = _res.v0;
v___y_316_ = _res.v1;
}
v___x_317_ = lean_st_ref_take(v___y_312_);
v_traceState_318_ = lean_ctor_get(v___x_317_, 4);
v_env_319_ = lean_ctor_get(v___x_317_, 0);
v_nextMacroScope_320_ = lean_ctor_get(v___x_317_, 1);
v_ngen_321_ = lean_ctor_get(v___x_317_, 2);
v_auxDeclNGen_322_ = lean_ctor_get(v___x_317_, 3);
v_cache_323_ = lean_ctor_get(v___x_317_, 5);
v_recordedDeps_324_ = lean_ctor_get(v___x_317_, 6);
v_messages_325_ = lean_ctor_get(v___x_317_, 7);
v_infoState_326_ = lean_ctor_get(v___x_317_, 8);
v_snapshotTasks_327_ = lean_ctor_get(v___x_317_, 9);
v_isSharedCheck_355_ = !lean_is_exclusive(v___x_317_);
if (v_isSharedCheck_355_ == 0)
{
v___x_329_ = v___x_317_;
v_isShared_330_ = v_isSharedCheck_355_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_snapshotTasks_327_);
lean_inc(v_infoState_326_);
lean_inc(v_messages_325_);
lean_inc(v_recordedDeps_324_);
lean_inc(v_cache_323_);
lean_inc(v_traceState_318_);
lean_inc(v_auxDeclNGen_322_);
lean_inc(v_ngen_321_);
lean_inc(v_nextMacroScope_320_);
lean_inc(v_env_319_);
lean_dec(v___x_317_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_355_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
uint64_t v_tid_331_; lean_object* v_traces_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_354_; 
v_tid_331_ = lean_ctor_get_uint64(v_traceState_318_, sizeof(void*)*1);
v_traces_332_ = lean_ctor_get(v_traceState_318_, 0);
v_isSharedCheck_354_ = !lean_is_exclusive(v_traceState_318_);
if (v_isSharedCheck_354_ == 0)
{
v___x_334_ = v_traceState_318_;
v_isShared_335_ = v_isSharedCheck_354_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_traces_332_);
lean_dec(v_traceState_318_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_354_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v___x_336_; lean_object* v___x_337_; double v___x_338_; uint8_t v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_347_; 
v___x_336_ = lean_box(0);
v___x_337_ = lean_box(0);
v___x_338_ = lean_float_of_bits(0ULL);
v___x_339_ = 0;
v___x_340_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___closed__0));
v___x_341_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_341_, 0, v_cls_307_);
lean_ctor_set(v___x_341_, 1, v___x_337_);
lean_ctor_set(v___x_341_, 2, v___x_340_);
lean_ctor_set_float(v___x_341_, sizeof(void*)*3, v___x_338_);
lean_ctor_set_float(v___x_341_, sizeof(void*)*3 + 8, v___x_338_);
lean_ctor_set_uint8(v___x_341_, sizeof(void*)*3 + 16, v___x_339_);
v___x_342_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___closed__1));
v___x_343_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_343_, 0, v___x_341_);
lean_ctor_set(v___x_343_, 1, v___y_315_);
lean_ctor_set(v___x_343_, 2, v___x_342_);
lean_inc(v_ref_314_);
v___x_344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_344_, 0, v_ref_314_);
lean_ctor_set(v___x_344_, 1, v___x_343_);
v___x_345_ = l_Lean_PersistentArray_push___redArg(v_traces_332_, v___x_344_);
if (v_isShared_335_ == 0)
{
lean_ctor_set(v___x_334_, 0, v___x_345_);
v___x_347_ = v___x_334_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v___x_345_);
lean_ctor_set_uint64(v_reuseFailAlloc_353_, sizeof(void*)*1, v_tid_331_);
v___x_347_ = v_reuseFailAlloc_353_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
lean_object* v___x_349_; 
if (v_isShared_330_ == 0)
{
lean_ctor_set(v___x_329_, 4, v___x_347_);
v___x_349_ = v___x_329_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v_env_319_);
lean_ctor_set(v_reuseFailAlloc_352_, 1, v_nextMacroScope_320_);
lean_ctor_set(v_reuseFailAlloc_352_, 2, v_ngen_321_);
lean_ctor_set(v_reuseFailAlloc_352_, 3, v_auxDeclNGen_322_);
lean_ctor_set(v_reuseFailAlloc_352_, 4, v___x_347_);
lean_ctor_set(v_reuseFailAlloc_352_, 5, v_cache_323_);
lean_ctor_set(v_reuseFailAlloc_352_, 6, v_recordedDeps_324_);
lean_ctor_set(v_reuseFailAlloc_352_, 7, v_messages_325_);
lean_ctor_set(v_reuseFailAlloc_352_, 8, v_infoState_326_);
lean_ctor_set(v_reuseFailAlloc_352_, 9, v_snapshotTasks_327_);
v___x_349_ = v_reuseFailAlloc_352_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
lean_object* v___x_350_; uint8_t v_tag_351_; 
v___x_350_ = lean_st_ref_put(v___y_312_, v___x_349_);
v_tag_351_ = 0;
struct lean_results_1 _res = {v___x_336_, v_tag_351_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___boxed(lean_object* v_cls_356_, lean_object* v_msg_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
lean_object* v_res_363_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0(v_cls_356_, v_msg_357_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v_res_363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_363_, 0, _res.v0);
}
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
lean_dec(v___y_359_);
lean_dec_ref(v___y_358_);
return v_res_363_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__1(void){
_start:
{
lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_365_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__0));
v___x_366_ = l_Lean_stringToMessageData(v___x_365_);
return v___x_366_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__3(void){
_start:
{
lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_368_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__2));
v___x_369_ = l_Lean_stringToMessageData(v___x_368_);
return v___x_369_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1(lean_object* v_a_370_, lean_object* v_C_371_, lean_object* v_cls_372_, lean_object* v___f_373_, lean_object* v_belowDict_374_, lean_object* v_F_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_){
_start:
{
lean_object* v___y_382_; lean_object* v___y_383_; lean_object* v___y_384_; lean_object* v___y_385_; lean_object* v___y_386_; lean_object* v___x_422_; 
lean_inc(v___y_379_);
lean_inc_ref(v___y_378_);
lean_inc(v___y_377_);
lean_inc_ref(v___y_376_);
v___x_422_ = lean_apply_5(v___f_373_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, lean_box(0));
if (lean_ptr_tag(v___x_422_) == 0)
{
lean_object* v_a_423_; uint8_t v___x_424_; 
v_a_423_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_a_423_);
lean_dec_ref_known(v___x_422_, 1);
v___x_424_ = lean_unbox(v_a_423_);
lean_dec(v_a_423_);
if (v___x_424_ == 0)
{
goto v___jp_395_;
}
else
{
lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___y_428_; uint8_t v___y_429_; 
v___x_425_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__3);
lean_inc_ref(v_belowDict_374_);
v___x_426_ = l_Lean_indentExpr(v_belowDict_374_);
v___x_427_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_427_, 0, v___x_425_);
lean_ctor_set(v___x_427_, 1, v___x_426_);
lean_inc(v_cls_372_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0(v_cls_372_, v___x_427_, v___y_376_, v___y_377_, v___y_378_, v___y_379_);
v___y_428_ = _res.v0;
v___y_429_ = _res.v1;
}
if (v___y_429_ == 0)
{
lean_dec(v___y_428_);
goto v___jp_395_;
}
else
{
uint8_t v_tag_430_; 
lean_dec_ref(v_F_375_);
lean_dec_ref(v_belowDict_374_);
lean_dec(v_cls_372_);
lean_dec_ref(v_a_370_);
v_tag_430_ = 1;
struct lean_results_1 _res = {v___y_428_, v_tag_430_};
return _res;
}
}
}
else
{
lean_object* v_a_431_; uint8_t v_tag_432_; 
lean_dec_ref(v_F_375_);
lean_dec_ref(v_belowDict_374_);
lean_dec(v_cls_372_);
lean_dec_ref(v_a_370_);
v_a_431_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_a_431_);
lean_dec_ref_known(v___x_422_, 1);
v_tag_432_ = 1;
struct lean_results_1 _res = {v_a_431_, v_tag_432_};
return _res;
}
v___jp_381_:
{
lean_object* v___y_387_; uint8_t v___y_388_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_382_, v_a_370_, v___y_383_, v___y_384_, v___y_385_, v___y_386_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
if (v___y_388_ == 0)
{
uint8_t v___x_389_; 
v___x_389_ = lean_unbox(v___y_387_);
lean_dec(v___y_387_);
if (v___x_389_ == 0)
{
lean_object* v___y_390_; uint8_t v___y_391_; uint8_t v_tag_392_; 
lean_dec_ref(v_F_375_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(v___y_383_, v___y_384_, v___y_385_, v___y_386_);
v___y_390_ = _res.v0;
v___y_391_ = _res.v1;
}
v_tag_392_ = 1;
struct lean_results_1 _res = {v___y_390_, v_tag_392_};
return _res;
}
else
{
uint8_t v_tag_393_; 
v_tag_393_ = 0;
struct lean_results_1 _res = {v_F_375_, v_tag_393_};
return _res;
}
}
else
{
uint8_t v_tag_394_; 
lean_dec_ref(v_F_375_);
v_tag_394_ = 1;
struct lean_results_1 _res = {v___y_387_, v_tag_394_};
return _res;
}
}
v___jp_395_:
{
if (lean_ptr_tag(v_belowDict_374_) == 5)
{
lean_object* v_fn_396_; lean_object* v_arg_397_; lean_object* v___x_398_; uint8_t v___x_399_; 
lean_dec(v_cls_372_);
v_fn_396_ = lean_ctor_get(v_belowDict_374_, 0);
lean_inc_ref(v_fn_396_);
v_arg_397_ = lean_ctor_get(v_belowDict_374_, 1);
lean_inc_ref(v_arg_397_);
lean_dec_ref_known(v_belowDict_374_, 2);
v___x_398_ = l_Lean_Expr_getAppFn(v_fn_396_);
lean_dec_ref(v_fn_396_);
v___x_399_ = lean_expr_eqv(v___x_398_, v_C_371_);
lean_dec_ref(v___x_398_);
if (v___x_399_ == 0)
{
lean_object* v___y_400_; uint8_t v___y_401_; uint8_t v_tag_402_; 
lean_dec_ref(v_arg_397_);
lean_dec_ref(v_F_375_);
lean_dec_ref(v_a_370_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(v___y_376_, v___y_377_, v___y_378_, v___y_379_);
v___y_400_ = _res.v0;
v___y_401_ = _res.v1;
}
v_tag_402_ = 1;
struct lean_results_1 _res = {v___y_400_, v_tag_402_};
return _res;
}
else
{
v___y_382_ = v_arg_397_;
v___y_383_ = v___y_376_;
v___y_384_ = v___y_377_;
v___y_385_ = v___y_378_;
v___y_386_ = v___y_379_;
goto v___jp_381_;
}
}
else
{
lean_object* v_toCold_403_; lean_object* v_options_404_; uint8_t v_hasTrace_405_; 
lean_dec_ref(v_F_375_);
lean_dec_ref(v_a_370_);
v_toCold_403_ = lean_ctor_get(v___y_378_, 0);
v_options_404_ = lean_ctor_get(v_toCold_403_, 2);
v_hasTrace_405_ = lean_ctor_get_uint8(v_options_404_, sizeof(void*)*1);
if (v_hasTrace_405_ == 0)
{
lean_dec_ref(v_belowDict_374_);
lean_dec(v_cls_372_);
return l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(v___y_376_, v___y_377_, v___y_378_, v___y_379_);
}
else
{
lean_object* v_inheritedTraceOptions_408_; lean_object* v___x_409_; lean_object* v___x_410_; uint8_t v___x_411_; 
v_inheritedTraceOptions_408_ = lean_ctor_get(v_toCold_403_, 11);
v___x_409_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__1));
lean_inc(v_cls_372_);
v___x_410_ = l_Lean_Name_append(v___x_409_, v_cls_372_);
v___x_411_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_408_, v_options_404_, v___x_410_);
lean_dec(v___x_410_);
if (v___x_411_ == 0)
{
lean_dec_ref(v_belowDict_374_);
lean_dec(v_cls_372_);
return l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(v___y_376_, v___y_377_, v___y_378_, v___y_379_);
}
else
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___y_417_; uint8_t v___y_418_; 
v___x_414_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___closed__1);
v___x_415_ = l_Lean_indentExpr(v_belowDict_374_);
v___x_416_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_414_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0(v_cls_372_, v___x_416_, v___y_376_, v___y_377_, v___y_378_, v___y_379_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
if (v___y_418_ == 0)
{
lean_dec(v___y_417_);
return l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(v___y_376_, v___y_377_, v___y_378_, v___y_379_);
}
else
{
uint8_t v_tag_421_; 
v_tag_421_ = 1;
struct lean_results_1 _res = {v___y_417_, v_tag_421_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___boxed(lean_object* v_a_433_, lean_object* v_C_434_, lean_object* v_cls_435_, lean_object* v___f_436_, lean_object* v_belowDict_437_, lean_object* v_F_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
lean_object* v_res_444_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1(v_a_433_, v_C_434_, v_cls_435_, v___f_436_, v_belowDict_437_, v_F_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_);
v_res_444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_444_, 0, _res.v0);
}
lean_dec(v___y_442_);
lean_dec_ref(v___y_441_);
lean_dec(v___y_440_);
lean_dec_ref(v___y_439_);
lean_dec_ref(v_C_434_);
return v_res_444_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2(lean_object* v_arg_447_, lean_object* v_C_448_, lean_object* v_cls_449_, lean_object* v___f_450_, lean_object* v_F_451_, lean_object* v_xs_452_, lean_object* v_belowDict_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_){
_start:
{
uint8_t v___x_459_; lean_object* v___y_460_; uint8_t v___y_461_; 
v___x_459_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_zetaReduce(v_arg_447_, v___x_459_, v___x_459_, v___x_459_, v___y_454_, v___y_455_, v___y_456_, v___y_457_);
v___y_460_ = _res.v0;
v___y_461_ = _res.v1;
}
if (v___y_461_ == 0)
{
lean_object* v___f_462_; lean_object* v___y_464_; lean_object* v___y_465_; lean_object* v___y_466_; lean_object* v___y_467_; lean_object* v___y_468_; lean_object* v___y_478_; uint8_t v___x_485_; 
lean_inc(v___y_460_);
v___f_462_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__1___boxed), 11, 4);
lean_closure_set(v___f_462_, 0, v___y_460_);
lean_closure_set(v___f_462_, 1, v_C_448_);
lean_closure_set(v___f_462_, 2, v_cls_449_);
lean_closure_set(v___f_462_, 3, v___f_450_);
v___x_485_ = l_Lean_Expr_isApp(v___y_460_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; 
lean_dec(v___y_460_);
v___x_486_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2___closed__0));
v___y_478_ = v___x_486_;
goto v___jp_477_;
}
else
{
lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_487_ = l_Lean_Expr_getAppNumArgs(v___y_460_);
v___x_488_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_487_, v___y_460_);
lean_dec(v___y_460_);
lean_dec(v___x_487_);
v___y_478_ = v___x_488_;
goto v___jp_477_;
}
v___jp_463_:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_469_ = lean_array_get_size(v___y_464_);
v___x_470_ = lean_array_get_size(v_xs_452_);
v___x_471_ = lean_nat_sub(v___x_469_, v___x_470_);
v___x_472_ = l_Array_extract___redArg(v___y_464_, v___x_471_, v___x_469_);
lean_dec_ref(v___y_464_);
v___x_473_ = l_Lean_Expr_replaceFVars(v_belowDict_453_, v_xs_452_, v___x_472_);
v___x_474_ = l_Lean_mkAppN(v_F_451_, v___x_472_);
lean_dec_ref(v___x_472_);
return l_Lean_Elab_Structural_searchPProd___redArg(v___x_473_, v___x_474_, v___f_462_, v___y_465_, v___y_466_, v___y_467_, v___y_468_);
}
v___jp_477_:
{
lean_object* v___x_479_; lean_object* v___x_480_; uint8_t v___x_481_; 
v___x_479_ = lean_array_get_size(v_xs_452_);
v___x_480_ = lean_array_get_size(v___y_478_);
v___x_481_ = lean_nat_dec_le(v___x_479_, v___x_480_);
if (v___x_481_ == 0)
{
lean_object* v___y_482_; uint8_t v___y_483_; uint8_t v_tag_484_; 
lean_dec_ref(v___y_478_);
lean_dec_ref(v___f_462_);
lean_dec_ref(v_F_451_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(v___y_454_, v___y_455_, v___y_456_, v___y_457_);
v___y_482_ = _res.v0;
v___y_483_ = _res.v1;
}
v_tag_484_ = 1;
struct lean_results_1 _res = {v___y_482_, v_tag_484_};
return _res;
}
else
{
v___y_464_ = v___y_478_;
v___y_465_ = v___y_454_;
v___y_466_ = v___y_455_;
v___y_467_ = v___y_456_;
v___y_468_ = v___y_457_;
goto v___jp_463_;
}
}
}
else
{
lean_dec_ref(v_F_451_);
lean_dec_ref(v___f_450_);
lean_dec(v_cls_449_);
lean_dec_ref(v_C_448_);
struct lean_results_1 _res = {v___y_460_, v___y_461_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2___boxed(lean_object* v_arg_489_, lean_object* v_C_490_, lean_object* v_cls_491_, lean_object* v___f_492_, lean_object* v_F_493_, lean_object* v_xs_494_, lean_object* v_belowDict_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
lean_object* v_res_501_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2(v_arg_489_, v_C_490_, v_cls_491_, v___f_492_, v_F_493_, v_xs_494_, v_belowDict_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_);
v_res_501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_501_, 0, _res.v0);
}
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
lean_dec_ref(v_belowDict_495_);
lean_dec_ref(v_xs_494_);
return v_res_501_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___closed__1(void){
_start:
{
lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_503_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___closed__0));
v___x_504_ = l_Lean_stringToMessageData(v___x_503_);
return v___x_504_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3(lean_object* v_arg_505_, lean_object* v_C_506_, lean_object* v_cls_507_, lean_object* v___f_508_, lean_object* v_belowDict_509_, lean_object* v_F_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_){
_start:
{
lean_object* v___f_516_; lean_object* v___x_521_; 
lean_inc_ref(v___f_508_);
lean_inc(v_cls_507_);
v___f_516_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2___boxed), 12, 5);
lean_closure_set(v___f_516_, 0, v_arg_505_);
lean_closure_set(v___f_516_, 1, v_C_506_);
lean_closure_set(v___f_516_, 2, v_cls_507_);
lean_closure_set(v___f_516_, 3, v___f_508_);
lean_closure_set(v___f_516_, 4, v_F_510_);
lean_inc(v___y_514_);
lean_inc_ref(v___y_513_);
lean_inc(v___y_512_);
lean_inc_ref(v___y_511_);
v___x_521_ = lean_apply_5(v___f_508_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, lean_box(0));
if (lean_ptr_tag(v___x_521_) == 0)
{
lean_object* v_a_522_; uint8_t v___x_523_; 
v_a_522_ = lean_ctor_get(v___x_521_, 0);
lean_inc(v_a_522_);
lean_dec_ref_known(v___x_521_, 1);
v___x_523_ = lean_unbox(v_a_522_);
lean_dec(v_a_522_);
if (v___x_523_ == 0)
{
lean_dec(v_cls_507_);
goto v___jp_517_;
}
else
{
lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___y_527_; uint8_t v___y_528_; 
v___x_524_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___closed__1);
lean_inc_ref(v_belowDict_509_);
v___x_525_ = l_Lean_indentExpr(v_belowDict_509_);
v___x_526_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_526_, 0, v___x_524_);
lean_ctor_set(v___x_526_, 1, v___x_525_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0(v_cls_507_, v___x_526_, v___y_511_, v___y_512_, v___y_513_, v___y_514_);
v___y_527_ = _res.v0;
v___y_528_ = _res.v1;
}
if (v___y_528_ == 0)
{
lean_dec(v___y_527_);
goto v___jp_517_;
}
else
{
uint8_t v_tag_529_; 
lean_dec_ref(v___f_516_);
lean_dec_ref(v_belowDict_509_);
v_tag_529_ = 1;
struct lean_results_1 _res = {v___y_527_, v_tag_529_};
return _res;
}
}
}
else
{
lean_object* v_a_530_; uint8_t v_tag_531_; 
lean_dec_ref(v___f_516_);
lean_dec_ref(v_belowDict_509_);
lean_dec(v_cls_507_);
v_a_530_ = lean_ctor_get(v___x_521_, 0);
lean_inc(v_a_530_);
lean_dec_ref_known(v___x_521_, 1);
v_tag_531_ = 1;
struct lean_results_1 _res = {v_a_530_, v_tag_531_};
return _res;
}
v___jp_517_:
{
uint8_t v___x_518_; 
v___x_518_ = 0;
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg(v_belowDict_509_, v___f_516_, v___x_518_, v___x_518_, v___y_511_, v___y_512_, v___y_513_, v___y_514_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___boxed(lean_object* v_arg_532_, lean_object* v_C_533_, lean_object* v_cls_534_, lean_object* v___f_535_, lean_object* v_belowDict_536_, lean_object* v_F_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3(v_arg_532_, v_C_533_, v_cls_534_, v___f_535_, v_belowDict_536_, v_F_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
return v_res_543_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__6(void){
_start:
{
lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_554_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__5));
v___x_555_ = l_Lean_stringToMessageData(v___x_554_);
return v___x_555_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__8(void){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_557_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__7));
v___x_558_ = l_Lean_stringToMessageData(v___x_557_);
return v___x_558_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux(lean_object* v_C_559_, lean_object* v_belowDict_560_, lean_object* v_arg_561_, lean_object* v_F_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_){
_start:
{
lean_object* v_cls_568_; lean_object* v___f_569_; lean_object* v___f_570_; lean_object* v___y_571_; uint8_t v___y_572_; uint8_t v___x_573_; 
v_cls_568_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3));
v___f_569_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__4));
lean_inc_ref(v_arg_561_);
v___f_570_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__3___boxed), 11, 4);
lean_closure_set(v___f_570_, 0, v_arg_561_);
lean_closure_set(v___f_570_, 1, v_C_559_);
lean_closure_set(v___f_570_, 2, v_cls_568_);
lean_closure_set(v___f_570_, 3, v___f_569_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0(v_cls_568_, v_a_563_, v_a_564_, v_a_565_, v_a_566_);
v___y_571_ = _res.v0;
v___y_572_ = _res.v1;
}
v___x_573_ = lean_unbox(v___y_571_);
lean_dec(v___y_571_);
if (v___x_573_ == 0)
{
lean_dec_ref(v_arg_561_);
return l_Lean_Elab_Structural_searchPProd___redArg(v_belowDict_560_, v_F_562_, v___f_570_, v_a_563_, v_a_564_, v_a_565_, v_a_566_);
}
else
{
lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___y_583_; uint8_t v___y_584_; 
v___x_576_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__6, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__6_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__6);
lean_inc_ref(v_belowDict_560_);
v___x_577_ = l_Lean_indentExpr(v_belowDict_560_);
v___x_578_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_578_, 0, v___x_576_);
lean_ctor_set(v___x_578_, 1, v___x_577_);
v___x_579_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__8, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__8);
v___x_580_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_580_, 0, v___x_578_);
lean_ctor_set(v___x_580_, 1, v___x_579_);
v___x_581_ = l_Lean_indentExpr(v_arg_561_);
v___x_582_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_582_, 0, v___x_580_);
lean_ctor_set(v___x_582_, 1, v___x_581_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0(v_cls_568_, v___x_582_, v_a_563_, v_a_564_, v_a_565_, v_a_566_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
lean_dec(v___y_583_);
return l_Lean_Elab_Structural_searchPProd___redArg(v_belowDict_560_, v_F_562_, v___f_570_, v_a_563_, v_a_564_, v_a_565_, v_a_566_);
}
else
{
uint8_t v_tag_587_; 
lean_dec_ref(v___f_570_);
lean_dec_ref(v_F_562_);
lean_dec_ref(v_belowDict_560_);
v_tag_587_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_587_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___boxed(lean_object* v_C_588_, lean_object* v_belowDict_589_, lean_object* v_arg_590_, lean_object* v_F_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
lean_object* v_res_597_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux(v_C_588_, v_belowDict_589_, v_arg_590_, v_F_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_);
v_res_597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_597_, 0, _res.v0);
}
lean_dec(v_a_595_);
lean_dec_ref(v_a_594_);
lean_dec(v_a_593_);
lean_dec_ref(v_a_592_);
return v_res_597_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__0(lean_object* v_t_598_, lean_object* v_x_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_){
_start:
{
uint8_t v_tag_605_; 
v_tag_605_ = 0;
struct lean_results_1 _res = {v_t_598_, v_tag_605_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__0___boxed(lean_object* v_t_606_, lean_object* v_x_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_){
_start:
{
lean_object* v_res_613_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__0(v_t_606_, v_x_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_);
v_res_613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_613_, 0, _res.v0);
}
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec_ref(v_x_607_);
return v_res_613_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1(lean_object* v_t_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_){
_start:
{
lean_object* v___f_623_; lean_object* v___x_624_; lean_object* v___y_625_; uint8_t v___y_626_; 
v___f_623_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_623_, 0, v_t_617_);
v___x_624_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_624_, v___y_620_, v___y_621_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
if (v___y_626_ == 0)
{
lean_object* v___x_627_; uint8_t v_tag_628_; 
v___x_627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_627_, 0, v___y_625_);
lean_ctor_set(v___x_627_, 1, v___f_623_);
v_tag_628_ = 0;
struct lean_results_1 _res = {v___x_627_, v_tag_628_};
return _res;
}
else
{
uint8_t v_tag_629_; 
lean_dec_ref(v___f_623_);
v_tag_629_ = 1;
struct lean_results_1 _res = {v___y_625_, v_tag_629_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1___boxed(lean_object* v_t_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_){
_start:
{
lean_object* v_res_636_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__1(v_t_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__2(lean_object* v___x_637_, lean_object* v_a_638_, lean_object* v_x_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_){
_start:
{
lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v_tag_648_; 
v___x_646_ = lean_array_set(v___y_640_, v_a_638_, v___x_637_);
v___x_647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_647_, 0, v___x_646_);
v_tag_648_ = 0;
struct lean_results_1 _res = {v___x_647_, v_tag_648_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__2___boxed(lean_object* v___x_649_, lean_object* v_a_650_, lean_object* v_x_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_){
_start:
{
lean_object* v_res_658_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__2(v___x_649_, v_a_650_, v_x_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_);
v_res_658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_658_, 0, _res.v0);
}
lean_dec(v___y_656_);
lean_dec_ref(v___y_655_);
lean_dec(v___y_654_);
lean_dec_ref(v___y_653_);
lean_dec(v_a_650_);
return v_res_658_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__3(lean_object* v___x_659_, lean_object* v_a_660_, lean_object* v_x_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_){
_start:
{
lean_object* v_snd_668_; lean_object* v_fst_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_714_; 
v_snd_668_ = lean_ctor_get(v___y_662_, 1);
v_fst_669_ = lean_ctor_get(v___y_662_, 0);
v_isSharedCheck_714_ = !lean_is_exclusive(v___y_662_);
if (v_isSharedCheck_714_ == 0)
{
v___x_671_ = v___y_662_;
v_isShared_672_ = v_isSharedCheck_714_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_snd_668_);
lean_inc(v_fst_669_);
lean_dec(v___y_662_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_714_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v_array_673_; lean_object* v_start_674_; lean_object* v_stop_675_; uint8_t v___x_676_; 
v_array_673_ = lean_ctor_get(v_snd_668_, 0);
v_start_674_ = lean_ctor_get(v_snd_668_, 1);
v_stop_675_ = lean_ctor_get(v_snd_668_, 2);
v___x_676_ = lean_nat_dec_lt(v_start_674_, v_stop_675_);
if (v___x_676_ == 0)
{
lean_object* v___x_678_; 
lean_dec_ref(v_a_660_);
lean_dec_ref(v___x_659_);
if (v_isShared_672_ == 0)
{
v___x_678_ = v___x_671_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_fst_669_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v_snd_668_);
v___x_678_ = v_reuseFailAlloc_681_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
lean_object* v___x_679_; uint8_t v_tag_680_; 
v___x_679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_679_, 0, v___x_678_);
v_tag_680_ = 0;
struct lean_results_1 _res = {v___x_679_, v_tag_680_};
return _res;
}
}
else
{
lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_710_; 
lean_inc(v_stop_675_);
lean_inc(v_start_674_);
lean_inc_ref(v_array_673_);
v_isSharedCheck_710_ = !lean_is_exclusive(v_snd_668_);
if (v_isSharedCheck_710_ == 0)
{
lean_object* v_unused_711_; lean_object* v_unused_712_; lean_object* v_unused_713_; 
v_unused_711_ = lean_ctor_get(v_snd_668_, 2);
lean_dec(v_unused_711_);
v_unused_712_ = lean_ctor_get(v_snd_668_, 1);
lean_dec(v_unused_712_);
v_unused_713_ = lean_ctor_get(v_snd_668_, 0);
lean_dec(v_unused_713_);
v___x_683_ = v_snd_668_;
v_isShared_684_ = v_isSharedCheck_710_;
goto v_resetjp_682_;
}
else
{
lean_dec(v_snd_668_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_710_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
lean_object* v___x_685_; lean_object* v___f_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_685_ = lean_array_fget_borrowed(v_array_673_, v_start_674_);
lean_inc(v___x_685_);
v___f_686_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__2___boxed), 9, 1);
lean_closure_set(v___f_686_, 0, v___x_685_);
v___x_687_ = lean_unsigned_to_nat(1u);
v___x_688_ = lean_nat_add(v_start_674_, v___x_687_);
lean_dec(v_start_674_);
if (v_isShared_684_ == 0)
{
lean_ctor_set(v___x_683_, 1, v___x_688_);
v___x_690_ = v___x_683_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v_array_673_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v___x_688_);
lean_ctor_set(v_reuseFailAlloc_709_, 2, v_stop_675_);
v___x_690_ = v_reuseFailAlloc_709_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
size_t v_sz_691_; size_t v___x_692_; lean_object* v___x_8506__overap_693_; lean_object* v___x_694_; 
v_sz_691_ = lean_array_size(v_a_660_);
v___x_692_ = ((size_t)0ULL);
v___x_8506__overap_693_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_659_, v_a_660_, v___f_686_, v_sz_691_, v___x_692_, v_fst_669_);
lean_inc(v___y_666_);
lean_inc_ref(v___y_665_);
lean_inc(v___y_664_);
lean_inc_ref(v___y_663_);
v___x_694_ = lean_apply_5(v___x_8506__overap_693_, v___y_663_, v___y_664_, v___y_665_, v___y_666_, lean_box(0));
if (lean_ptr_tag(v___x_694_) == 0)
{
lean_object* v_a_695_; lean_object* v___x_697_; uint8_t v_isShared_698_; uint8_t v_isSharedCheck_706_; 
v_a_695_ = lean_ctor_get(v___x_694_, 0);
v_isSharedCheck_706_ = !lean_is_exclusive(v___x_694_);
if (v_isSharedCheck_706_ == 0)
{
v___x_697_ = v___x_694_;
v_isShared_698_ = v_isSharedCheck_706_;
goto v_resetjp_696_;
}
else
{
lean_inc(v_a_695_);
lean_dec(v___x_694_);
v___x_697_ = lean_box(0);
v_isShared_698_ = v_isSharedCheck_706_;
goto v_resetjp_696_;
}
v_resetjp_696_:
{
lean_object* v___x_700_; 
if (v_isShared_672_ == 0)
{
lean_ctor_set(v___x_671_, 1, v___x_690_);
lean_ctor_set(v___x_671_, 0, v_a_695_);
v___x_700_ = v___x_671_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_a_695_);
lean_ctor_set(v_reuseFailAlloc_705_, 1, v___x_690_);
v___x_700_ = v_reuseFailAlloc_705_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
lean_object* v___x_702_; 
if (v_isShared_698_ == 0)
{
lean_ctor_set_tag(v___x_697_, 1);
lean_ctor_set(v___x_697_, 0, v___x_700_);
v___x_702_ = v___x_697_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v___x_700_);
v___x_702_ = v_reuseFailAlloc_704_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
uint8_t v_tag_703_; 
v_tag_703_ = 0;
struct lean_results_1 _res = {v___x_702_, v_tag_703_};
return _res;
}
}
}
}
else
{
lean_object* v_a_707_; uint8_t v_tag_708_; 
lean_dec_ref(v___x_690_);
lean_del_object(v___x_671_);
v_a_707_ = lean_ctor_get(v___x_694_, 0);
lean_inc(v_a_707_);
lean_dec_ref_known(v___x_694_, 1);
v_tag_708_ = 1;
struct lean_results_1 _res = {v_a_707_, v_tag_708_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__3___boxed(lean_object* v___x_715_, lean_object* v_a_716_, lean_object* v_x_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
lean_object* v_res_724_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__3(v___x_715_, v_a_716_, v_x_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_);
v_res_724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_724_, 0, _res.v0);
}
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
lean_dec(v___y_720_);
lean_dec_ref(v___y_719_);
return v_res_724_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__4(lean_object* v___x_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
lean_object* v_toCold_731_; lean_object* v_options_732_; uint8_t v_hasTrace_733_; 
v_toCold_731_ = lean_ctor_get(v___y_728_, 0);
v_options_732_ = lean_ctor_get(v_toCold_731_, 2);
v_hasTrace_733_ = lean_ctor_get_uint8(v_options_732_, sizeof(void*)*1);
if (v_hasTrace_733_ == 0)
{
uint8_t v_tag_734_; lean_object* v___x_735_; 
lean_dec(v___x_725_);
v_tag_734_ = 0;
v___x_735_ = lean_box(v_hasTrace_733_);
struct lean_results_1 _res = {v___x_735_, v_tag_734_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_736_; lean_object* v___x_737_; lean_object* v___x_738_; uint8_t v___x_739_; uint8_t v_tag_740_; lean_object* v___x_741_; 
v_inheritedTraceOptions_736_ = lean_ctor_get(v_toCold_731_, 11);
v___x_737_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__1));
v___x_738_ = l_Lean_Name_append(v___x_737_, v___x_725_);
v___x_739_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_736_, v_options_732_, v___x_738_);
lean_dec(v___x_738_);
v_tag_740_ = 0;
v___x_741_ = lean_box(v___x_739_);
struct lean_results_1 _res = {v___x_741_, v_tag_740_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__4___boxed(lean_object* v___x_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_){
_start:
{
lean_object* v_res_748_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__4(v___x_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_);
v_res_748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_748_, 0, _res.v0);
}
lean_dec(v___y_746_);
lean_dec_ref(v___y_745_);
lean_dec(v___y_744_);
lean_dec_ref(v___y_743_);
return v_res_748_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__2(void){
_start:
{
lean_object* v___x_751_; lean_object* v___x_752_; 
v___x_751_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__1));
v___x_752_ = l_Lean_stringToMessageData(v___x_751_);
return v___x_752_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__4(void){
_start:
{
lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_754_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__3));
v___x_755_ = l_Lean_stringToMessageData(v___x_754_);
return v___x_755_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__7(void){
_start:
{
lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_758_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__6));
v___x_759_ = l_Lean_stringToMessageData(v___x_758_);
return v___x_759_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5(lean_object* v___x_760_, lean_object* v___x_761_, lean_object* v_positions_762_, lean_object* v_a_763_, lean_object* v___x_764_, lean_object* v___x_765_, lean_object* v_k_766_, lean_object* v___x_767_, lean_object* v___x_768_, lean_object* v_toMonadRef_769_, lean_object* v___x_770_, lean_object* v___f_771_, lean_object* v_Cs_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
lean_object* v___x_778_; lean_object* v___x_8542__overap_779_; lean_object* v___x_780_; 
v___x_778_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__0));
lean_inc_ref(v_Cs_772_);
lean_inc_ref(v___x_760_);
v___x_8542__overap_779_ = l_Lean_Elab_Structural_Positions_mapMwith___redArg(v___x_760_, v___x_761_, v___x_778_, v_positions_762_, v_a_763_, v_Cs_772_);
lean_inc(v___y_776_);
lean_inc_ref(v___y_775_);
lean_inc(v___y_774_);
lean_inc_ref(v___y_773_);
v___x_780_ = lean_apply_5(v___x_8542__overap_779_, v___y_773_, v___y_774_, v___y_775_, v___y_776_, lean_box(0));
if (lean_obj_tag(v___x_780_) == 0)
{
lean_object* v_a_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___y_786_; lean_object* v___y_787_; lean_object* v___y_788_; lean_object* v___y_789_; lean_object* v___x_810_; 
v_a_781_ = lean_ctor_get(v___x_780_, 0);
lean_inc(v_a_781_);
lean_dec_ref_known(v___x_780_, 1);
v___x_782_ = l_Lean_mkAppN(v___x_764_, v_a_781_);
lean_dec(v_a_781_);
v___x_783_ = l_Subarray_copy___redArg(v___x_765_);
v___x_784_ = l_Lean_mkAppN(v___x_782_, v___x_783_);
lean_dec_ref(v___x_783_);
lean_inc(v___y_776_);
lean_inc_ref(v___y_775_);
lean_inc(v___y_774_);
lean_inc_ref(v___y_773_);
v___x_810_ = lean_apply_5(v___f_771_, v___y_773_, v___y_774_, v___y_775_, v___y_776_, lean_box(0));
if (lean_ptr_tag(v___x_810_) == 0)
{
lean_object* v_a_811_; uint8_t v___x_812_; 
v_a_811_ = lean_ctor_get(v___x_810_, 0);
lean_inc(v_a_811_);
lean_dec_ref_known(v___x_810_, 1);
v___x_812_ = lean_unbox(v_a_811_);
lean_dec(v_a_811_);
if (v___x_812_ == 0)
{
v___y_786_ = v___y_773_;
v___y_787_ = v___y_774_;
v___y_788_ = v___y_775_;
v___y_789_ = v___y_776_;
goto v___jp_785_;
}
else
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_8592__overap_824_; lean_object* v___x_825_; 
v___x_813_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__4, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__4);
lean_inc_ref(v_Cs_772_);
v___x_814_ = lean_array_to_list(v_Cs_772_);
v___x_815_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__5));
v___x_816_ = lean_box(0);
v___x_817_ = l_List_mapTR_loop___redArg(v___x_815_, v___x_814_, v___x_816_);
v___x_818_ = l_Lean_MessageData_ofList(v___x_817_);
v___x_819_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_819_, 0, v___x_813_);
lean_ctor_set(v___x_819_, 1, v___x_818_);
v___x_820_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__7, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__7_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__7);
v___x_821_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_821_, 0, v___x_819_);
lean_ctor_set(v___x_821_, 1, v___x_820_);
lean_inc_ref(v___x_784_);
v___x_822_ = l_Lean_indentExpr(v___x_784_);
v___x_823_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_823_, 0, v___x_821_);
lean_ctor_set(v___x_823_, 1, v___x_822_);
lean_inc(v___x_767_);
lean_inc_ref(v___x_770_);
lean_inc_ref(v_toMonadRef_769_);
lean_inc_ref(v___x_768_);
lean_inc_ref(v___x_760_);
v___x_8592__overap_824_ = l_Lean_addTrace___redArg(v___x_760_, v___x_768_, v_toMonadRef_769_, v___x_770_, v___x_767_, v___x_823_);
lean_inc(v___y_776_);
lean_inc_ref(v___y_775_);
lean_inc(v___y_774_);
lean_inc_ref(v___y_773_);
v___x_825_ = lean_apply_5(v___x_8592__overap_824_, v___y_773_, v___y_774_, v___y_775_, v___y_776_, lean_box(0));
if (lean_obj_tag(v___x_825_) == 0)
{
lean_dec_ref_known(v___x_825_, 1);
v___y_786_ = v___y_773_;
v___y_787_ = v___y_774_;
v___y_788_ = v___y_775_;
v___y_789_ = v___y_776_;
goto v___jp_785_;
}
else
{
lean_object* v_a_826_; uint8_t v_tag_827_; 
lean_dec_ref(v___x_784_);
lean_dec_ref(v_Cs_772_);
lean_dec_ref(v___x_770_);
lean_dec_ref(v_toMonadRef_769_);
lean_dec_ref(v___x_768_);
lean_dec(v___x_767_);
lean_dec_ref(v_k_766_);
lean_dec_ref(v___x_760_);
v_a_826_ = lean_ctor_get(v___x_825_, 0);
lean_inc(v_a_826_);
lean_dec_ref_known(v___x_825_, 1);
v_tag_827_ = 1;
struct lean_results_1 _res = {v_a_826_, v_tag_827_};
return _res;
}
}
}
else
{
lean_object* v_a_828_; uint8_t v_tag_829_; 
lean_dec_ref(v___x_784_);
lean_dec_ref(v_Cs_772_);
lean_dec_ref(v___x_770_);
lean_dec_ref(v_toMonadRef_769_);
lean_dec_ref(v___x_768_);
lean_dec(v___x_767_);
lean_dec_ref(v_k_766_);
lean_dec_ref(v___x_760_);
v_a_828_ = lean_ctor_get(v___x_810_, 0);
lean_inc(v_a_828_);
lean_dec_ref_known(v___x_810_, 1);
v_tag_829_ = 1;
struct lean_results_1 _res = {v_a_828_, v_tag_829_};
return _res;
}
v___jp_785_:
{
lean_object* v_toCold_790_; lean_object* v_options_791_; uint8_t v_hasTrace_792_; 
v_toCold_790_ = lean_ctor_get(v___y_788_, 0);
v_options_791_ = lean_ctor_get(v_toCold_790_, 2);
v_hasTrace_792_ = lean_ctor_get_uint8(v_options_791_, sizeof(void*)*1);
if (v_hasTrace_792_ == 0)
{
lean_object* v___x_793_; 
lean_dec_ref(v___x_770_);
lean_dec_ref(v_toMonadRef_769_);
lean_dec_ref(v___x_768_);
lean_dec(v___x_767_);
lean_dec_ref(v___x_760_);
lean_inc(v___y_789_);
lean_inc_ref(v___y_788_);
lean_inc(v___y_787_);
lean_inc_ref(v___y_786_);
v___x_793_ = lean_apply_7(v_k_766_, v_Cs_772_, v___x_784_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_793_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_793_);
lean_dec_ref(v___x_793_);
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_794_; lean_object* v___x_795_; lean_object* v___x_796_; uint8_t v___x_797_; 
v_inheritedTraceOptions_794_ = lean_ctor_get(v_toCold_790_, 11);
v___x_795_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__1));
lean_inc(v___x_767_);
v___x_796_ = l_Lean_Name_append(v___x_795_, v___x_767_);
v___x_797_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_794_, v_options_791_, v___x_796_);
lean_dec(v___x_796_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; 
lean_dec_ref(v___x_770_);
lean_dec_ref(v_toMonadRef_769_);
lean_dec_ref(v___x_768_);
lean_dec(v___x_767_);
lean_dec_ref(v___x_760_);
lean_inc(v___y_789_);
lean_inc_ref(v___y_788_);
lean_inc(v___y_787_);
lean_inc_ref(v___y_786_);
v___x_798_ = lean_apply_7(v_k_766_, v_Cs_772_, v___x_784_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_798_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_798_);
lean_dec_ref(v___x_798_);
return _res;
}
else
{
lean_object* v___y_799_; uint8_t v___y_800_; 
lean_inc_ref(v___x_784_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeCorrect(v___x_784_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
v___y_799_ = _res.v0;
v___y_800_ = _res.v1;
}
if (v___y_800_ == 0)
{
uint8_t v___x_801_; 
v___x_801_ = lean_unbox(v___y_799_);
lean_dec(v___y_799_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; lean_object* v___x_8565__overap_803_; lean_object* v___x_804_; 
v___x_802_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__2, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__2);
v___x_8565__overap_803_ = l_Lean_addTrace___redArg(v___x_760_, v___x_768_, v_toMonadRef_769_, v___x_770_, v___x_767_, v___x_802_);
lean_inc(v___y_789_);
lean_inc_ref(v___y_788_);
lean_inc(v___y_787_);
lean_inc_ref(v___y_786_);
v___x_804_ = lean_apply_5(v___x_8565__overap_803_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, lean_box(0));
if (lean_obj_tag(v___x_804_) == 0)
{
lean_object* v___x_805_; 
lean_dec_ref_known(v___x_804_, 1);
lean_inc(v___y_789_);
lean_inc_ref(v___y_788_);
lean_inc(v___y_787_);
lean_inc_ref(v___y_786_);
v___x_805_ = lean_apply_7(v_k_766_, v_Cs_772_, v___x_784_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_805_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_805_);
lean_dec_ref(v___x_805_);
return _res;
}
else
{
lean_object* v_a_806_; uint8_t v_tag_807_; 
lean_dec_ref(v___x_784_);
lean_dec_ref(v_Cs_772_);
lean_dec_ref(v_k_766_);
v_a_806_ = lean_ctor_get(v___x_804_, 0);
lean_inc(v_a_806_);
lean_dec_ref_known(v___x_804_, 1);
v_tag_807_ = 1;
struct lean_results_1 _res = {v_a_806_, v_tag_807_};
return _res;
}
}
else
{
lean_object* v___x_808_; 
lean_dec_ref(v___x_770_);
lean_dec_ref(v_toMonadRef_769_);
lean_dec_ref(v___x_768_);
lean_dec(v___x_767_);
lean_dec_ref(v___x_760_);
lean_inc(v___y_789_);
lean_inc_ref(v___y_788_);
lean_inc(v___y_787_);
lean_inc_ref(v___y_786_);
v___x_808_ = lean_apply_7(v_k_766_, v_Cs_772_, v___x_784_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_808_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_808_);
lean_dec_ref(v___x_808_);
return _res;
}
}
else
{
uint8_t v_tag_809_; 
lean_dec_ref(v___x_784_);
lean_dec_ref(v_Cs_772_);
lean_dec_ref(v___x_770_);
lean_dec_ref(v_toMonadRef_769_);
lean_dec_ref(v___x_768_);
lean_dec(v___x_767_);
lean_dec_ref(v_k_766_);
lean_dec_ref(v___x_760_);
v_tag_809_ = 1;
struct lean_results_1 _res = {v___y_799_, v_tag_809_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_830_; uint8_t v_tag_831_; 
lean_dec_ref(v_Cs_772_);
lean_dec_ref(v___f_771_);
lean_dec_ref(v___x_770_);
lean_dec_ref(v_toMonadRef_769_);
lean_dec_ref(v___x_768_);
lean_dec(v___x_767_);
lean_dec_ref(v_k_766_);
lean_dec_ref(v___x_765_);
lean_dec_ref(v___x_764_);
lean_dec_ref(v___x_760_);
v_a_830_ = lean_ctor_get(v___x_780_, 0);
lean_inc(v_a_830_);
lean_dec_ref_known(v___x_780_, 1);
v_tag_831_ = 1;
struct lean_results_1 _res = {v_a_830_, v_tag_831_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___boxed(lean_object** _args){
lean_object* v___x_832_ = _args[0];
lean_object* v___x_833_ = _args[1];
lean_object* v_positions_834_ = _args[2];
lean_object* v_a_835_ = _args[3];
lean_object* v___x_836_ = _args[4];
lean_object* v___x_837_ = _args[5];
lean_object* v_k_838_ = _args[6];
lean_object* v___x_839_ = _args[7];
lean_object* v___x_840_ = _args[8];
lean_object* v_toMonadRef_841_ = _args[9];
lean_object* v___x_842_ = _args[10];
lean_object* v___f_843_ = _args[11];
lean_object* v_Cs_844_ = _args[12];
lean_object* v___y_845_ = _args[13];
lean_object* v___y_846_ = _args[14];
lean_object* v___y_847_ = _args[15];
lean_object* v___y_848_ = _args[16];
lean_object* v___y_849_ = _args[17];
_start:
{
lean_object* v_res_850_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5(v___x_832_, v___x_833_, v_positions_834_, v_a_835_, v___x_836_, v___x_837_, v_k_838_, v___x_839_, v___x_840_, v_toMonadRef_841_, v___x_842_, v___f_843_, v_Cs_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_);
v_res_850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_850_, 0, _res.v0);
}
lean_dec(v___y_848_);
lean_dec_ref(v___y_847_);
lean_dec(v___y_846_);
lean_dec_ref(v___y_845_);
return v_res_850_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__0(void){
_start:
{
lean_object* v___x_851_; 
v___x_851_ = l_instMonadEIO___redArg();
return v___x_851_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1(void){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; 
v___x_852_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__0, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__0);
v___x_853_ = l_StateRefT_x27_instMonad___redArg(v___x_852_);
return v___x_853_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__8(void){
_start:
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_860_ = l_Lean_Core_instMonadTraceCoreM;
v___x_861_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__7));
v___x_862_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_861_, v___x_860_);
return v___x_862_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__9(void){
_start:
{
lean_object* v___x_863_; lean_object* v___f_864_; lean_object* v___x_865_; 
v___x_863_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__8, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__8);
v___f_864_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__6));
v___x_865_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_864_, v___x_863_);
return v___x_865_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__12(void){
_start:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; 
v___x_868_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_869_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__7));
v___x_870_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__11));
v___x_871_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_870_, v___x_869_, v___x_868_);
return v___x_871_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__13(void){
_start:
{
lean_object* v___x_872_; lean_object* v___f_873_; lean_object* v___f_874_; lean_object* v___x_875_; 
v___x_872_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__12, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__12_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__12);
v___f_873_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__6));
v___f_874_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__10));
v___x_875_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_874_, v___f_873_, v___x_872_);
return v___x_875_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__15(void){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_877_ = lean_unsigned_to_nat(37u);
v___x_878_ = l_Lean_Level_ofNat(v___x_877_);
return v___x_878_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__16(void){
_start:
{
lean_object* v___x_879_; lean_object* v___x_880_; 
v___x_879_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__15, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__15_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__15);
v___x_880_ = l_Lean_Expr_sort___override(v___x_879_);
return v___x_880_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__19(void){
_start:
{
lean_object* v___x_884_; lean_object* v___x_885_; 
v___x_884_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__18));
v___x_885_ = l_Lean_stringToMessageData(v___x_884_);
return v___x_885_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__21(void){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_887_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__20));
v___x_888_ = l_Lean_stringToMessageData(v___x_887_);
return v___x_888_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__22(void){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_889_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3));
v___x_890_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__1));
v___x_891_ = l_Lean_Name_append(v___x_890_, v___x_889_);
return v___x_891_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__24(void){
_start:
{
lean_object* v___x_893_; lean_object* v___x_894_; 
v___x_893_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__23));
v___x_894_ = l_Lean_stringToMessageData(v___x_893_);
return v___x_894_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg(lean_object* v_below_895_, lean_object* v_numIndParams_896_, lean_object* v_positions_897_, lean_object* v_k_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_){
_start:
{
lean_object* v___x_904_; lean_object* v_toApplicative_905_; lean_object* v_toFunctor_906_; lean_object* v_toSeq_907_; lean_object* v_toSeqLeft_908_; lean_object* v_toSeqRight_909_; lean_object* v___f_910_; lean_object* v___f_911_; lean_object* v___f_912_; lean_object* v___f_913_; lean_object* v___x_914_; lean_object* v___f_915_; lean_object* v___f_916_; lean_object* v___f_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v_toApplicative_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_1131_; 
v___x_904_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1);
v_toApplicative_905_ = lean_ctor_get(v___x_904_, 0);
v_toFunctor_906_ = lean_ctor_get(v_toApplicative_905_, 0);
v_toSeq_907_ = lean_ctor_get(v_toApplicative_905_, 2);
v_toSeqLeft_908_ = lean_ctor_get(v_toApplicative_905_, 3);
v_toSeqRight_909_ = lean_ctor_get(v_toApplicative_905_, 4);
v___f_910_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__2));
v___f_911_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_906_, 2);
v___f_912_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_912_, 0, v_toFunctor_906_);
v___f_913_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_913_, 0, v_toFunctor_906_);
v___x_914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_914_, 0, v___f_912_);
lean_ctor_set(v___x_914_, 1, v___f_913_);
lean_inc(v_toSeqRight_909_);
v___f_915_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_915_, 0, v_toSeqRight_909_);
lean_inc(v_toSeqLeft_908_);
v___f_916_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_916_, 0, v_toSeqLeft_908_);
lean_inc(v_toSeq_907_);
v___f_917_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_917_, 0, v_toSeq_907_);
v___x_918_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_918_, 0, v___x_914_);
lean_ctor_set(v___x_918_, 1, v___f_910_);
lean_ctor_set(v___x_918_, 2, v___f_917_);
lean_ctor_set(v___x_918_, 3, v___f_916_);
lean_ctor_set(v___x_918_, 4, v___f_915_);
v___x_919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_919_, 0, v___x_918_);
lean_ctor_set(v___x_919_, 1, v___f_911_);
v___x_920_ = l_StateRefT_x27_instMonad___redArg(v___x_919_);
v_toApplicative_921_ = lean_ctor_get(v___x_920_, 0);
v_isSharedCheck_1131_ = !lean_is_exclusive(v___x_920_);
if (v_isSharedCheck_1131_ == 0)
{
lean_object* v_unused_1132_; 
v_unused_1132_ = lean_ctor_get(v___x_920_, 1);
lean_dec(v_unused_1132_);
v___x_923_ = v___x_920_;
v_isShared_924_ = v_isSharedCheck_1131_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_toApplicative_921_);
lean_dec(v___x_920_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_1131_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v_toFunctor_925_; lean_object* v_toSeq_926_; lean_object* v_toSeqLeft_927_; lean_object* v_toSeqRight_928_; lean_object* v___x_930_; uint8_t v_isShared_931_; uint8_t v_isSharedCheck_1129_; 
v_toFunctor_925_ = lean_ctor_get(v_toApplicative_921_, 0);
v_toSeq_926_ = lean_ctor_get(v_toApplicative_921_, 2);
v_toSeqLeft_927_ = lean_ctor_get(v_toApplicative_921_, 3);
v_toSeqRight_928_ = lean_ctor_get(v_toApplicative_921_, 4);
v_isSharedCheck_1129_ = !lean_is_exclusive(v_toApplicative_921_);
if (v_isSharedCheck_1129_ == 0)
{
lean_object* v_unused_1130_; 
v_unused_1130_ = lean_ctor_get(v_toApplicative_921_, 1);
lean_dec(v_unused_1130_);
v___x_930_ = v_toApplicative_921_;
v_isShared_931_ = v_isSharedCheck_1129_;
goto v_resetjp_929_;
}
else
{
lean_inc(v_toSeqRight_928_);
lean_inc(v_toSeqLeft_927_);
lean_inc(v_toSeq_926_);
lean_inc(v_toFunctor_925_);
lean_dec(v_toApplicative_921_);
v___x_930_ = lean_box(0);
v_isShared_931_ = v_isSharedCheck_1129_;
goto v_resetjp_929_;
}
v_resetjp_929_:
{
lean_object* v___f_932_; lean_object* v___f_933_; lean_object* v___f_934_; lean_object* v___f_935_; lean_object* v___x_936_; lean_object* v___f_937_; lean_object* v___f_938_; lean_object* v___f_939_; lean_object* v___x_941_; 
v___f_932_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__4));
v___f_933_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__5));
lean_inc_ref(v_toFunctor_925_);
v___f_934_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_934_, 0, v_toFunctor_925_);
v___f_935_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_935_, 0, v_toFunctor_925_);
v___x_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_936_, 0, v___f_934_);
lean_ctor_set(v___x_936_, 1, v___f_935_);
v___f_937_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_937_, 0, v_toSeqRight_928_);
v___f_938_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_938_, 0, v_toSeqLeft_927_);
v___f_939_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_939_, 0, v_toSeq_926_);
if (v_isShared_931_ == 0)
{
lean_ctor_set(v___x_930_, 4, v___f_937_);
lean_ctor_set(v___x_930_, 3, v___f_938_);
lean_ctor_set(v___x_930_, 2, v___f_939_);
lean_ctor_set(v___x_930_, 1, v___f_932_);
lean_ctor_set(v___x_930_, 0, v___x_936_);
v___x_941_ = v___x_930_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_1128_; 
v_reuseFailAlloc_1128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1128_, 0, v___x_936_);
lean_ctor_set(v_reuseFailAlloc_1128_, 1, v___f_932_);
lean_ctor_set(v_reuseFailAlloc_1128_, 2, v___f_939_);
lean_ctor_set(v_reuseFailAlloc_1128_, 3, v___f_938_);
lean_ctor_set(v_reuseFailAlloc_1128_, 4, v___f_937_);
v___x_941_ = v_reuseFailAlloc_1128_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
lean_object* v___x_943_; 
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 1, v___f_933_);
lean_ctor_set(v___x_923_, 0, v___x_941_);
v___x_943_ = v___x_923_;
goto v_reusejp_942_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v___x_941_);
lean_ctor_set(v_reuseFailAlloc_1127_, 1, v___f_933_);
v___x_943_ = v_reuseFailAlloc_1127_;
goto v_reusejp_942_;
}
v_reusejp_942_:
{
lean_object* v___x_944_; lean_object* v_toApplicative_945_; lean_object* v_toFunctor_946_; lean_object* v_toSeq_947_; lean_object* v_toSeqLeft_948_; lean_object* v_toSeqRight_949_; lean_object* v___f_950_; lean_object* v___f_951_; lean_object* v___x_952_; lean_object* v___f_953_; lean_object* v___f_954_; lean_object* v___f_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v_toMonadRef_962_; lean_object* v___f_963_; lean_object* v___f_964_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___y_969_; lean_object* v___y_970_; lean_object* v___y_971_; lean_object* v___y_972_; lean_object* v___y_973_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v_numTypeFormers_998_; lean_object* v___x_999_; 
v___x_944_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__9, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__9_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__9);
v_toApplicative_945_ = lean_ctor_get(v___x_904_, 0);
v_toFunctor_946_ = lean_ctor_get(v_toApplicative_945_, 0);
v_toSeq_947_ = lean_ctor_get(v_toApplicative_945_, 2);
v_toSeqLeft_948_ = lean_ctor_get(v_toApplicative_945_, 3);
v_toSeqRight_949_ = lean_ctor_get(v_toApplicative_945_, 4);
lean_inc_ref_n(v_toFunctor_946_, 2);
v___f_950_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_950_, 0, v_toFunctor_946_);
v___f_951_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_951_, 0, v_toFunctor_946_);
v___x_952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_952_, 0, v___f_950_);
lean_ctor_set(v___x_952_, 1, v___f_951_);
lean_inc(v_toSeqRight_949_);
v___f_953_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_953_, 0, v_toSeqRight_949_);
lean_inc(v_toSeqLeft_948_);
v___f_954_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_954_, 0, v_toSeqLeft_948_);
lean_inc(v_toSeq_947_);
v___f_955_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_955_, 0, v_toSeq_947_);
v___x_956_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_956_, 0, v___x_952_);
lean_ctor_set(v___x_956_, 1, v___f_910_);
lean_ctor_set(v___x_956_, 2, v___f_955_);
lean_ctor_set(v___x_956_, 3, v___f_954_);
lean_ctor_set(v___x_956_, 4, v___f_953_);
v___x_957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_957_, 0, v___x_956_);
lean_ctor_set(v___x_957_, 1, v___f_911_);
v___x_958_ = l_StateRefT_x27_instMonad___redArg(v___x_957_);
v___x_959_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_959_, 0, lean_box(0));
lean_closure_set(v___x_959_, 1, lean_box(0));
lean_closure_set(v___x_959_, 2, v___x_958_);
v___x_960_ = l_instMonadControlTOfPure___redArg(v___x_959_);
v___x_961_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__13, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__13_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__13);
v_toMonadRef_962_ = lean_ctor_get(v___x_961_, 0);
v___f_963_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__14));
lean_inc_ref(v___x_943_);
v___f_964_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__3___boxed), 9, 1);
lean_closure_set(v___f_964_, 0, v___x_943_);
v___x_996_ = l_Lean_instInhabitedExpr;
v___x_997_ = l_Lean_Meta_instAddMessageContextMetaM;
v_numTypeFormers_998_ = lean_array_get_size(v_positions_897_);
lean_inc_ref(v_below_895_);
v___x_999_ = lean_infer_type(v_below_895_, v_a_899_, v_a_900_, v_a_901_, v_a_902_);
if (lean_ptr_tag(v___x_999_) == 0)
{
lean_object* v_a_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1124_; 
v_a_1000_ = lean_ctor_get(v___x_999_, 0);
v_isSharedCheck_1124_ = !lean_is_exclusive(v___x_999_);
if (v_isSharedCheck_1124_ == 0)
{
v___x_1002_ = v___x_999_;
v_isShared_1003_ = v_isSharedCheck_1124_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_a_1000_);
lean_dec(v___x_999_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1124_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1004_; lean_object* v___f_1005_; lean_object* v___y_1007_; lean_object* v___y_1008_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v___y_1011_; lean_object* v___y_1012_; lean_object* v___y_1013_; lean_object* v___y_1014_; lean_object* v_lower_1015_; lean_object* v_upper_1016_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v___y_1044_; lean_object* v___y_1045_; lean_object* v___y_1052_; lean_object* v___y_1053_; lean_object* v___y_1054_; lean_object* v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v_f_1062_; lean_object* v_args_1063_; lean_object* v___y_1064_; lean_object* v___y_1065_; lean_object* v___y_1066_; lean_object* v___y_1067_; lean_object* v___y_1082_; lean_object* v___y_1083_; lean_object* v___y_1084_; lean_object* v___y_1085_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1114_; uint8_t v___y_1115_; uint8_t v___x_1116_; 
v___x_1004_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3));
v___f_1005_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__17));
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__4(v___x_1004_, v_a_899_, v_a_900_, v_a_901_, v_a_902_);
v___y_1114_ = _res.v0;
v___y_1115_ = _res.v1;
}
v___x_1116_ = lean_unbox(v___y_1114_);
lean_dec(v___y_1114_);
if (v___x_1116_ == 0)
{
v___y_1092_ = v_a_899_;
v___y_1093_ = v_a_900_;
v___y_1094_ = v_a_901_;
v___y_1095_ = v_a_902_;
goto v___jp_1091_;
}
else
{
lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_8326__overap_1120_; lean_object* v___x_1121_; 
v___x_1117_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__24, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__24_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__24);
lean_inc(v_a_1000_);
v___x_1118_ = l_Lean_MessageData_ofExpr(v_a_1000_);
v___x_1119_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1117_);
lean_ctor_set(v___x_1119_, 1, v___x_1118_);
lean_inc_ref(v_toMonadRef_962_);
lean_inc_ref(v___x_943_);
v___x_8326__overap_1120_ = l_Lean_addTrace___redArg(v___x_943_, v___x_944_, v_toMonadRef_962_, v___x_997_, v___x_1004_, v___x_1119_);
lean_inc(v_a_902_);
lean_inc_ref(v_a_901_);
lean_inc(v_a_900_);
lean_inc_ref(v_a_899_);
v___x_1121_ = lean_apply_5(v___x_8326__overap_1120_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, lean_box(0));
if (lean_obj_tag(v___x_1121_) == 0)
{
lean_dec_ref_known(v___x_1121_, 1);
v___y_1092_ = v_a_899_;
v___y_1093_ = v_a_900_;
v___y_1094_ = v_a_901_;
v___y_1095_ = v_a_902_;
goto v___jp_1091_;
}
else
{
lean_object* v_a_1122_; uint8_t v_tag_1123_; 
lean_del_object(v___x_1002_);
lean_dec(v_a_1000_);
lean_dec_ref(v___f_964_);
lean_dec_ref(v___x_960_);
lean_dec_ref(v___x_943_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_positions_897_);
lean_dec(v_numIndParams_896_);
lean_dec_ref(v_below_895_);
v_a_1122_ = lean_ctor_get(v___x_1121_, 0);
lean_inc(v_a_1122_);
lean_dec_ref_known(v___x_1121_, 1);
v_tag_1123_ = 1;
struct lean_results_1 _res = {v_a_1122_, v_tag_1123_};
return _res;
}
}
v___jp_1006_:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___y_1020_; uint8_t v___y_1021_; 
v___x_1017_ = l_Array_toSubarray___redArg(v___y_1009_, v_lower_1015_, v_upper_1016_);
v___x_1018_ = l_Subarray_copy___redArg(v___y_1012_);
v___x_1019_ = l_Lean_mkAppN(v___y_1007_, v___x_1018_);
lean_dec_ref(v___x_1018_);
lean_inc_ref(v___x_1019_);
{
struct lean_results_1 _res = l_Lean_Meta_inferArgumentTypesN(v_numTypeFormers_998_, v___x_1019_, v___y_1008_, v___y_1010_, v___y_1011_, v___y_1014_);
v___y_1020_ = _res.v0;
v___y_1021_ = _res.v1;
}
if (v___y_1021_ == 0)
{
lean_object* v___f_1022_; lean_object* v___x_1023_; lean_object* v___y_1024_; uint8_t v___y_1025_; uint8_t v___x_1026_; 
lean_inc_ref(v_toMonadRef_962_);
lean_inc(v___y_1020_);
lean_inc_ref(v_positions_897_);
lean_inc_ref(v___x_943_);
v___f_1022_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___boxed), 18, 12);
lean_closure_set(v___f_1022_, 0, v___x_943_);
lean_closure_set(v___f_1022_, 1, v___x_996_);
lean_closure_set(v___f_1022_, 2, v_positions_897_);
lean_closure_set(v___f_1022_, 3, v___y_1020_);
lean_closure_set(v___f_1022_, 4, v___x_1019_);
lean_closure_set(v___f_1022_, 5, v___x_1017_);
lean_closure_set(v___f_1022_, 6, v_k_898_);
lean_closure_set(v___f_1022_, 7, v___x_1004_);
lean_closure_set(v___f_1022_, 8, v___x_944_);
lean_closure_set(v___f_1022_, 9, v_toMonadRef_962_);
lean_closure_set(v___f_1022_, 10, v___x_997_);
lean_closure_set(v___f_1022_, 11, v___f_1005_);
v___x_1023_ = l_Lean_Elab_Structural_Positions_numIndices(v_positions_897_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__4(v___x_1004_, v___y_1008_, v___y_1010_, v___y_1011_, v___y_1014_);
v___y_1024_ = _res.v0;
v___y_1025_ = _res.v1;
}
v___x_1026_ = lean_unbox(v___y_1024_);
lean_dec(v___y_1024_);
if (v___x_1026_ == 0)
{
lean_del_object(v___x_1002_);
v___y_966_ = v___y_1020_;
v___y_967_ = v___y_1013_;
v___y_968_ = v___f_1022_;
v___y_969_ = v___x_1023_;
v___y_970_ = v___y_1008_;
v___y_971_ = v___y_1010_;
v___y_972_ = v___y_1011_;
v___y_973_ = v___y_1014_;
goto v___jp_965_;
}
else
{
lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1030_; 
v___x_1027_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__19, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__19_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__19);
v___x_1028_ = l_Nat_reprFast(v___x_1023_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set_tag(v___x_1002_, 3);
lean_ctor_set(v___x_1002_, 0, v___x_1028_);
v___x_1030_ = v___x_1002_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v___x_1028_);
v___x_1030_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_8441__overap_1033_; lean_object* v___x_1034_; 
v___x_1031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1030_);
v___x_1032_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1027_);
lean_ctor_set(v___x_1032_, 1, v___x_1031_);
lean_inc_ref(v_toMonadRef_962_);
lean_inc_ref(v___x_943_);
v___x_8441__overap_1033_ = l_Lean_addTrace___redArg(v___x_943_, v___x_944_, v_toMonadRef_962_, v___x_997_, v___x_1004_, v___x_1032_);
lean_inc(v___y_1014_);
lean_inc_ref(v___y_1011_);
lean_inc(v___y_1010_);
lean_inc_ref(v___y_1008_);
v___x_1034_ = lean_apply_5(v___x_8441__overap_1033_, v___y_1008_, v___y_1010_, v___y_1011_, v___y_1014_, lean_box(0));
if (lean_obj_tag(v___x_1034_) == 0)
{
lean_dec_ref_known(v___x_1034_, 1);
v___y_966_ = v___y_1020_;
v___y_967_ = v___y_1013_;
v___y_968_ = v___f_1022_;
v___y_969_ = v___x_1023_;
v___y_970_ = v___y_1008_;
v___y_971_ = v___y_1010_;
v___y_972_ = v___y_1011_;
v___y_973_ = v___y_1014_;
goto v___jp_965_;
}
else
{
lean_object* v_a_1035_; uint8_t v_tag_1036_; 
lean_dec(v___x_1023_);
lean_dec_ref(v___f_1022_);
lean_dec(v___y_1020_);
lean_dec(v___y_1013_);
lean_dec_ref(v___f_964_);
lean_dec_ref(v___x_960_);
lean_dec_ref(v___x_943_);
lean_dec_ref(v_positions_897_);
v_a_1035_ = lean_ctor_get(v___x_1034_, 0);
lean_inc(v_a_1035_);
lean_dec_ref_known(v___x_1034_, 1);
v_tag_1036_ = 1;
struct lean_results_1 _res = {v_a_1035_, v_tag_1036_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1038_; 
lean_dec_ref(v___x_1019_);
lean_dec_ref(v___x_1017_);
lean_dec(v___y_1013_);
lean_del_object(v___x_1002_);
lean_dec_ref(v___f_964_);
lean_dec_ref(v___x_960_);
lean_dec_ref(v___x_943_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_positions_897_);
v_tag_1038_ = 1;
struct lean_results_1 _res = {v___y_1020_, v_tag_1038_};
return _res;
}
}
v___jp_1039_:
{
lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; uint8_t v___x_1050_; 
v___x_1046_ = lean_unsigned_to_nat(0u);
lean_inc(v_numIndParams_896_);
lean_inc_ref(v___y_1041_);
v___x_1047_ = l_Array_toSubarray___redArg(v___y_1041_, v___x_1046_, v_numIndParams_896_);
v___x_1048_ = lean_nat_add(v_numIndParams_896_, v_numTypeFormers_998_);
lean_dec(v_numIndParams_896_);
v___x_1049_ = lean_array_get_size(v___y_1041_);
v___x_1050_ = lean_nat_dec_le(v___x_1048_, v___x_1046_);
if (v___x_1050_ == 0)
{
v___y_1007_ = v___y_1040_;
v___y_1008_ = v___y_1042_;
v___y_1009_ = v___y_1041_;
v___y_1010_ = v___y_1043_;
v___y_1011_ = v___y_1044_;
v___y_1012_ = v___x_1047_;
v___y_1013_ = v___x_1046_;
v___y_1014_ = v___y_1045_;
v_lower_1015_ = v___x_1048_;
v_upper_1016_ = v___x_1049_;
goto v___jp_1006_;
}
else
{
lean_dec(v___x_1048_);
v___y_1007_ = v___y_1040_;
v___y_1008_ = v___y_1042_;
v___y_1009_ = v___y_1041_;
v___y_1010_ = v___y_1043_;
v___y_1011_ = v___y_1044_;
v___y_1012_ = v___x_1047_;
v___y_1013_ = v___x_1046_;
v___y_1014_ = v___y_1045_;
v_lower_1015_ = v___x_1046_;
v_upper_1016_ = v___x_1049_;
goto v___jp_1006_;
}
}
v___jp_1051_:
{
lean_object* v___y_1058_; uint8_t v___y_1059_; uint8_t v_tag_1060_; 
lean_dec_ref(v___y_1053_);
lean_dec_ref(v___y_1052_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed___redArg(v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_);
v___y_1058_ = _res.v0;
v___y_1059_ = _res.v1;
}
v_tag_1060_ = 1;
struct lean_results_1 _res = {v___y_1058_, v_tag_1060_};
return _res;
}
v___jp_1061_:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; uint8_t v___x_1070_; 
v___x_1068_ = lean_nat_add(v_numIndParams_896_, v_numTypeFormers_998_);
v___x_1069_ = lean_array_get_size(v_args_1063_);
v___x_1070_ = lean_nat_dec_lt(v___x_1068_, v___x_1069_);
lean_dec(v___x_1068_);
if (v___x_1070_ == 0)
{
lean_object* v___y_1071_; uint8_t v___y_1072_; uint8_t v___x_1073_; 
lean_del_object(v___x_1002_);
lean_dec_ref(v___f_964_);
lean_dec_ref(v___x_960_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_positions_897_);
lean_dec(v_numIndParams_896_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__4(v___x_1004_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_);
v___y_1071_ = _res.v0;
v___y_1072_ = _res.v1;
}
v___x_1073_ = lean_unbox(v___y_1071_);
lean_dec(v___y_1071_);
if (v___x_1073_ == 0)
{
lean_dec(v_a_1000_);
lean_dec_ref(v___x_943_);
v___y_1052_ = v_f_1062_;
v___y_1053_ = v_args_1063_;
v___y_1054_ = v___y_1064_;
v___y_1055_ = v___y_1065_;
v___y_1056_ = v___y_1066_;
v___y_1057_ = v___y_1067_;
goto v___jp_1051_;
}
else
{
lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_8322__overap_1077_; lean_object* v___x_1078_; 
v___x_1074_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__21, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__21_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__21);
v___x_1075_ = l_Lean_indentExpr(v_a_1000_);
v___x_1076_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1076_, 0, v___x_1074_);
lean_ctor_set(v___x_1076_, 1, v___x_1075_);
lean_inc_ref(v_toMonadRef_962_);
v___x_8322__overap_1077_ = l_Lean_addTrace___redArg(v___x_943_, v___x_944_, v_toMonadRef_962_, v___x_997_, v___x_1004_, v___x_1076_);
lean_inc(v___y_1067_);
lean_inc_ref(v___y_1066_);
lean_inc(v___y_1065_);
lean_inc_ref(v___y_1064_);
v___x_1078_ = lean_apply_5(v___x_8322__overap_1077_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, lean_box(0));
if (lean_obj_tag(v___x_1078_) == 0)
{
lean_dec_ref_known(v___x_1078_, 1);
v___y_1052_ = v_f_1062_;
v___y_1053_ = v_args_1063_;
v___y_1054_ = v___y_1064_;
v___y_1055_ = v___y_1065_;
v___y_1056_ = v___y_1066_;
v___y_1057_ = v___y_1067_;
goto v___jp_1051_;
}
else
{
lean_object* v_a_1079_; uint8_t v_tag_1080_; 
lean_dec_ref(v_args_1063_);
lean_dec_ref(v_f_1062_);
v_a_1079_ = lean_ctor_get(v___x_1078_, 0);
lean_inc(v_a_1079_);
lean_dec_ref_known(v___x_1078_, 1);
v_tag_1080_ = 1;
struct lean_results_1 _res = {v_a_1079_, v_tag_1080_};
return _res;
}
}
}
else
{
lean_dec(v_a_1000_);
v___y_1040_ = v_f_1062_;
v___y_1041_ = v_args_1063_;
v___y_1042_ = v___y_1064_;
v___y_1043_ = v___y_1065_;
v___y_1044_ = v___y_1066_;
v___y_1045_ = v___y_1067_;
goto v___jp_1039_;
}
}
v___jp_1081_:
{
lean_object* v___x_1086_; uint8_t v___x_1087_; 
v___x_1086_ = l_Lean_Expr_getAppFn(v_a_1000_);
v___x_1087_ = l_Lean_Expr_isApp(v_a_1000_);
if (v___x_1087_ == 0)
{
lean_object* v___x_1088_; 
v___x_1088_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2___closed__0));
v_f_1062_ = v___x_1086_;
v_args_1063_ = v___x_1088_;
v___y_1064_ = v___y_1082_;
v___y_1065_ = v___y_1083_;
v___y_1066_ = v___y_1084_;
v___y_1067_ = v___y_1085_;
goto v___jp_1061_;
}
else
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = l_Lean_Expr_getAppNumArgs(v_a_1000_);
v___x_1090_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1089_, v_a_1000_);
lean_dec(v___x_1089_);
v_f_1062_ = v___x_1086_;
v_args_1063_ = v___x_1090_;
v___y_1064_ = v___y_1082_;
v___y_1065_ = v___y_1083_;
v___y_1066_ = v___y_1084_;
v___y_1067_ = v___y_1085_;
goto v___jp_1061_;
}
}
v___jp_1091_:
{
lean_object* v_toCold_1096_; lean_object* v_options_1097_; uint8_t v_hasTrace_1098_; 
v_toCold_1096_ = lean_ctor_get(v___y_1094_, 0);
v_options_1097_ = lean_ctor_get(v_toCold_1096_, 2);
v_hasTrace_1098_ = lean_ctor_get_uint8(v_options_1097_, sizeof(void*)*1);
if (v_hasTrace_1098_ == 0)
{
lean_dec_ref(v_below_895_);
v___y_1082_ = v___y_1092_;
v___y_1083_ = v___y_1093_;
v___y_1084_ = v___y_1094_;
v___y_1085_ = v___y_1095_;
goto v___jp_1081_;
}
else
{
lean_object* v_inheritedTraceOptions_1099_; lean_object* v___x_1100_; uint8_t v___x_1101_; 
v_inheritedTraceOptions_1099_ = lean_ctor_get(v_toCold_1096_, 11);
v___x_1100_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__22, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__22_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__22);
v___x_1101_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1099_, v_options_1097_, v___x_1100_);
if (v___x_1101_ == 0)
{
lean_dec_ref(v_below_895_);
v___y_1082_ = v___y_1092_;
v___y_1083_ = v___y_1093_;
v___y_1084_ = v___y_1094_;
v___y_1085_ = v___y_1095_;
goto v___jp_1081_;
}
else
{
lean_object* v___y_1102_; uint8_t v___y_1103_; 
{
struct lean_results_1 _res = l_Lean_Meta_isTypeCorrect(v_below_895_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
v___y_1102_ = _res.v0;
v___y_1103_ = _res.v1;
}
if (v___y_1103_ == 0)
{
uint8_t v___x_1104_; 
v___x_1104_ = lean_unbox(v___y_1102_);
lean_dec(v___y_1102_);
if (v___x_1104_ == 0)
{
lean_object* v___y_1105_; uint8_t v___y_1106_; uint8_t v___x_1107_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__4(v___x_1004_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
v___y_1105_ = _res.v0;
v___y_1106_ = _res.v1;
}
v___x_1107_ = lean_unbox(v___y_1105_);
lean_dec(v___y_1105_);
if (v___x_1107_ == 0)
{
v___y_1082_ = v___y_1092_;
v___y_1083_ = v___y_1093_;
v___y_1084_ = v___y_1094_;
v___y_1085_ = v___y_1095_;
goto v___jp_1081_;
}
else
{
lean_object* v___x_1108_; lean_object* v___x_8324__overap_1109_; lean_object* v___x_1110_; 
v___x_1108_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__2, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__2);
lean_inc_ref(v_toMonadRef_962_);
lean_inc_ref(v___x_943_);
v___x_8324__overap_1109_ = l_Lean_addTrace___redArg(v___x_943_, v___x_944_, v_toMonadRef_962_, v___x_997_, v___x_1004_, v___x_1108_);
lean_inc(v___y_1095_);
lean_inc_ref(v___y_1094_);
lean_inc(v___y_1093_);
lean_inc_ref(v___y_1092_);
v___x_1110_ = lean_apply_5(v___x_8324__overap_1109_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, lean_box(0));
if (lean_obj_tag(v___x_1110_) == 0)
{
lean_dec_ref_known(v___x_1110_, 1);
v___y_1082_ = v___y_1092_;
v___y_1083_ = v___y_1093_;
v___y_1084_ = v___y_1094_;
v___y_1085_ = v___y_1095_;
goto v___jp_1081_;
}
else
{
lean_object* v_a_1111_; uint8_t v_tag_1112_; 
lean_del_object(v___x_1002_);
lean_dec(v_a_1000_);
lean_dec_ref(v___f_964_);
lean_dec_ref(v___x_960_);
lean_dec_ref(v___x_943_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_positions_897_);
lean_dec(v_numIndParams_896_);
v_a_1111_ = lean_ctor_get(v___x_1110_, 0);
lean_inc(v_a_1111_);
lean_dec_ref_known(v___x_1110_, 1);
v_tag_1112_ = 1;
struct lean_results_1 _res = {v_a_1111_, v_tag_1112_};
return _res;
}
}
}
else
{
v___y_1082_ = v___y_1092_;
v___y_1083_ = v___y_1093_;
v___y_1084_ = v___y_1094_;
v___y_1085_ = v___y_1095_;
goto v___jp_1081_;
}
}
else
{
uint8_t v_tag_1113_; 
lean_del_object(v___x_1002_);
lean_dec(v_a_1000_);
lean_dec_ref(v___f_964_);
lean_dec_ref(v___x_960_);
lean_dec_ref(v___x_943_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_positions_897_);
lean_dec(v_numIndParams_896_);
v_tag_1113_ = 1;
struct lean_results_1 _res = {v___y_1102_, v_tag_1113_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_1125_; uint8_t v_tag_1126_; 
lean_dec_ref(v___f_964_);
lean_dec_ref(v___x_960_);
lean_dec_ref(v___x_943_);
lean_dec_ref(v_k_898_);
lean_dec_ref(v_positions_897_);
lean_dec(v_numIndParams_896_);
lean_dec_ref(v_below_895_);
v_a_1125_ = lean_ctor_get(v___x_999_, 0);
lean_inc(v_a_1125_);
lean_dec_ref_known(v___x_999_, 1);
v_tag_1126_ = 1;
struct lean_results_1 _res = {v_a_1125_, v_tag_1126_};
return _res;
}
v___jp_965_:
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; size_t v_sz_979_; size_t v___x_980_; lean_object* v___x_7796__overap_981_; lean_object* v___x_982_; 
v___x_974_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__16, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__16_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__16);
v___x_975_ = lean_mk_array(v___y_969_, v___x_974_);
v___x_976_ = lean_array_get_size(v___y_966_);
v___x_977_ = l_Array_toSubarray___redArg(v___y_966_, v___y_967_, v___x_976_);
v___x_978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_978_, 0, v___x_975_);
lean_ctor_set(v___x_978_, 1, v___x_977_);
v_sz_979_ = lean_array_size(v_positions_897_);
v___x_980_ = ((size_t)0ULL);
lean_inc_ref(v___x_943_);
v___x_7796__overap_981_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_943_, v_positions_897_, v___f_964_, v_sz_979_, v___x_980_, v___x_978_);
lean_inc(v___y_973_);
lean_inc_ref(v___y_972_);
lean_inc(v___y_971_);
lean_inc_ref(v___y_970_);
v___x_982_ = lean_apply_5(v___x_7796__overap_981_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, lean_box(0));
if (lean_ptr_tag(v___x_982_) == 0)
{
lean_object* v_a_983_; lean_object* v_fst_984_; size_t v_sz_985_; lean_object* v___x_8228__overap_986_; lean_object* v___x_987_; 
v_a_983_ = lean_ctor_get(v___x_982_, 0);
lean_inc(v_a_983_);
lean_dec_ref_known(v___x_982_, 1);
v_fst_984_ = lean_ctor_get(v_a_983_, 0);
lean_inc(v_fst_984_);
lean_dec(v_a_983_);
v_sz_985_ = lean_array_size(v_fst_984_);
lean_inc_ref(v___x_943_);
v___x_8228__overap_986_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_943_, v___f_963_, v_sz_985_, v___x_980_, v_fst_984_);
lean_inc(v___y_973_);
lean_inc_ref(v___y_972_);
lean_inc(v___y_971_);
lean_inc_ref(v___y_970_);
v___x_987_ = lean_apply_5(v___x_8228__overap_986_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, lean_box(0));
if (lean_ptr_tag(v___x_987_) == 0)
{
lean_object* v_a_988_; uint8_t v___x_989_; lean_object* v___x_8317__overap_990_; lean_object* v___x_991_; 
v_a_988_ = lean_ctor_get(v___x_987_, 0);
lean_inc(v_a_988_);
lean_dec_ref_known(v___x_987_, 1);
v___x_989_ = 0;
v___x_8317__overap_990_ = l_Lean_Meta_withLocalDeclsD___redArg(v___x_960_, v___x_943_, v_a_988_, v___y_968_, v___x_989_);
lean_inc(v___y_973_);
lean_inc_ref(v___y_972_);
lean_inc(v___y_971_);
lean_inc_ref(v___y_970_);
v___x_991_ = lean_apply_5(v___x_8317__overap_990_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_991_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_991_);
lean_dec_ref(v___x_991_);
return _res;
}
else
{
lean_object* v_a_992_; uint8_t v_tag_993_; 
lean_dec_ref(v___y_968_);
lean_dec_ref(v___x_960_);
lean_dec_ref(v___x_943_);
v_a_992_ = lean_ctor_get(v___x_987_, 0);
lean_inc(v_a_992_);
lean_dec_ref_known(v___x_987_, 1);
v_tag_993_ = 1;
struct lean_results_1 _res = {v_a_992_, v_tag_993_};
return _res;
}
}
else
{
lean_object* v_a_994_; uint8_t v_tag_995_; 
lean_dec_ref(v___y_968_);
lean_dec_ref(v___x_960_);
lean_dec_ref(v___x_943_);
v_a_994_ = lean_ctor_get(v___x_982_, 0);
lean_inc(v_a_994_);
lean_dec_ref_known(v___x_982_, 1);
v_tag_995_ = 1;
struct lean_results_1 _res = {v_a_994_, v_tag_995_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___boxed(lean_object* v_below_1133_, lean_object* v_numIndParams_1134_, lean_object* v_positions_1135_, lean_object* v_k_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_){
_start:
{
lean_object* v_res_1142_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg(v_below_1133_, v_numIndParams_1134_, v_positions_1135_, v_k_1136_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_);
v_res_1142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1142_, 0, _res.v0);
}
lean_dec(v_a_1140_);
lean_dec_ref(v_a_1139_);
lean_dec(v_a_1138_);
lean_dec_ref(v_a_1137_);
return v_res_1142_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict(lean_object* v_00_u03b1_1143_, lean_object* v_inst_1144_, lean_object* v_below_1145_, lean_object* v_numIndParams_1146_, lean_object* v_positions_1147_, lean_object* v_k_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_){
_start:
{
return l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg(v_below_1145_, v_numIndParams_1146_, v_positions_1147_, v_k_1148_, v_a_1149_, v_a_1150_, v_a_1151_, v_a_1152_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___boxed(lean_object* v_00_u03b1_1156_, lean_object* v_inst_1157_, lean_object* v_below_1158_, lean_object* v_numIndParams_1159_, lean_object* v_positions_1160_, lean_object* v_k_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_){
_start:
{
lean_object* v_res_1167_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict(v_00_u03b1_1156_, v_inst_1157_, v_below_1158_, v_numIndParams_1159_, v_positions_1160_, v_k_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_);
v_res_1167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1167_, 0, _res.v0);
}
lean_dec(v_a_1165_);
lean_dec_ref(v_a_1164_);
lean_dec(v_a_1163_);
lean_dec_ref(v_a_1162_);
lean_dec(v_inst_1157_);
return v_res_1167_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1168_ = lean_unsigned_to_nat(32u);
v___x_1169_ = lean_mk_empty_array_with_capacity(v___x_1168_);
v___x_1170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1169_);
return v___x_1170_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; 
v___x_1171_ = ((size_t)5ULL);
v___x_1172_ = lean_unsigned_to_nat(0u);
v___x_1173_ = lean_unsigned_to_nat(32u);
v___x_1174_ = lean_mk_empty_array_with_capacity(v___x_1173_);
v___x_1175_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__0);
v___x_1176_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1176_, 0, v___x_1175_);
lean_ctor_set(v___x_1176_, 1, v___x_1174_);
lean_ctor_set(v___x_1176_, 2, v___x_1172_);
lean_ctor_set(v___x_1176_, 3, v___x_1172_);
lean_ctor_set_usize(v___x_1176_, 4, v___x_1171_);
return v___x_1176_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg(lean_object* v___y_1177_){
_start:
{
lean_object* v___x_1179_; lean_object* v_traceState_1180_; lean_object* v_traces_1181_; lean_object* v___x_1182_; lean_object* v_traceState_1183_; lean_object* v_env_1184_; lean_object* v_nextMacroScope_1185_; lean_object* v_ngen_1186_; lean_object* v_auxDeclNGen_1187_; lean_object* v_cache_1188_; lean_object* v_recordedDeps_1189_; lean_object* v_messages_1190_; lean_object* v_infoState_1191_; lean_object* v_snapshotTasks_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1211_; 
v___x_1179_ = lean_st_ref_get(v___y_1177_);
v_traceState_1180_ = lean_ctor_get(v___x_1179_, 4);
lean_inc_ref(v_traceState_1180_);
lean_dec(v___x_1179_);
v_traces_1181_ = lean_ctor_get(v_traceState_1180_, 0);
lean_inc_ref(v_traces_1181_);
lean_dec_ref(v_traceState_1180_);
v___x_1182_ = lean_st_ref_take(v___y_1177_);
v_traceState_1183_ = lean_ctor_get(v___x_1182_, 4);
v_env_1184_ = lean_ctor_get(v___x_1182_, 0);
v_nextMacroScope_1185_ = lean_ctor_get(v___x_1182_, 1);
v_ngen_1186_ = lean_ctor_get(v___x_1182_, 2);
v_auxDeclNGen_1187_ = lean_ctor_get(v___x_1182_, 3);
v_cache_1188_ = lean_ctor_get(v___x_1182_, 5);
v_recordedDeps_1189_ = lean_ctor_get(v___x_1182_, 6);
v_messages_1190_ = lean_ctor_get(v___x_1182_, 7);
v_infoState_1191_ = lean_ctor_get(v___x_1182_, 8);
v_snapshotTasks_1192_ = lean_ctor_get(v___x_1182_, 9);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_1182_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1194_ = v___x_1182_;
v_isShared_1195_ = v_isSharedCheck_1211_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_snapshotTasks_1192_);
lean_inc(v_infoState_1191_);
lean_inc(v_messages_1190_);
lean_inc(v_recordedDeps_1189_);
lean_inc(v_cache_1188_);
lean_inc(v_traceState_1183_);
lean_inc(v_auxDeclNGen_1187_);
lean_inc(v_ngen_1186_);
lean_inc(v_nextMacroScope_1185_);
lean_inc(v_env_1184_);
lean_dec(v___x_1182_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1211_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
uint64_t v_tid_1196_; lean_object* v___x_1198_; uint8_t v_isShared_1199_; uint8_t v_isSharedCheck_1209_; 
v_tid_1196_ = lean_ctor_get_uint64(v_traceState_1183_, sizeof(void*)*1);
v_isSharedCheck_1209_ = !lean_is_exclusive(v_traceState_1183_);
if (v_isSharedCheck_1209_ == 0)
{
lean_object* v_unused_1210_; 
v_unused_1210_ = lean_ctor_get(v_traceState_1183_, 0);
lean_dec(v_unused_1210_);
v___x_1198_ = v_traceState_1183_;
v_isShared_1199_ = v_isSharedCheck_1209_;
goto v_resetjp_1197_;
}
else
{
lean_dec(v_traceState_1183_);
v___x_1198_ = lean_box(0);
v_isShared_1199_ = v_isSharedCheck_1209_;
goto v_resetjp_1197_;
}
v_resetjp_1197_:
{
lean_object* v___x_1200_; lean_object* v___x_1202_; 
v___x_1200_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___closed__1);
if (v_isShared_1199_ == 0)
{
lean_ctor_set(v___x_1198_, 0, v___x_1200_);
v___x_1202_ = v___x_1198_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v___x_1200_);
lean_ctor_set_uint64(v_reuseFailAlloc_1208_, sizeof(void*)*1, v_tid_1196_);
v___x_1202_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
lean_object* v___x_1204_; 
if (v_isShared_1195_ == 0)
{
lean_ctor_set(v___x_1194_, 4, v___x_1202_);
v___x_1204_ = v___x_1194_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_env_1184_);
lean_ctor_set(v_reuseFailAlloc_1207_, 1, v_nextMacroScope_1185_);
lean_ctor_set(v_reuseFailAlloc_1207_, 2, v_ngen_1186_);
lean_ctor_set(v_reuseFailAlloc_1207_, 3, v_auxDeclNGen_1187_);
lean_ctor_set(v_reuseFailAlloc_1207_, 4, v___x_1202_);
lean_ctor_set(v_reuseFailAlloc_1207_, 5, v_cache_1188_);
lean_ctor_set(v_reuseFailAlloc_1207_, 6, v_recordedDeps_1189_);
lean_ctor_set(v_reuseFailAlloc_1207_, 7, v_messages_1190_);
lean_ctor_set(v_reuseFailAlloc_1207_, 8, v_infoState_1191_);
lean_ctor_set(v_reuseFailAlloc_1207_, 9, v_snapshotTasks_1192_);
v___x_1204_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
lean_object* v___x_1205_; uint8_t v_tag_1206_; 
v___x_1205_ = lean_st_ref_put(v___y_1177_, v___x_1204_);
v_tag_1206_ = 0;
struct lean_results_1 _res = {v_traces_1181_, v_tag_1206_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg___boxed(lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
lean_object* v_res_1214_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg(v___y_1212_);
v_res_1214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1214_, 0, _res.v0);
}
lean_dec(v___y_1212_);
return v_res_1214_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0(lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg(v___y_1218_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___boxed(lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
lean_object* v_res_1227_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0(v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
v_res_1227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1227_, 0, _res.v0);
}
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
lean_dec(v___y_1223_);
lean_dec_ref(v___y_1222_);
return v_res_1227_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Structural_toBelow_spec__1(lean_object* v_opts_1228_, lean_object* v_opt_1229_){
_start:
{
lean_object* v_name_1230_; lean_object* v_defValue_1231_; lean_object* v_map_1232_; lean_object* v___x_1233_; 
v_name_1230_ = lean_ctor_get(v_opt_1229_, 0);
v_defValue_1231_ = lean_ctor_get(v_opt_1229_, 1);
v_map_1232_ = lean_ctor_get(v_opts_1228_, 0);
v___x_1233_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1232_, v_name_1230_);
if (!lean_is_scalar(v___x_1233_))
{
lean_object* v_val_1235_; 
v_val_1235_ = lean_ctor_get(v___x_1233_, 0);
lean_inc(v_val_1235_);
lean_dec_ref_known(v___x_1233_, 1);
if (lean_obj_tag(v_val_1235_) == 1)
{
uint8_t v_v_1236_; 
v_v_1236_ = lean_ctor_get_uint8(v_val_1235_, 0);
lean_dec_ref_known(v_val_1235_, 0);
return v_v_1236_;
}
else
{
uint8_t v___x_1237_; 
lean_dec(v_val_1235_);
v___x_1237_ = lean_unbox(v_defValue_1231_);
return v___x_1237_;
}
}
else
{
uint8_t v___x_1234_; 
v___x_1234_ = lean_unbox(v_defValue_1231_);
return v___x_1234_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Structural_toBelow_spec__1___boxed(lean_object* v_opts_1238_, lean_object* v_opt_1239_){
_start:
{
uint8_t v_res_1240_; lean_object* v_r_1241_; 
v_res_1240_ = l_Lean_Option_get___at___00Lean_Elab_Structural_toBelow_spec__1(v_opts_1238_, v_opt_1239_);
lean_dec_ref(v_opt_1239_);
lean_dec_ref(v_opts_1238_);
v_r_1241_ = lean_box(v_res_1240_);
return v_r_1241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_toBelow___lam__0(lean_object* v___x_1242_, lean_object* v_fnIndex_1243_, lean_object* v_recArg_1244_, lean_object* v_below_1245_, lean_object* v_Cs_1246_, lean_object* v_belowDict_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_){
_start:
{
lean_object* v___x_1253_; 
v___x_1253_ = lean_array_get_borrowed(v___x_1242_, v_Cs_1246_, v_fnIndex_1243_);
lean_inc(v___x_1253_);
return l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux(v___x_1253_, v_belowDict_1247_, v_recArg_1244_, v_below_1245_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_toBelow___lam__0___boxed(lean_object* v___x_1256_, lean_object* v_fnIndex_1257_, lean_object* v_recArg_1258_, lean_object* v_below_1259_, lean_object* v_Cs_1260_, lean_object* v_belowDict_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_){
_start:
{
lean_object* v_res_1267_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_toBelow___lam__0(v___x_1256_, v_fnIndex_1257_, v_recArg_1258_, v_below_1259_, v_Cs_1260_, v_belowDict_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_);
v_res_1267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1267_, 0, _res.v0);
}
lean_dec(v___y_1265_);
lean_dec_ref(v___y_1264_);
lean_dec(v___y_1263_);
lean_dec_ref(v___y_1262_);
lean_dec_ref(v_Cs_1260_);
lean_dec(v_fnIndex_1257_);
lean_dec_ref(v___x_1256_);
return v_res_1267_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_toBelow___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1269_; lean_object* v___x_1270_; 
v___x_1269_ = ((lean_object*)(l_Lean_Elab_Structural_toBelow___lam__1___closed__0));
v___x_1270_ = l_Lean_stringToMessageData(v___x_1269_);
return v___x_1270_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_toBelow___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; 
v___x_1272_ = ((lean_object*)(l_Lean_Elab_Structural_toBelow___lam__1___closed__2));
v___x_1273_ = l_Lean_stringToMessageData(v___x_1272_);
return v___x_1273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_toBelow___lam__1(lean_object* v_below_1274_, lean_object* v_recArg_1275_, lean_object* v_x_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_){
_start:
{
lean_object* v___x_1282_; 
v___x_1282_ = lean_infer_type(v_below_1274_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
if (lean_ptr_tag(v___x_1282_) == 0)
{
lean_object* v_a_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; uint8_t v_tag_1291_; 
v_a_1283_ = lean_ctor_get(v___x_1282_, 0);
lean_inc(v_a_1283_);
lean_dec_ref_known(v___x_1282_, 1);
v___x_1284_ = lean_obj_once(&l_Lean_Elab_Structural_toBelow___lam__1___closed__1, &l_Lean_Elab_Structural_toBelow___lam__1___closed__1_once, _init_l_Lean_Elab_Structural_toBelow___lam__1___closed__1);
v___x_1285_ = l_Lean_MessageData_ofExpr(v_recArg_1275_);
v___x_1286_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1286_, 0, v___x_1284_);
lean_ctor_set(v___x_1286_, 1, v___x_1285_);
v___x_1287_ = lean_obj_once(&l_Lean_Elab_Structural_toBelow___lam__1___closed__3, &l_Lean_Elab_Structural_toBelow___lam__1___closed__3_once, _init_l_Lean_Elab_Structural_toBelow___lam__1___closed__3);
v___x_1288_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1288_, 0, v___x_1286_);
lean_ctor_set(v___x_1288_, 1, v___x_1287_);
v___x_1289_ = l_Lean_MessageData_ofExpr(v_a_1283_);
v___x_1290_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1288_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
v_tag_1291_ = 0;
struct lean_results_1 _res = {v___x_1290_, v_tag_1291_};
return _res;
}
else
{
lean_object* v_a_1292_; uint8_t v_tag_1293_; 
lean_dec_ref(v_recArg_1275_);
v_a_1292_ = lean_ctor_get(v___x_1282_, 0);
lean_inc(v_a_1292_);
lean_dec_ref_known(v___x_1282_, 1);
v_tag_1293_ = 1;
struct lean_results_1 _res = {v_a_1292_, v_tag_1293_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_toBelow___lam__1___boxed(lean_object* v_below_1294_, lean_object* v_recArg_1295_, lean_object* v_x_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
lean_object* v_res_1302_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_toBelow___lam__1(v_below_1294_, v_recArg_1295_, v_x_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_);
v_res_1302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1302_, 0, _res.v0);
}
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec_ref(v_x_1296_);
return v_res_1302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2_spec__3(size_t v_sz_1303_, size_t v_i_1304_, lean_object* v_bs_1305_){
_start:
{
uint8_t v___x_1306_; 
v___x_1306_ = lean_usize_dec_lt(v_i_1304_, v_sz_1303_);
if (v___x_1306_ == 0)
{
return v_bs_1305_;
}
else
{
lean_object* v_v_1307_; lean_object* v_msg_1308_; lean_object* v___x_1309_; lean_object* v_bs_x27_1310_; size_t v___x_1311_; size_t v___x_1312_; lean_object* v___x_1313_; 
v_v_1307_ = lean_array_uget_borrowed(v_bs_1305_, v_i_1304_);
v_msg_1308_ = lean_ctor_get(v_v_1307_, 1);
lean_inc_ref(v_msg_1308_);
v___x_1309_ = lean_unsigned_to_nat(0u);
v_bs_x27_1310_ = lean_array_uset(v_bs_1305_, v_i_1304_, v___x_1309_);
v___x_1311_ = ((size_t)1ULL);
v___x_1312_ = lean_usize_add(v_i_1304_, v___x_1311_);
v___x_1313_ = lean_array_uset(v_bs_x27_1310_, v_i_1304_, v_msg_1308_);
v_i_1304_ = v___x_1312_;
v_bs_1305_ = v___x_1313_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_1315_, lean_object* v_i_1316_, lean_object* v_bs_1317_){
_start:
{
size_t v_sz_boxed_1318_; size_t v_i_boxed_1319_; lean_object* v_res_1320_; 
v_sz_boxed_1318_ = lean_unbox_usize(v_sz_1315_);
lean_dec(v_sz_1315_);
v_i_boxed_1319_ = lean_unbox_usize(v_i_1316_);
lean_dec(v_i_1316_);
v_res_1320_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2_spec__3(v_sz_boxed_1318_, v_i_boxed_1319_, v_bs_1317_);
return v_res_1320_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2(lean_object* v_oldTraces_1321_, lean_object* v_data_1322_, lean_object* v_ref_1323_, lean_object* v_msg_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_){
_start:
{
lean_object* v_toCold_1330_; lean_object* v_currRecDepth_1331_; lean_object* v_ref_1332_; uint16_t v_optionFlags_1333_; uint8_t v_suppressElabErrors_1334_; uint8_t v_checkDeprecated_1335_; uint8_t v_isRecordingDeps_1336_; lean_object* v_ref_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v_traceState_1340_; lean_object* v_traces_1341_; lean_object* v___x_1342_; size_t v_sz_1343_; size_t v___x_1344_; lean_object* v___x_1345_; lean_object* v_msg_1346_; lean_object* v___y_1347_; uint8_t v___y_1348_; lean_object* v___x_1349_; lean_object* v_traceState_1350_; lean_object* v_env_1351_; lean_object* v_nextMacroScope_1352_; lean_object* v_ngen_1353_; lean_object* v_auxDeclNGen_1354_; lean_object* v_cache_1355_; lean_object* v_recordedDeps_1356_; lean_object* v_messages_1357_; lean_object* v_infoState_1358_; lean_object* v_snapshotTasks_1359_; lean_object* v___x_1361_; uint8_t v_isShared_1362_; uint8_t v_isSharedCheck_1380_; 
v_toCold_1330_ = lean_ctor_get(v___y_1327_, 0);
v_currRecDepth_1331_ = lean_ctor_get(v___y_1327_, 1);
v_ref_1332_ = lean_ctor_get(v___y_1327_, 2);
v_optionFlags_1333_ = lean_ctor_get_uint16(v___y_1327_, sizeof(void*)*3);
v_suppressElabErrors_1334_ = lean_ctor_get_uint8(v___y_1327_, sizeof(void*)*3 + 2);
v_checkDeprecated_1335_ = lean_ctor_get_uint8(v___y_1327_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1336_ = lean_ctor_get_uint8(v___y_1327_, sizeof(void*)*3 + 4);
v_ref_1337_ = l_Lean_replaceRef(v_ref_1323_, v_ref_1332_);
lean_inc(v_currRecDepth_1331_);
lean_inc_ref(v_toCold_1330_);
v___x_1338_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1338_, 0, v_toCold_1330_);
lean_ctor_set(v___x_1338_, 1, v_currRecDepth_1331_);
lean_ctor_set(v___x_1338_, 2, v_ref_1337_);
lean_ctor_set_uint16(v___x_1338_, sizeof(void*)*3, v_optionFlags_1333_);
lean_ctor_set_uint8(v___x_1338_, sizeof(void*)*3 + 2, v_suppressElabErrors_1334_);
lean_ctor_set_uint8(v___x_1338_, sizeof(void*)*3 + 3, v_checkDeprecated_1335_);
lean_ctor_set_uint8(v___x_1338_, sizeof(void*)*3 + 4, v_isRecordingDeps_1336_);
v___x_1339_ = lean_st_ref_get(v___y_1328_);
v_traceState_1340_ = lean_ctor_get(v___x_1339_, 4);
lean_inc_ref(v_traceState_1340_);
lean_dec(v___x_1339_);
v_traces_1341_ = lean_ctor_get(v_traceState_1340_, 0);
lean_inc_ref(v_traces_1341_);
lean_dec_ref(v_traceState_1340_);
v___x_1342_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1341_);
lean_dec_ref(v_traces_1341_);
v_sz_1343_ = lean_array_size(v___x_1342_);
v___x_1344_ = ((size_t)0ULL);
v___x_1345_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2_spec__3(v_sz_1343_, v___x_1344_, v___x_1342_);
v_msg_1346_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1346_, 0, v_data_1322_);
lean_ctor_set(v_msg_1346_, 1, v_msg_1324_);
lean_ctor_set(v_msg_1346_, 2, v___x_1345_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0_spec__0(v_msg_1346_, v___y_1325_, v___y_1326_, v___x_1338_, v___y_1328_);
v___y_1347_ = _res.v0;
v___y_1348_ = _res.v1;
}
lean_dec_ref_known(v___x_1338_, 3);
v___x_1349_ = lean_st_ref_take(v___y_1328_);
v_traceState_1350_ = lean_ctor_get(v___x_1349_, 4);
v_env_1351_ = lean_ctor_get(v___x_1349_, 0);
v_nextMacroScope_1352_ = lean_ctor_get(v___x_1349_, 1);
v_ngen_1353_ = lean_ctor_get(v___x_1349_, 2);
v_auxDeclNGen_1354_ = lean_ctor_get(v___x_1349_, 3);
v_cache_1355_ = lean_ctor_get(v___x_1349_, 5);
v_recordedDeps_1356_ = lean_ctor_get(v___x_1349_, 6);
v_messages_1357_ = lean_ctor_get(v___x_1349_, 7);
v_infoState_1358_ = lean_ctor_get(v___x_1349_, 8);
v_snapshotTasks_1359_ = lean_ctor_get(v___x_1349_, 9);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___x_1349_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1361_ = v___x_1349_;
v_isShared_1362_ = v_isSharedCheck_1380_;
goto v_resetjp_1360_;
}
else
{
lean_inc(v_snapshotTasks_1359_);
lean_inc(v_infoState_1358_);
lean_inc(v_messages_1357_);
lean_inc(v_recordedDeps_1356_);
lean_inc(v_cache_1355_);
lean_inc(v_traceState_1350_);
lean_inc(v_auxDeclNGen_1354_);
lean_inc(v_ngen_1353_);
lean_inc(v_nextMacroScope_1352_);
lean_inc(v_env_1351_);
lean_dec(v___x_1349_);
v___x_1361_ = lean_box(0);
v_isShared_1362_ = v_isSharedCheck_1380_;
goto v_resetjp_1360_;
}
v_resetjp_1360_:
{
uint64_t v_tid_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1378_; 
v_tid_1363_ = lean_ctor_get_uint64(v_traceState_1350_, sizeof(void*)*1);
v_isSharedCheck_1378_ = !lean_is_exclusive(v_traceState_1350_);
if (v_isSharedCheck_1378_ == 0)
{
lean_object* v_unused_1379_; 
v_unused_1379_ = lean_ctor_get(v_traceState_1350_, 0);
lean_dec(v_unused_1379_);
v___x_1365_ = v_traceState_1350_;
v_isShared_1366_ = v_isSharedCheck_1378_;
goto v_resetjp_1364_;
}
else
{
lean_dec(v_traceState_1350_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1378_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1371_; 
v___x_1367_ = lean_box(0);
v___x_1368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1368_, 0, v_ref_1323_);
lean_ctor_set(v___x_1368_, 1, v___y_1347_);
v___x_1369_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1321_, v___x_1368_);
if (v_isShared_1366_ == 0)
{
lean_ctor_set(v___x_1365_, 0, v___x_1369_);
v___x_1371_ = v___x_1365_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v___x_1369_);
lean_ctor_set_uint64(v_reuseFailAlloc_1377_, sizeof(void*)*1, v_tid_1363_);
v___x_1371_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
lean_object* v___x_1373_; 
if (v_isShared_1362_ == 0)
{
lean_ctor_set(v___x_1361_, 4, v___x_1371_);
v___x_1373_ = v___x_1361_;
goto v_reusejp_1372_;
}
else
{
lean_object* v_reuseFailAlloc_1376_; 
v_reuseFailAlloc_1376_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1376_, 0, v_env_1351_);
lean_ctor_set(v_reuseFailAlloc_1376_, 1, v_nextMacroScope_1352_);
lean_ctor_set(v_reuseFailAlloc_1376_, 2, v_ngen_1353_);
lean_ctor_set(v_reuseFailAlloc_1376_, 3, v_auxDeclNGen_1354_);
lean_ctor_set(v_reuseFailAlloc_1376_, 4, v___x_1371_);
lean_ctor_set(v_reuseFailAlloc_1376_, 5, v_cache_1355_);
lean_ctor_set(v_reuseFailAlloc_1376_, 6, v_recordedDeps_1356_);
lean_ctor_set(v_reuseFailAlloc_1376_, 7, v_messages_1357_);
lean_ctor_set(v_reuseFailAlloc_1376_, 8, v_infoState_1358_);
lean_ctor_set(v_reuseFailAlloc_1376_, 9, v_snapshotTasks_1359_);
v___x_1373_ = v_reuseFailAlloc_1376_;
goto v_reusejp_1372_;
}
v_reusejp_1372_:
{
lean_object* v___x_1374_; uint8_t v_tag_1375_; 
v___x_1374_ = lean_st_ref_put(v___y_1328_, v___x_1373_);
v_tag_1375_ = 0;
struct lean_results_1 _res = {v___x_1367_, v_tag_1375_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2___boxed(lean_object* v_oldTraces_1381_, lean_object* v_data_1382_, lean_object* v_ref_1383_, lean_object* v_msg_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
lean_object* v_res_1390_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2(v_oldTraces_1381_, v_data_1382_, v_ref_1383_, v_msg_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
v_res_1390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1390_, 0, _res.v0);
}
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
return v_res_1390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__5(lean_object* v_opts_1391_, lean_object* v_opt_1392_){
_start:
{
lean_object* v_name_1393_; lean_object* v_defValue_1394_; lean_object* v_map_1395_; lean_object* v___x_1396_; 
v_name_1393_ = lean_ctor_get(v_opt_1392_, 0);
v_defValue_1394_ = lean_ctor_get(v_opt_1392_, 1);
v_map_1395_ = lean_ctor_get(v_opts_1391_, 0);
v___x_1396_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1395_, v_name_1393_);
if (!lean_is_scalar(v___x_1396_))
{
lean_object* v_val_1397_; 
v_val_1397_ = lean_ctor_get(v___x_1396_, 0);
lean_inc(v_val_1397_);
lean_dec_ref_known(v___x_1396_, 1);
if (lean_obj_tag(v_val_1397_) == 3)
{
lean_object* v_v_1398_; 
v_v_1398_ = lean_ctor_get(v_val_1397_, 0);
lean_inc(v_v_1398_);
lean_dec_ref_known(v_val_1397_, 1);
return v_v_1398_;
}
else
{
lean_dec(v_val_1397_);
lean_inc(v_defValue_1394_);
return v_defValue_1394_;
}
}
else
{
lean_inc(v_defValue_1394_);
return v_defValue_1394_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__5___boxed(lean_object* v_opts_1399_, lean_object* v_opt_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__5(v_opts_1399_, v_opt_1400_);
lean_dec_ref(v_opt_1400_);
lean_dec_ref(v_opts_1399_);
return v_res_1401_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__4(lean_object* v_e_1402_){
_start:
{
if (lean_ptr_tag(v_e_1402_) == 0)
{
uint8_t v___x_1403_; 
v___x_1403_ = 2;
return v___x_1403_;
}
else
{
lean_object* v_a_1404_; uint8_t v___x_1405_; 
v_a_1404_ = lean_ctor_get(v_e_1402_, 0);
v___x_1405_ = l_Lean_Expr_hasSyntheticSorry(v_a_1404_);
if (v___x_1405_ == 0)
{
uint8_t v___x_1406_; 
v___x_1406_ = 0;
return v___x_1406_;
}
else
{
uint8_t v___x_1407_; 
v___x_1407_ = 1;
return v___x_1407_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__4___boxed(lean_object* v_e_1408_){
_start:
{
uint8_t v_res_1409_; lean_object* v_r_1410_; 
v_res_1409_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__4(v_e_1408_);
lean_dec_ref(v_e_1408_);
v_r_1410_ = lean_box(v_res_1409_);
return v_r_1410_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3___redArg(lean_object* v_x_1411_){
_start:
{
if (lean_ptr_tag(v_x_1411_) == 0)
{
lean_object* v_a_1413_; uint8_t v_tag_1414_; 
v_a_1413_ = lean_ctor_get(v_x_1411_, 0);
v_tag_1414_ = 1;
lean_inc(v_a_1413_);
struct lean_results_1 _res = {v_a_1413_, v_tag_1414_};
return _res;
}
else
{
lean_object* v_a_1415_; uint8_t v_tag_1416_; 
v_a_1415_ = lean_ctor_get(v_x_1411_, 0);
v_tag_1416_ = 0;
lean_inc(v_a_1415_);
struct lean_results_1 _res = {v_a_1415_, v_tag_1416_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3___redArg___boxed(lean_object* v_x_1417_, lean_object* v___y_1418_){
_start:
{
lean_object* v_res_1419_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3___redArg(v_x_1417_);
v_res_1419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1419_, 0, _res.v0);
}
lean_dec_ref(v_x_1417_);
return v_res_1419_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1421_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___closed__0));
v___x_1422_ = l_Lean_stringToMessageData(v___x_1421_);
return v___x_1422_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2(lean_object* v_cls_1423_, uint8_t v_collapsed_1424_, lean_object* v_tag_1425_, lean_object* v_opts_1426_, uint8_t v_clsEnabled_1427_, lean_object* v_oldTraces_1428_, lean_object* v_msg_1429_, lean_object* v_resStartStop_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_){
_start:
{
lean_object* v_fst_1436_; lean_object* v_snd_1437_; lean_object* v___y_1439_; lean_object* v___y_1440_; lean_object* v_data_1441_; lean_object* v_fst_1447_; lean_object* v_snd_1448_; lean_object* v___x_1449_; uint8_t v___x_1450_; lean_object* v___y_1452_; lean_object* v_a_1453_; uint8_t v___y_1468_; double v___y_1501_; 
v_fst_1436_ = lean_ctor_get(v_resStartStop_1430_, 0);
lean_inc(v_fst_1436_);
v_snd_1437_ = lean_ctor_get(v_resStartStop_1430_, 1);
lean_inc(v_snd_1437_);
lean_dec_ref(v_resStartStop_1430_);
v_fst_1447_ = lean_ctor_get(v_snd_1437_, 0);
lean_inc(v_fst_1447_);
v_snd_1448_ = lean_ctor_get(v_snd_1437_, 1);
lean_inc(v_snd_1448_);
lean_dec(v_snd_1437_);
v___x_1449_ = l_Lean_trace_profiler;
v___x_1450_ = l_Lean_Option_get___at___00Lean_Elab_Structural_toBelow_spec__1(v_opts_1426_, v___x_1449_);
if (v___x_1450_ == 0)
{
v___y_1468_ = v___x_1450_;
goto v___jp_1467_;
}
else
{
lean_object* v___x_1506_; uint8_t v___x_1507_; 
v___x_1506_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1507_ = l_Lean_Option_get___at___00Lean_Elab_Structural_toBelow_spec__1(v_opts_1426_, v___x_1506_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1508_; lean_object* v___x_1509_; double v___x_1510_; double v___x_1511_; double v___x_1512_; 
v___x_1508_ = l_Lean_trace_profiler_threshold;
v___x_1509_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__5(v_opts_1426_, v___x_1508_);
v___x_1510_ = lean_float_of_nat(v___x_1509_);
lean_dec(v___x_1509_);
v___x_1511_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1512_ = lean_float_div(v___x_1510_, v___x_1511_);
v___y_1501_ = v___x_1512_;
goto v___jp_1500_;
}
else
{
lean_object* v___x_1513_; lean_object* v___x_1514_; double v___x_1515_; 
v___x_1513_ = l_Lean_trace_profiler_threshold;
v___x_1514_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__5(v_opts_1426_, v___x_1513_);
v___x_1515_ = lean_float_of_nat(v___x_1514_);
lean_dec(v___x_1514_);
v___y_1501_ = v___x_1515_;
goto v___jp_1500_;
}
}
v___jp_1438_:
{
lean_object* v___y_1442_; uint8_t v___y_1443_; 
lean_inc(v___y_1440_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__2(v_oldTraces_1428_, v_data_1441_, v___y_1440_, v___y_1439_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
if (v___y_1443_ == 0)
{
lean_object* v___y_1444_; uint8_t v___y_1445_; 
lean_dec(v___y_1442_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3___redArg(v_fst_1436_);
v___y_1444_ = _res.v0;
v___y_1445_ = _res.v1;
}
lean_dec(v_fst_1436_);
struct lean_results_1 _res = {v___y_1444_, v___y_1445_};
return _res;
}
else
{
uint8_t v_tag_1446_; 
lean_dec(v_fst_1436_);
v_tag_1446_ = 1;
struct lean_results_1 _res = {v___y_1442_, v_tag_1446_};
return _res;
}
}
v___jp_1451_:
{
uint8_t v_result_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; double v___x_1457_; lean_object* v_data_1458_; 
v_result_1454_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__4(v_fst_1436_);
v___x_1455_ = lean_box(v_result_1454_);
v___x_1456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1455_);
v___x_1457_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1425_);
lean_inc_ref(v___x_1456_);
lean_inc(v_cls_1423_);
v_data_1458_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1458_, 0, v_cls_1423_);
lean_ctor_set(v_data_1458_, 1, v___x_1456_);
lean_ctor_set(v_data_1458_, 2, v_tag_1425_);
lean_ctor_set_float(v_data_1458_, sizeof(void*)*3, v___x_1457_);
lean_ctor_set_float(v_data_1458_, sizeof(void*)*3 + 8, v___x_1457_);
lean_ctor_set_uint8(v_data_1458_, sizeof(void*)*3 + 16, v_collapsed_1424_);
if (v___x_1450_ == 0)
{
lean_dec_ref_known(v___x_1456_, 1);
lean_dec(v_snd_1448_);
lean_dec(v_fst_1447_);
lean_dec_ref(v_tag_1425_);
lean_dec(v_cls_1423_);
v___y_1439_ = v_a_1453_;
v___y_1440_ = v___y_1452_;
v_data_1441_ = v_data_1458_;
goto v___jp_1438_;
}
else
{
lean_object* v_data_1459_; double v___x_1460_; double v___x_1461_; 
lean_dec_ref_known(v_data_1458_, 3);
v_data_1459_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1459_, 0, v_cls_1423_);
lean_ctor_set(v_data_1459_, 1, v___x_1456_);
lean_ctor_set(v_data_1459_, 2, v_tag_1425_);
v___x_1460_ = lean_unbox_float(v_fst_1447_);
lean_dec(v_fst_1447_);
lean_ctor_set_float(v_data_1459_, sizeof(void*)*3, v___x_1460_);
v___x_1461_ = lean_unbox_float(v_snd_1448_);
lean_dec(v_snd_1448_);
lean_ctor_set_float(v_data_1459_, sizeof(void*)*3 + 8, v___x_1461_);
lean_ctor_set_uint8(v_data_1459_, sizeof(void*)*3 + 16, v_collapsed_1424_);
v___y_1439_ = v_a_1453_;
v___y_1440_ = v___y_1452_;
v_data_1441_ = v_data_1459_;
goto v___jp_1438_;
}
}
v___jp_1462_:
{
lean_object* v_ref_1463_; lean_object* v___x_1464_; 
v_ref_1463_ = lean_ctor_get(v___y_1433_, 2);
lean_inc(v___y_1434_);
lean_inc_ref(v___y_1433_);
lean_inc(v___y_1432_);
lean_inc_ref(v___y_1431_);
lean_inc(v_fst_1436_);
v___x_1464_ = lean_apply_6(v_msg_1429_, v_fst_1436_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, lean_box(0));
if (lean_ptr_tag(v___x_1464_) == 0)
{
lean_object* v_a_1465_; 
v_a_1465_ = lean_ctor_get(v___x_1464_, 0);
lean_inc(v_a_1465_);
lean_dec_ref_known(v___x_1464_, 1);
v___y_1452_ = v_ref_1463_;
v_a_1453_ = v_a_1465_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1466_; 
lean_dec_ref_known(v___x_1464_, 1);
v___x_1466_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___closed__1);
v___y_1452_ = v_ref_1463_;
v_a_1453_ = v___x_1466_;
goto v___jp_1451_;
}
}
v___jp_1467_:
{
if (v_clsEnabled_1427_ == 0)
{
if (v___y_1468_ == 0)
{
lean_object* v___x_1469_; lean_object* v_traceState_1470_; lean_object* v_env_1471_; lean_object* v_nextMacroScope_1472_; lean_object* v_ngen_1473_; lean_object* v_auxDeclNGen_1474_; lean_object* v_cache_1475_; lean_object* v_recordedDeps_1476_; lean_object* v_messages_1477_; lean_object* v_infoState_1478_; lean_object* v_snapshotTasks_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1499_; 
lean_dec(v_snd_1448_);
lean_dec(v_fst_1447_);
lean_dec_ref(v_msg_1429_);
lean_dec_ref(v_tag_1425_);
lean_dec(v_cls_1423_);
v___x_1469_ = lean_st_ref_take(v___y_1434_);
v_traceState_1470_ = lean_ctor_get(v___x_1469_, 4);
v_env_1471_ = lean_ctor_get(v___x_1469_, 0);
v_nextMacroScope_1472_ = lean_ctor_get(v___x_1469_, 1);
v_ngen_1473_ = lean_ctor_get(v___x_1469_, 2);
v_auxDeclNGen_1474_ = lean_ctor_get(v___x_1469_, 3);
v_cache_1475_ = lean_ctor_get(v___x_1469_, 5);
v_recordedDeps_1476_ = lean_ctor_get(v___x_1469_, 6);
v_messages_1477_ = lean_ctor_get(v___x_1469_, 7);
v_infoState_1478_ = lean_ctor_get(v___x_1469_, 8);
v_snapshotTasks_1479_ = lean_ctor_get(v___x_1469_, 9);
v_isSharedCheck_1499_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1481_ = v___x_1469_;
v_isShared_1482_ = v_isSharedCheck_1499_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_snapshotTasks_1479_);
lean_inc(v_infoState_1478_);
lean_inc(v_messages_1477_);
lean_inc(v_recordedDeps_1476_);
lean_inc(v_cache_1475_);
lean_inc(v_traceState_1470_);
lean_inc(v_auxDeclNGen_1474_);
lean_inc(v_ngen_1473_);
lean_inc(v_nextMacroScope_1472_);
lean_inc(v_env_1471_);
lean_dec(v___x_1469_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1499_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
uint64_t v_tid_1483_; lean_object* v_traces_1484_; lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1498_; 
v_tid_1483_ = lean_ctor_get_uint64(v_traceState_1470_, sizeof(void*)*1);
v_traces_1484_ = lean_ctor_get(v_traceState_1470_, 0);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_traceState_1470_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1486_ = v_traceState_1470_;
v_isShared_1487_ = v_isSharedCheck_1498_;
goto v_resetjp_1485_;
}
else
{
lean_inc(v_traces_1484_);
lean_dec(v_traceState_1470_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1498_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
lean_object* v___x_1488_; lean_object* v___x_1490_; 
v___x_1488_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1428_, v_traces_1484_);
lean_dec_ref(v_traces_1484_);
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 0, v___x_1488_);
v___x_1490_ = v___x_1486_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v___x_1488_);
lean_ctor_set_uint64(v_reuseFailAlloc_1497_, sizeof(void*)*1, v_tid_1483_);
v___x_1490_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
lean_object* v___x_1492_; 
if (v_isShared_1482_ == 0)
{
lean_ctor_set(v___x_1481_, 4, v___x_1490_);
v___x_1492_ = v___x_1481_;
goto v_reusejp_1491_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v_env_1471_);
lean_ctor_set(v_reuseFailAlloc_1496_, 1, v_nextMacroScope_1472_);
lean_ctor_set(v_reuseFailAlloc_1496_, 2, v_ngen_1473_);
lean_ctor_set(v_reuseFailAlloc_1496_, 3, v_auxDeclNGen_1474_);
lean_ctor_set(v_reuseFailAlloc_1496_, 4, v___x_1490_);
lean_ctor_set(v_reuseFailAlloc_1496_, 5, v_cache_1475_);
lean_ctor_set(v_reuseFailAlloc_1496_, 6, v_recordedDeps_1476_);
lean_ctor_set(v_reuseFailAlloc_1496_, 7, v_messages_1477_);
lean_ctor_set(v_reuseFailAlloc_1496_, 8, v_infoState_1478_);
lean_ctor_set(v_reuseFailAlloc_1496_, 9, v_snapshotTasks_1479_);
v___x_1492_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1491_;
}
v_reusejp_1491_:
{
lean_object* v___x_1493_; lean_object* v___y_1494_; uint8_t v___y_1495_; 
v___x_1493_ = lean_st_ref_put(v___y_1434_, v___x_1492_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3___redArg(v_fst_1436_);
v___y_1494_ = _res.v0;
v___y_1495_ = _res.v1;
}
lean_dec(v_fst_1436_);
struct lean_results_1 _res = {v___y_1494_, v___y_1495_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1462_;
}
}
else
{
goto v___jp_1462_;
}
}
v___jp_1500_:
{
double v___x_1502_; double v___x_1503_; double v___x_1504_; uint8_t v___x_1505_; 
v___x_1502_ = lean_unbox_float(v_snd_1448_);
v___x_1503_ = lean_unbox_float(v_fst_1447_);
v___x_1504_ = lean_float_sub(v___x_1502_, v___x_1503_);
v___x_1505_ = lean_float_decLt(v___y_1501_, v___x_1504_);
v___y_1468_ = v___x_1505_;
goto v___jp_1467_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2___boxed(lean_object* v_cls_1516_, lean_object* v_collapsed_1517_, lean_object* v_tag_1518_, lean_object* v_opts_1519_, lean_object* v_clsEnabled_1520_, lean_object* v_oldTraces_1521_, lean_object* v_msg_1522_, lean_object* v_resStartStop_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_){
_start:
{
uint8_t v_collapsed_boxed_1529_; uint8_t v_clsEnabled_boxed_1530_; lean_object* v_res_1531_; 
v_collapsed_boxed_1529_ = lean_unbox(v_collapsed_1517_);
v_clsEnabled_boxed_1530_ = lean_unbox(v_clsEnabled_1520_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2(v_cls_1516_, v_collapsed_boxed_1529_, v_tag_1518_, v_opts_1519_, v_clsEnabled_boxed_1530_, v_oldTraces_1521_, v_msg_1522_, v_resStartStop_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_);
v_res_1531_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1531_, 0, _res.v0);
}
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
lean_dec(v___y_1525_);
lean_dec_ref(v___y_1524_);
lean_dec_ref(v_opts_1519_);
return v_res_1531_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_toBelow(lean_object* v_below_1532_, lean_object* v_numIndParams_1533_, lean_object* v_positions_1534_, lean_object* v_fnIndex_1535_, lean_object* v_recArg_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_){
_start:
{
lean_object* v_toCold_1542_; lean_object* v_options_1543_; lean_object* v_inheritedTraceOptions_1544_; uint8_t v_hasTrace_1545_; lean_object* v___x_1546_; lean_object* v___f_1547_; 
v_toCold_1542_ = lean_ctor_get(v_a_1539_, 0);
v_options_1543_ = lean_ctor_get(v_toCold_1542_, 2);
v_inheritedTraceOptions_1544_ = lean_ctor_get(v_toCold_1542_, 11);
v_hasTrace_1545_ = lean_ctor_get_uint8(v_options_1543_, sizeof(void*)*1);
v___x_1546_ = l_Lean_instInhabitedExpr;
lean_inc_ref(v_below_1532_);
lean_inc_ref(v_recArg_1536_);
v___f_1547_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_toBelow___lam__0___boxed), 11, 4);
lean_closure_set(v___f_1547_, 0, v___x_1546_);
lean_closure_set(v___f_1547_, 1, v_fnIndex_1535_);
lean_closure_set(v___f_1547_, 2, v_recArg_1536_);
lean_closure_set(v___f_1547_, 3, v_below_1532_);
if (v_hasTrace_1545_ == 0)
{
lean_dec_ref(v_recArg_1536_);
return l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg(v_below_1532_, v_numIndParams_1533_, v_positions_1534_, v___f_1547_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_);
}
else
{
lean_object* v___f_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; uint8_t v___x_1554_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v_a_1558_; lean_object* v___y_1572_; lean_object* v___y_1573_; lean_object* v_a_1574_; 
lean_inc_ref(v_below_1532_);
v___f_1550_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_toBelow___lam__1___boxed), 8, 2);
lean_closure_set(v___f_1550_, 0, v_below_1532_);
lean_closure_set(v___f_1550_, 1, v_recArg_1536_);
v___x_1551_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3));
v___x_1552_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___closed__0));
v___x_1553_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__22, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__22_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__22);
v___x_1554_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1544_, v_options_1543_, v___x_1553_);
if (v___x_1554_ == 0)
{
lean_object* v___x_1599_; uint8_t v___x_1600_; 
v___x_1599_ = l_Lean_trace_profiler;
v___x_1600_ = l_Lean_Option_get___at___00Lean_Elab_Structural_toBelow_spec__1(v_options_1543_, v___x_1599_);
if (v___x_1600_ == 0)
{
lean_dec_ref(v___f_1550_);
return l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg(v_below_1532_, v_numIndParams_1533_, v_positions_1534_, v___f_1547_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_);
}
else
{
goto v___jp_1584_;
}
}
else
{
goto v___jp_1584_;
}
v___jp_1555_:
{
lean_object* v___x_1559_; double v___x_1560_; double v___x_1561_; double v___x_1562_; double v___x_1563_; double v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; 
v___x_1559_ = lean_io_mono_nanos_now();
v___x_1560_ = lean_float_of_nat(v___y_1557_);
lean_dec(v___y_1557_);
v___x_1561_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1562_ = lean_float_div(v___x_1560_, v___x_1561_);
v___x_1563_ = lean_float_of_nat(v___x_1559_);
lean_dec(v___x_1559_);
v___x_1564_ = lean_float_div(v___x_1563_, v___x_1561_);
v___x_1565_ = lean_box_float(v___x_1562_);
v___x_1566_ = lean_box_float(v___x_1564_);
v___x_1567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1565_);
lean_ctor_set(v___x_1567_, 1, v___x_1566_);
v___x_1568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1568_, 0, v_a_1558_);
lean_ctor_set(v___x_1568_, 1, v___x_1567_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2(v___x_1551_, v_hasTrace_1545_, v___x_1552_, v_options_1543_, v___x_1554_, v___y_1556_, v___f_1550_, v___x_1568_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_);
}
v___jp_1571_:
{
lean_object* v___x_1575_; double v___x_1576_; double v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1575_ = lean_io_get_num_heartbeats();
v___x_1576_ = lean_float_of_nat(v___y_1572_);
lean_dec(v___y_1572_);
v___x_1577_ = lean_float_of_nat(v___x_1575_);
lean_dec(v___x_1575_);
v___x_1578_ = lean_box_float(v___x_1576_);
v___x_1579_ = lean_box_float(v___x_1577_);
v___x_1580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1580_, 0, v___x_1578_);
lean_ctor_set(v___x_1580_, 1, v___x_1579_);
v___x_1581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1581_, 0, v_a_1574_);
lean_ctor_set(v___x_1581_, 1, v___x_1580_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2(v___x_1551_, v_hasTrace_1545_, v___x_1552_, v_options_1543_, v___x_1554_, v___y_1573_, v___f_1550_, v___x_1581_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_);
}
v___jp_1584_:
{
lean_object* v___y_1585_; uint8_t v___y_1586_; lean_object* v___x_1587_; uint8_t v___x_1588_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Elab_Structural_toBelow_spec__0___redArg(v_a_1540_);
v___y_1585_ = _res.v0;
v___y_1586_ = _res.v1;
}
v___x_1587_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1588_ = l_Lean_Option_get___at___00Lean_Elab_Structural_toBelow_spec__1(v_options_1543_, v___x_1587_);
if (v___x_1588_ == 0)
{
lean_object* v___x_1589_; lean_object* v___y_1590_; uint8_t v___y_1591_; 
v___x_1589_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg(v_below_1532_, v_numIndParams_1533_, v_positions_1534_, v___f_1547_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_);
v___y_1590_ = _res.v0;
v___y_1591_ = _res.v1;
}
if (v___y_1591_ == 0)
{
lean_object* v___x_1592_; 
v___x_1592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1592_, 0, v___y_1590_);
v___y_1556_ = v___y_1585_;
v___y_1557_ = v___x_1589_;
v_a_1558_ = v___x_1592_;
goto v___jp_1555_;
}
else
{
lean_object* v___x_1593_; 
v___x_1593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1593_, 0, v___y_1590_);
v___y_1556_ = v___y_1585_;
v___y_1557_ = v___x_1589_;
v_a_1558_ = v___x_1593_;
goto v___jp_1555_;
}
}
else
{
lean_object* v___x_1594_; lean_object* v___y_1595_; uint8_t v___y_1596_; 
v___x_1594_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg(v_below_1532_, v_numIndParams_1533_, v_positions_1534_, v___f_1547_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_);
v___y_1595_ = _res.v0;
v___y_1596_ = _res.v1;
}
if (v___y_1596_ == 0)
{
lean_object* v___x_1597_; 
v___x_1597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1597_, 0, v___y_1595_);
v___y_1572_ = v___x_1594_;
v___y_1573_ = v___y_1585_;
v_a_1574_ = v___x_1597_;
goto v___jp_1571_;
}
else
{
lean_object* v___x_1598_; 
v___x_1598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1598_, 0, v___y_1595_);
v___y_1572_ = v___x_1594_;
v___y_1573_ = v___y_1585_;
v_a_1574_ = v___x_1598_;
goto v___jp_1571_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_toBelow___boxed(lean_object* v_below_1603_, lean_object* v_numIndParams_1604_, lean_object* v_positions_1605_, lean_object* v_fnIndex_1606_, lean_object* v_recArg_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_){
_start:
{
lean_object* v_res_1613_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_toBelow(v_below_1603_, v_numIndParams_1604_, v_positions_1605_, v_fnIndex_1606_, v_recArg_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_);
v_res_1613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1613_, 0, _res.v0);
}
lean_dec(v_a_1611_);
lean_dec_ref(v_a_1610_);
lean_dec(v_a_1609_);
lean_dec_ref(v_a_1608_);
return v_res_1613_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3(lean_object* v_00_u03b1_1614_, lean_object* v_x_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3___redArg(v_x_1615_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1623_, lean_object* v_x_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_){
_start:
{
lean_object* v_res_1630_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Elab_Structural_toBelow_spec__2_spec__3(v_00_u03b1_1623_, v_x_1624_, v___y_1625_, v___y_1626_, v___y_1627_, v___y_1628_);
v_res_1630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1630_, 0, _res.v0);
}
lean_dec(v___y_1628_);
lean_dec_ref(v___y_1627_);
lean_dec(v___y_1626_);
lean_dec_ref(v___y_1625_);
lean_dec_ref(v_x_1624_);
return v_res_1630_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg___lam__0(lean_object* v_k_1631_, lean_object* v___y_1632_, lean_object* v_b_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_){
_start:
{
lean_object* v___x_1639_; 
lean_inc(v___y_1637_);
lean_inc_ref(v___y_1636_);
lean_inc(v___y_1635_);
lean_inc_ref(v___y_1634_);
lean_inc(v___y_1632_);
v___x_1639_ = lean_apply_7(v_k_1631_, v_b_1633_, v___y_1632_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1639_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1639_);
lean_dec_ref(v___x_1639_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg___lam__0___boxed(lean_object* v_k_1640_, lean_object* v___y_1641_, lean_object* v_b_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_){
_start:
{
lean_object* v_res_1648_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg___lam__0(v_k_1640_, v___y_1641_, v_b_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_);
v_res_1648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1648_, 0, _res.v0);
}
lean_dec(v___y_1646_);
lean_dec_ref(v___y_1645_);
lean_dec(v___y_1644_);
lean_dec_ref(v___y_1643_);
lean_dec(v___y_1641_);
return v_res_1648_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg(lean_object* v_name_1649_, uint8_t v_bi_1650_, lean_object* v_type_1651_, lean_object* v_k_1652_, uint8_t v_kind_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_){
_start:
{
lean_object* v___f_1660_; lean_object* v___y_1661_; uint8_t v___y_1662_; 
lean_inc(v___y_1654_);
v___f_1660_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1660_, 0, v_k_1652_);
lean_closure_set(v___f_1660_, 1, v___y_1654_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1649_, v_bi_1650_, v_type_1651_, v___f_1660_, v_kind_1653_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_);
v___y_1661_ = _res.v0;
v___y_1662_ = _res.v1;
}
if (v___y_1662_ == 0)
{
struct lean_results_1 _res = {v___y_1661_, v___y_1662_};
return _res;
}
else
{
uint8_t v_tag_1663_; 
v_tag_1663_ = 1;
struct lean_results_1 _res = {v___y_1661_, v_tag_1663_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg___boxed(lean_object* v_name_1664_, lean_object* v_bi_1665_, lean_object* v_type_1666_, lean_object* v_k_1667_, lean_object* v_kind_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_){
_start:
{
uint8_t v_bi_boxed_1675_; uint8_t v_kind_boxed_1676_; lean_object* v_res_1677_; 
v_bi_boxed_1675_ = lean_unbox(v_bi_1665_);
v_kind_boxed_1676_ = lean_unbox(v_kind_1668_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg(v_name_1664_, v_bi_boxed_1675_, v_type_1666_, v_k_1667_, v_kind_boxed_1676_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_);
v_res_1677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1677_, 0, _res.v0);
}
lean_dec(v___y_1673_);
lean_dec_ref(v___y_1672_);
lean_dec(v___y_1671_);
lean_dec_ref(v___y_1670_);
lean_dec(v___y_1669_);
return v_res_1677_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2(lean_object* v_00_u03b1_1678_, lean_object* v_name_1679_, uint8_t v_bi_1680_, lean_object* v_type_1681_, lean_object* v_k_1682_, uint8_t v_kind_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg(v_name_1679_, v_bi_1680_, v_type_1681_, v_k_1682_, v_kind_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___boxed(lean_object* v_00_u03b1_1692_, lean_object* v_name_1693_, lean_object* v_bi_1694_, lean_object* v_type_1695_, lean_object* v_k_1696_, lean_object* v_kind_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_){
_start:
{
uint8_t v_bi_boxed_1704_; uint8_t v_kind_boxed_1705_; lean_object* v_res_1706_; 
v_bi_boxed_1704_ = lean_unbox(v_bi_1694_);
v_kind_boxed_1705_ = lean_unbox(v_kind_1697_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2(v_00_u03b1_1692_, v_name_1693_, v_bi_boxed_1704_, v_type_1695_, v_k_1696_, v_kind_boxed_1705_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_);
v_res_1706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1706_, 0, _res.v0);
}
lean_dec(v___y_1702_);
lean_dec_ref(v___y_1701_);
lean_dec(v___y_1700_);
lean_dec_ref(v___y_1699_);
lean_dec(v___y_1698_);
return v_res_1706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg___lam__0(lean_object* v_k_1707_, lean_object* v___y_1708_, lean_object* v_b_1709_, lean_object* v_c_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_){
_start:
{
lean_object* v___x_1716_; 
lean_inc(v___y_1714_);
lean_inc_ref(v___y_1713_);
lean_inc(v___y_1712_);
lean_inc_ref(v___y_1711_);
lean_inc(v___y_1708_);
v___x_1716_ = lean_apply_8(v_k_1707_, v_b_1709_, v_c_1710_, v___y_1708_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1716_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1716_);
lean_dec_ref(v___x_1716_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg___lam__0___boxed(lean_object* v_k_1717_, lean_object* v___y_1718_, lean_object* v_b_1719_, lean_object* v_c_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_){
_start:
{
lean_object* v_res_1726_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg___lam__0(v_k_1717_, v___y_1718_, v_b_1719_, v_c_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_);
v_res_1726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1726_, 0, _res.v0);
}
lean_dec(v___y_1724_);
lean_dec_ref(v___y_1723_);
lean_dec(v___y_1722_);
lean_dec_ref(v___y_1721_);
lean_dec(v___y_1718_);
return v_res_1726_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg(lean_object* v_e_1727_, lean_object* v_maxFVars_1728_, lean_object* v_k_1729_, uint8_t v_cleanupAnnotations_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_){
_start:
{
lean_object* v___f_1737_; uint8_t v___x_1738_; uint8_t v___x_1739_; lean_object* v___x_1740_; lean_object* v___y_1741_; uint8_t v___y_1742_; 
lean_inc(v___y_1731_);
v___f_1737_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1737_, 0, v_k_1729_);
lean_closure_set(v___f_1737_, 1, v___y_1731_);
v___x_1738_ = 1;
v___x_1739_ = 0;
v___x_1740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1740_, 0, v_maxFVars_1728_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_1727_, v___x_1738_, v___x_1739_, v___x_1738_, v___x_1739_, v___x_1740_, v___f_1737_, v_cleanupAnnotations_1730_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
v___y_1741_ = _res.v0;
v___y_1742_ = _res.v1;
}
lean_dec_ref_known(v___x_1740_, 1);
if (v___y_1742_ == 0)
{
struct lean_results_1 _res = {v___y_1741_, v___y_1742_};
return _res;
}
else
{
uint8_t v_tag_1743_; 
v_tag_1743_ = 1;
struct lean_results_1 _res = {v___y_1741_, v_tag_1743_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg___boxed(lean_object* v_e_1744_, lean_object* v_maxFVars_1745_, lean_object* v_k_1746_, lean_object* v_cleanupAnnotations_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1754_; lean_object* v_res_1755_; 
v_cleanupAnnotations_boxed_1754_ = lean_unbox(v_cleanupAnnotations_1747_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg(v_e_1744_, v_maxFVars_1745_, v_k_1746_, v_cleanupAnnotations_boxed_1754_, v___y_1748_, v___y_1749_, v___y_1750_, v___y_1751_, v___y_1752_);
v_res_1755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1755_, 0, _res.v0);
}
lean_dec(v___y_1752_);
lean_dec_ref(v___y_1751_);
lean_dec(v___y_1750_);
lean_dec_ref(v___y_1749_);
lean_dec(v___y_1748_);
return v_res_1755_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8(lean_object* v_00_u03b1_1756_, lean_object* v_e_1757_, lean_object* v_maxFVars_1758_, lean_object* v_k_1759_, uint8_t v_cleanupAnnotations_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_){
_start:
{
return l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg(v_e_1757_, v_maxFVars_1758_, v_k_1759_, v_cleanupAnnotations_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___boxed(lean_object* v_00_u03b1_1769_, lean_object* v_e_1770_, lean_object* v_maxFVars_1771_, lean_object* v_k_1772_, lean_object* v_cleanupAnnotations_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1780_; lean_object* v_res_1781_; 
v_cleanupAnnotations_boxed_1780_ = lean_unbox(v_cleanupAnnotations_1773_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8(v_00_u03b1_1769_, v_e_1770_, v_maxFVars_1771_, v_k_1772_, v_cleanupAnnotations_boxed_1780_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_);
v_res_1781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1781_, 0, _res.v0);
}
lean_dec(v___y_1778_);
lean_dec_ref(v___y_1777_);
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
lean_dec(v___y_1774_);
return v_res_1781_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__0(lean_object* v_f_1782_, lean_object* v_x_1783_){
_start:
{
lean_object* v_fnName_1784_; uint8_t v___x_1785_; 
v_fnName_1784_ = lean_ctor_get(v_x_1783_, 0);
v___x_1785_ = l_Lean_Expr_isConstOf(v_f_1782_, v_fnName_1784_);
return v___x_1785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__0___boxed(lean_object* v_f_1786_, lean_object* v_x_1787_){
_start:
{
uint8_t v_res_1788_; lean_object* v_r_1789_; 
v_res_1788_ = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__0(v_f_1786_, v_x_1787_);
lean_dec_ref(v_x_1787_);
lean_dec_ref(v_f_1786_);
v_r_1789_ = lean_box(v_res_1788_);
return v_r_1789_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___redArg(lean_object* v_msg_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_){
_start:
{
lean_object* v_ref_1796_; lean_object* v___y_1797_; uint8_t v___y_1798_; lean_object* v___x_1799_; uint8_t v_tag_1800_; 
v_ref_1796_ = lean_ctor_get(v___y_1793_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0_spec__0(v_msg_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_);
v___y_1797_ = _res.v0;
v___y_1798_ = _res.v1;
}
lean_inc(v_ref_1796_);
v___x_1799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1799_, 0, v_ref_1796_);
lean_ctor_set(v___x_1799_, 1, v___y_1797_);
v_tag_1800_ = 1;
struct lean_results_1 _res = {v___x_1799_, v_tag_1800_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___redArg___boxed(lean_object* v_msg_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_){
_start:
{
lean_object* v_res_1807_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___redArg(v_msg_1801_, v___y_1802_, v___y_1803_, v___y_1804_, v___y_1805_);
v_res_1807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1807_, 0, _res.v0);
}
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1804_);
lean_dec(v___y_1803_);
lean_dec_ref(v___y_1802_);
return v_res_1807_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7___redArg(lean_object* v_cls_1808_, lean_object* v_msg_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_){
_start:
{
lean_object* v_ref_1815_; lean_object* v___y_1816_; uint8_t v___y_1817_; lean_object* v___x_1818_; lean_object* v_traceState_1819_; lean_object* v_env_1820_; lean_object* v_nextMacroScope_1821_; lean_object* v_ngen_1822_; lean_object* v_auxDeclNGen_1823_; lean_object* v_cache_1824_; lean_object* v_recordedDeps_1825_; lean_object* v_messages_1826_; lean_object* v_infoState_1827_; lean_object* v_snapshotTasks_1828_; lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1856_; 
v_ref_1815_ = lean_ctor_get(v___y_1812_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0_spec__0(v_msg_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_);
v___y_1816_ = _res.v0;
v___y_1817_ = _res.v1;
}
v___x_1818_ = lean_st_ref_take(v___y_1813_);
v_traceState_1819_ = lean_ctor_get(v___x_1818_, 4);
v_env_1820_ = lean_ctor_get(v___x_1818_, 0);
v_nextMacroScope_1821_ = lean_ctor_get(v___x_1818_, 1);
v_ngen_1822_ = lean_ctor_get(v___x_1818_, 2);
v_auxDeclNGen_1823_ = lean_ctor_get(v___x_1818_, 3);
v_cache_1824_ = lean_ctor_get(v___x_1818_, 5);
v_recordedDeps_1825_ = lean_ctor_get(v___x_1818_, 6);
v_messages_1826_ = lean_ctor_get(v___x_1818_, 7);
v_infoState_1827_ = lean_ctor_get(v___x_1818_, 8);
v_snapshotTasks_1828_ = lean_ctor_get(v___x_1818_, 9);
v_isSharedCheck_1856_ = !lean_is_exclusive(v___x_1818_);
if (v_isSharedCheck_1856_ == 0)
{
v___x_1830_ = v___x_1818_;
v_isShared_1831_ = v_isSharedCheck_1856_;
goto v_resetjp_1829_;
}
else
{
lean_inc(v_snapshotTasks_1828_);
lean_inc(v_infoState_1827_);
lean_inc(v_messages_1826_);
lean_inc(v_recordedDeps_1825_);
lean_inc(v_cache_1824_);
lean_inc(v_traceState_1819_);
lean_inc(v_auxDeclNGen_1823_);
lean_inc(v_ngen_1822_);
lean_inc(v_nextMacroScope_1821_);
lean_inc(v_env_1820_);
lean_dec(v___x_1818_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1856_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
uint64_t v_tid_1832_; lean_object* v_traces_1833_; lean_object* v___x_1835_; uint8_t v_isShared_1836_; uint8_t v_isSharedCheck_1855_; 
v_tid_1832_ = lean_ctor_get_uint64(v_traceState_1819_, sizeof(void*)*1);
v_traces_1833_ = lean_ctor_get(v_traceState_1819_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v_traceState_1819_);
if (v_isSharedCheck_1855_ == 0)
{
v___x_1835_ = v_traceState_1819_;
v_isShared_1836_ = v_isSharedCheck_1855_;
goto v_resetjp_1834_;
}
else
{
lean_inc(v_traces_1833_);
lean_dec(v_traceState_1819_);
v___x_1835_ = lean_box(0);
v_isShared_1836_ = v_isSharedCheck_1855_;
goto v_resetjp_1834_;
}
v_resetjp_1834_:
{
lean_object* v___x_1837_; lean_object* v___x_1838_; double v___x_1839_; uint8_t v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1848_; 
v___x_1837_ = lean_box(0);
v___x_1838_ = lean_box(0);
v___x_1839_ = lean_float_of_bits(0ULL);
v___x_1840_ = 0;
v___x_1841_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___closed__0));
v___x_1842_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1842_, 0, v_cls_1808_);
lean_ctor_set(v___x_1842_, 1, v___x_1838_);
lean_ctor_set(v___x_1842_, 2, v___x_1841_);
lean_ctor_set_float(v___x_1842_, sizeof(void*)*3, v___x_1839_);
lean_ctor_set_float(v___x_1842_, sizeof(void*)*3 + 8, v___x_1839_);
lean_ctor_set_uint8(v___x_1842_, sizeof(void*)*3 + 16, v___x_1840_);
v___x_1843_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__0___closed__1));
v___x_1844_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1842_);
lean_ctor_set(v___x_1844_, 1, v___y_1816_);
lean_ctor_set(v___x_1844_, 2, v___x_1843_);
lean_inc(v_ref_1815_);
v___x_1845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1845_, 0, v_ref_1815_);
lean_ctor_set(v___x_1845_, 1, v___x_1844_);
v___x_1846_ = l_Lean_PersistentArray_push___redArg(v_traces_1833_, v___x_1845_);
if (v_isShared_1836_ == 0)
{
lean_ctor_set(v___x_1835_, 0, v___x_1846_);
v___x_1848_ = v___x_1835_;
goto v_reusejp_1847_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v___x_1846_);
lean_ctor_set_uint64(v_reuseFailAlloc_1854_, sizeof(void*)*1, v_tid_1832_);
v___x_1848_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1847_;
}
v_reusejp_1847_:
{
lean_object* v___x_1850_; 
if (v_isShared_1831_ == 0)
{
lean_ctor_set(v___x_1830_, 4, v___x_1848_);
v___x_1850_ = v___x_1830_;
goto v_reusejp_1849_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_env_1820_);
lean_ctor_set(v_reuseFailAlloc_1853_, 1, v_nextMacroScope_1821_);
lean_ctor_set(v_reuseFailAlloc_1853_, 2, v_ngen_1822_);
lean_ctor_set(v_reuseFailAlloc_1853_, 3, v_auxDeclNGen_1823_);
lean_ctor_set(v_reuseFailAlloc_1853_, 4, v___x_1848_);
lean_ctor_set(v_reuseFailAlloc_1853_, 5, v_cache_1824_);
lean_ctor_set(v_reuseFailAlloc_1853_, 6, v_recordedDeps_1825_);
lean_ctor_set(v_reuseFailAlloc_1853_, 7, v_messages_1826_);
lean_ctor_set(v_reuseFailAlloc_1853_, 8, v_infoState_1827_);
lean_ctor_set(v_reuseFailAlloc_1853_, 9, v_snapshotTasks_1828_);
v___x_1850_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1849_;
}
v_reusejp_1849_:
{
lean_object* v___x_1851_; uint8_t v_tag_1852_; 
v___x_1851_ = lean_st_ref_put(v___y_1813_, v___x_1850_);
v_tag_1852_ = 0;
struct lean_results_1 _res = {v___x_1837_, v_tag_1852_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7___redArg___boxed(lean_object* v_cls_1857_, lean_object* v_msg_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_){
_start:
{
lean_object* v_res_1864_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7___redArg(v_cls_1857_, v_msg_1858_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_);
v_res_1864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1864_, 0, _res.v0);
}
lean_dec(v___y_1862_);
lean_dec_ref(v___y_1861_);
lean_dec(v___y_1860_);
lean_dec_ref(v___y_1859_);
return v_res_1864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3___lam__0(lean_object* v_k_1865_, uint8_t v_usedLetOnly_1866_, lean_object* v_x_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_){
_start:
{
lean_object* v___x_1874_; 
lean_inc(v___y_1872_);
lean_inc_ref(v___y_1871_);
lean_inc(v___y_1870_);
lean_inc_ref(v___y_1869_);
lean_inc(v___y_1868_);
lean_inc_ref(v_x_1867_);
v___x_1874_ = lean_apply_7(v_k_1865_, v_x_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, lean_box(0));
if (lean_ptr_tag(v___x_1874_) == 0)
{
lean_object* v_a_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; uint8_t v___x_1879_; uint8_t v___x_1880_; lean_object* v___y_1881_; uint8_t v___y_1882_; 
v_a_1875_ = lean_ctor_get(v___x_1874_, 0);
lean_inc(v_a_1875_);
lean_dec_ref_known(v___x_1874_, 1);
v___x_1876_ = lean_unsigned_to_nat(1u);
v___x_1877_ = lean_mk_empty_array_with_capacity(v___x_1876_);
v___x_1878_ = lean_array_push(v___x_1877_, v_x_1867_);
v___x_1879_ = 0;
v___x_1880_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v___x_1878_, v_a_1875_, v_usedLetOnly_1866_, v___x_1879_, v___x_1880_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_);
v___y_1881_ = _res.v0;
v___y_1882_ = _res.v1;
}
lean_dec_ref(v___x_1878_);
struct lean_results_1 _res = {v___y_1881_, v___y_1882_};
return _res;
}
else
{
lean_dec_ref(v_x_1867_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1874_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1874_);
lean_dec_ref(v___x_1874_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3___lam__0___boxed(lean_object* v_k_1883_, lean_object* v_usedLetOnly_1884_, lean_object* v_x_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_){
_start:
{
uint8_t v_usedLetOnly_boxed_1892_; lean_object* v_res_1893_; 
v_usedLetOnly_boxed_1892_ = lean_unbox(v_usedLetOnly_1884_);
{
struct lean_results_1 _res = l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3___lam__0(v_k_1883_, v_usedLetOnly_boxed_1892_, v_x_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_);
v_res_1893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1893_, 0, _res.v0);
}
lean_dec(v___y_1890_);
lean_dec_ref(v___y_1889_);
lean_dec(v___y_1888_);
lean_dec_ref(v___y_1887_);
lean_dec(v___y_1886_);
return v_res_1893_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3___redArg(lean_object* v_name_1894_, lean_object* v_type_1895_, lean_object* v_val_1896_, lean_object* v_k_1897_, uint8_t v_nondep_1898_, uint8_t v_kind_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v___f_1906_; lean_object* v___y_1907_; uint8_t v___y_1908_; 
lean_inc(v___y_1900_);
v___f_1906_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1906_, 0, v_k_1897_);
lean_closure_set(v___f_1906_, 1, v___y_1900_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1894_, v_type_1895_, v_val_1896_, v___f_1906_, v_nondep_1898_, v_kind_1899_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
v___y_1907_ = _res.v0;
v___y_1908_ = _res.v1;
}
if (v___y_1908_ == 0)
{
struct lean_results_1 _res = {v___y_1907_, v___y_1908_};
return _res;
}
else
{
uint8_t v_tag_1909_; 
v_tag_1909_ = 1;
struct lean_results_1 _res = {v___y_1907_, v_tag_1909_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3___redArg___boxed(lean_object* v_name_1910_, lean_object* v_type_1911_, lean_object* v_val_1912_, lean_object* v_k_1913_, lean_object* v_nondep_1914_, lean_object* v_kind_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_){
_start:
{
uint8_t v_nondep_boxed_1922_; uint8_t v_kind_boxed_1923_; lean_object* v_res_1924_; 
v_nondep_boxed_1922_ = lean_unbox(v_nondep_1914_);
v_kind_boxed_1923_ = lean_unbox(v_kind_1915_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3___redArg(v_name_1910_, v_type_1911_, v_val_1912_, v_k_1913_, v_nondep_boxed_1922_, v_kind_boxed_1923_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_);
v_res_1924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1924_, 0, _res.v0);
}
lean_dec(v___y_1920_);
lean_dec_ref(v___y_1919_);
lean_dec(v___y_1918_);
lean_dec_ref(v___y_1917_);
lean_dec(v___y_1916_);
return v_res_1924_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3(lean_object* v_name_1925_, lean_object* v_type_1926_, lean_object* v_val_1927_, lean_object* v_k_1928_, uint8_t v_nondep_1929_, uint8_t v_kind_1930_, uint8_t v_usedLetOnly_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_){
_start:
{
lean_object* v___x_1938_; lean_object* v___f_1939_; 
v___x_1938_ = lean_box(v_usedLetOnly_1931_);
v___f_1939_ = lean_alloc_closure((void*)(l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1939_, 0, v_k_1928_);
lean_closure_set(v___f_1939_, 1, v___x_1938_);
return l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3___redArg(v_name_1925_, v_type_1926_, v_val_1927_, v___f_1939_, v_nondep_1929_, v_kind_1930_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_, v___y_1936_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3___boxed(lean_object* v_name_1942_, lean_object* v_type_1943_, lean_object* v_val_1944_, lean_object* v_k_1945_, lean_object* v_nondep_1946_, lean_object* v_kind_1947_, lean_object* v_usedLetOnly_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_){
_start:
{
uint8_t v_nondep_boxed_1955_; uint8_t v_kind_boxed_1956_; uint8_t v_usedLetOnly_boxed_1957_; lean_object* v_res_1958_; 
v_nondep_boxed_1955_ = lean_unbox(v_nondep_1946_);
v_kind_boxed_1956_ = lean_unbox(v_kind_1947_);
v_usedLetOnly_boxed_1957_ = lean_unbox(v_usedLetOnly_1948_);
{
struct lean_results_1 _res = l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3(v_name_1942_, v_type_1943_, v_val_1944_, v_k_1945_, v_nondep_boxed_1955_, v_kind_boxed_1956_, v_usedLetOnly_boxed_1957_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_);
v_res_1958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1958_, 0, _res.v0);
}
lean_dec(v___y_1953_);
lean_dec_ref(v___y_1952_);
lean_dec(v___y_1951_);
lean_dec_ref(v___y_1950_);
lean_dec(v___y_1949_);
return v_res_1958_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__5(lean_object* v_e_1959_, lean_object* v_as_1960_, size_t v_i_1961_, size_t v_stop_1962_){
_start:
{
uint8_t v___x_1963_; 
v___x_1963_ = lean_usize_dec_eq(v_i_1961_, v_stop_1962_);
if (v___x_1963_ == 0)
{
lean_object* v___x_1964_; lean_object* v_fnName_1965_; lean_object* v_recArgPos_1966_; uint8_t v___x_1967_; 
v___x_1964_ = lean_array_uget_borrowed(v_as_1960_, v_i_1961_);
v_fnName_1965_ = lean_ctor_get(v___x_1964_, 0);
v_recArgPos_1966_ = lean_ctor_get(v___x_1964_, 2);
lean_inc(v_recArgPos_1966_);
lean_inc(v_fnName_1965_);
v___x_1967_ = l_Lean_Elab_Structural_recArgHasLooseBVarsAt(v_fnName_1965_, v_recArgPos_1966_, v_e_1959_);
if (v___x_1967_ == 0)
{
size_t v___x_1968_; size_t v___x_1969_; 
v___x_1968_ = ((size_t)1ULL);
v___x_1969_ = lean_usize_add(v_i_1961_, v___x_1968_);
v_i_1961_ = v___x_1969_;
goto _start;
}
else
{
return v___x_1967_;
}
}
else
{
uint8_t v___x_1971_; 
v___x_1971_ = 0;
return v___x_1971_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__5___boxed(lean_object* v_e_1972_, lean_object* v_as_1973_, lean_object* v_i_1974_, lean_object* v_stop_1975_){
_start:
{
size_t v_i_boxed_1976_; size_t v_stop_boxed_1977_; uint8_t v_res_1978_; lean_object* v_r_1979_; 
v_i_boxed_1976_ = lean_unbox_usize(v_i_1974_);
lean_dec(v_i_1974_);
v_stop_boxed_1977_ = lean_unbox_usize(v_stop_1975_);
lean_dec(v_stop_1975_);
v_res_1978_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__5(v_e_1972_, v_as_1973_, v_i_boxed_1976_, v_stop_boxed_1977_);
lean_dec_ref(v_as_1973_);
lean_dec_ref(v_e_1972_);
v_r_1979_ = lean_box(v_res_1978_);
return v_r_1979_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__6(lean_object* v_a_1980_, lean_object* v_a_1981_){
_start:
{
if (!lean_is_scalar(v_a_1980_))
{
lean_object* v_head_1983_; lean_object* v_tail_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_1993_; 
v_head_1983_ = lean_ctor_get(v_a_1980_, 0);
v_tail_1984_ = lean_ctor_get(v_a_1980_, 1);
v_isSharedCheck_1993_ = !lean_is_exclusive(v_a_1980_);
if (v_isSharedCheck_1993_ == 0)
{
v___x_1986_ = v_a_1980_;
v_isShared_1987_ = v_isSharedCheck_1993_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_tail_1984_);
lean_inc(v_head_1983_);
lean_dec(v_a_1980_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_1993_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___x_1988_; lean_object* v___x_1990_; 
v___x_1988_ = l_Lean_MessageData_ofExpr(v_head_1983_);
if (v_isShared_1987_ == 0)
{
lean_ctor_set(v___x_1986_, 1, v_a_1981_);
lean_ctor_set(v___x_1986_, 0, v___x_1988_);
v___x_1990_ = v___x_1986_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v___x_1988_);
lean_ctor_set(v_reuseFailAlloc_1992_, 1, v_a_1981_);
v___x_1990_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
v_a_1980_ = v_tail_1984_;
v_a_1981_ = v___x_1990_;
goto _start;
}
}
}
else
{
lean_object* v___x_1982_; 
v___x_1982_ = l_List_reverse___redArg(v_a_1981_);
return v___x_1982_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__6(lean_object* v_msg_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_){
_start:
{
lean_object* v___x_2001_; lean_object* v_toApplicative_2002_; lean_object* v_toFunctor_2003_; lean_object* v_toSeq_2004_; lean_object* v_toSeqLeft_2005_; lean_object* v_toSeqRight_2006_; lean_object* v___f_2007_; lean_object* v___f_2008_; lean_object* v___f_2009_; lean_object* v___f_2010_; lean_object* v___x_2011_; lean_object* v___f_2012_; lean_object* v___f_2013_; lean_object* v___f_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v_toApplicative_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2050_; 
v___x_2001_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1);
v_toApplicative_2002_ = lean_ctor_get(v___x_2001_, 0);
v_toFunctor_2003_ = lean_ctor_get(v_toApplicative_2002_, 0);
v_toSeq_2004_ = lean_ctor_get(v_toApplicative_2002_, 2);
v_toSeqLeft_2005_ = lean_ctor_get(v_toApplicative_2002_, 3);
v_toSeqRight_2006_ = lean_ctor_get(v_toApplicative_2002_, 4);
v___f_2007_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__2));
v___f_2008_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2003_, 2);
v___f_2009_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2009_, 0, v_toFunctor_2003_);
v___f_2010_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2010_, 0, v_toFunctor_2003_);
v___x_2011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2011_, 0, v___f_2009_);
lean_ctor_set(v___x_2011_, 1, v___f_2010_);
lean_inc(v_toSeqRight_2006_);
v___f_2012_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2012_, 0, v_toSeqRight_2006_);
lean_inc(v_toSeqLeft_2005_);
v___f_2013_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2013_, 0, v_toSeqLeft_2005_);
lean_inc(v_toSeq_2004_);
v___f_2014_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2014_, 0, v_toSeq_2004_);
v___x_2015_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2011_);
lean_ctor_set(v___x_2015_, 1, v___f_2007_);
lean_ctor_set(v___x_2015_, 2, v___f_2014_);
lean_ctor_set(v___x_2015_, 3, v___f_2013_);
lean_ctor_set(v___x_2015_, 4, v___f_2012_);
v___x_2016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2016_, 0, v___x_2015_);
lean_ctor_set(v___x_2016_, 1, v___f_2008_);
v___x_2017_ = l_StateRefT_x27_instMonad___redArg(v___x_2016_);
v_toApplicative_2018_ = lean_ctor_get(v___x_2017_, 0);
v_isSharedCheck_2050_ = !lean_is_exclusive(v___x_2017_);
if (v_isSharedCheck_2050_ == 0)
{
lean_object* v_unused_2051_; 
v_unused_2051_ = lean_ctor_get(v___x_2017_, 1);
lean_dec(v_unused_2051_);
v___x_2020_ = v___x_2017_;
v_isShared_2021_ = v_isSharedCheck_2050_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_toApplicative_2018_);
lean_dec(v___x_2017_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2050_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v_toFunctor_2022_; lean_object* v_toSeq_2023_; lean_object* v_toSeqLeft_2024_; lean_object* v_toSeqRight_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2048_; 
v_toFunctor_2022_ = lean_ctor_get(v_toApplicative_2018_, 0);
v_toSeq_2023_ = lean_ctor_get(v_toApplicative_2018_, 2);
v_toSeqLeft_2024_ = lean_ctor_get(v_toApplicative_2018_, 3);
v_toSeqRight_2025_ = lean_ctor_get(v_toApplicative_2018_, 4);
v_isSharedCheck_2048_ = !lean_is_exclusive(v_toApplicative_2018_);
if (v_isSharedCheck_2048_ == 0)
{
lean_object* v_unused_2049_; 
v_unused_2049_ = lean_ctor_get(v_toApplicative_2018_, 1);
lean_dec(v_unused_2049_);
v___x_2027_ = v_toApplicative_2018_;
v_isShared_2028_ = v_isSharedCheck_2048_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_toSeqRight_2025_);
lean_inc(v_toSeqLeft_2024_);
lean_inc(v_toSeq_2023_);
lean_inc(v_toFunctor_2022_);
lean_dec(v_toApplicative_2018_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2048_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
lean_object* v___f_2029_; lean_object* v___f_2030_; lean_object* v___f_2031_; lean_object* v___f_2032_; lean_object* v___x_2033_; lean_object* v___f_2034_; lean_object* v___f_2035_; lean_object* v___f_2036_; lean_object* v___x_2038_; 
v___f_2029_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__4));
v___f_2030_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__5));
lean_inc_ref(v_toFunctor_2022_);
v___f_2031_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2031_, 0, v_toFunctor_2022_);
v___f_2032_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2032_, 0, v_toFunctor_2022_);
v___x_2033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2033_, 0, v___f_2031_);
lean_ctor_set(v___x_2033_, 1, v___f_2032_);
v___f_2034_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2034_, 0, v_toSeqRight_2025_);
v___f_2035_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2035_, 0, v_toSeqLeft_2024_);
v___f_2036_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2036_, 0, v_toSeq_2023_);
if (v_isShared_2028_ == 0)
{
lean_ctor_set(v___x_2027_, 4, v___f_2034_);
lean_ctor_set(v___x_2027_, 3, v___f_2035_);
lean_ctor_set(v___x_2027_, 2, v___f_2036_);
lean_ctor_set(v___x_2027_, 1, v___f_2029_);
lean_ctor_set(v___x_2027_, 0, v___x_2033_);
v___x_2038_ = v___x_2027_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v___x_2033_);
lean_ctor_set(v_reuseFailAlloc_2047_, 1, v___f_2029_);
lean_ctor_set(v_reuseFailAlloc_2047_, 2, v___f_2036_);
lean_ctor_set(v_reuseFailAlloc_2047_, 3, v___f_2035_);
lean_ctor_set(v_reuseFailAlloc_2047_, 4, v___f_2034_);
v___x_2038_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
lean_object* v___x_2040_; 
if (v_isShared_2021_ == 0)
{
lean_ctor_set(v___x_2020_, 1, v___f_2030_);
lean_ctor_set(v___x_2020_, 0, v___x_2038_);
v___x_2040_ = v___x_2020_;
goto v_reusejp_2039_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v___x_2038_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v___f_2030_);
v___x_2040_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2039_;
}
v_reusejp_2039_:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_20870__overap_2044_; lean_object* v___x_2045_; 
v___x_2041_ = l_StateRefT_x27_instMonad___redArg(v___x_2040_);
v___x_2042_ = l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
v___x_2043_ = l_instInhabitedOfMonad___redArg(v___x_2041_, v___x_2042_);
v___x_20870__overap_2044_ = lean_panic_fn_borrowed(v___x_2043_, v_msg_1994_);
lean_dec(v___x_2043_);
lean_inc(v___y_1999_);
lean_inc_ref(v___y_1998_);
lean_inc(v___y_1997_);
lean_inc_ref(v___y_1996_);
lean_inc(v___y_1995_);
v___x_2045_ = lean_apply_6(v___x_20870__overap_2044_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2045_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2045_);
lean_dec_ref(v___x_2045_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__6___boxed(lean_object* v_msg_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_){
_start:
{
lean_object* v_res_2059_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__6(v_msg_2052_, v___y_2053_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_);
v_res_2059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2059_, 0, _res.v0);
}
lean_dec(v___y_2057_);
lean_dec_ref(v___y_2056_);
lean_dec(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec(v___y_2053_);
return v_res_2059_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18___redArg(lean_object* v_ref_2060_, lean_object* v_msg_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_){
_start:
{
lean_object* v_toCold_2068_; lean_object* v_currRecDepth_2069_; lean_object* v_ref_2070_; uint16_t v_optionFlags_2071_; uint8_t v_suppressElabErrors_2072_; uint8_t v_checkDeprecated_2073_; uint8_t v_isRecordingDeps_2074_; lean_object* v_ref_2075_; lean_object* v___x_2076_; lean_object* v___y_2077_; uint8_t v___y_2078_; 
v_toCold_2068_ = lean_ctor_get(v___y_2065_, 0);
v_currRecDepth_2069_ = lean_ctor_get(v___y_2065_, 1);
v_ref_2070_ = lean_ctor_get(v___y_2065_, 2);
v_optionFlags_2071_ = lean_ctor_get_uint16(v___y_2065_, sizeof(void*)*3);
v_suppressElabErrors_2072_ = lean_ctor_get_uint8(v___y_2065_, sizeof(void*)*3 + 2);
v_checkDeprecated_2073_ = lean_ctor_get_uint8(v___y_2065_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2074_ = lean_ctor_get_uint8(v___y_2065_, sizeof(void*)*3 + 4);
v_ref_2075_ = l_Lean_replaceRef(v_ref_2060_, v_ref_2070_);
lean_inc(v_currRecDepth_2069_);
lean_inc_ref(v_toCold_2068_);
v___x_2076_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2076_, 0, v_toCold_2068_);
lean_ctor_set(v___x_2076_, 1, v_currRecDepth_2069_);
lean_ctor_set(v___x_2076_, 2, v_ref_2075_);
lean_ctor_set_uint16(v___x_2076_, sizeof(void*)*3, v_optionFlags_2071_);
lean_ctor_set_uint8(v___x_2076_, sizeof(void*)*3 + 2, v_suppressElabErrors_2072_);
lean_ctor_set_uint8(v___x_2076_, sizeof(void*)*3 + 3, v_checkDeprecated_2073_);
lean_ctor_set_uint8(v___x_2076_, sizeof(void*)*3 + 4, v_isRecordingDeps_2074_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___redArg(v_msg_2061_, v___y_2063_, v___y_2064_, v___x_2076_, v___y_2066_);
v___y_2077_ = _res.v0;
v___y_2078_ = _res.v1;
}
lean_dec_ref_known(v___x_2076_, 3);
struct lean_results_1 _res = {v___y_2077_, v___y_2078_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18___redArg___boxed(lean_object* v_ref_2079_, lean_object* v_msg_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_){
_start:
{
lean_object* v_res_2087_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18___redArg(v_ref_2079_, v_msg_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_);
v_res_2087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2087_, 0, _res.v0);
}
lean_dec(v___y_2085_);
lean_dec_ref(v___y_2084_);
lean_dec(v___y_2083_);
lean_dec_ref(v___y_2082_);
lean_dec(v___y_2081_);
lean_dec(v_ref_2079_);
return v_res_2087_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__0(void){
_start:
{
lean_object* v___x_2088_; 
v___x_2088_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2088_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__1(void){
_start:
{
lean_object* v___x_2089_; lean_object* v___x_2090_; 
v___x_2089_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__0);
v___x_2090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2089_);
return v___x_2090_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__2(void){
_start:
{
lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; 
v___x_2091_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__1);
v___x_2092_ = lean_unsigned_to_nat(0u);
v___x_2093_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2093_, 0, v___x_2092_);
lean_ctor_set(v___x_2093_, 1, v___x_2092_);
lean_ctor_set(v___x_2093_, 2, v___x_2092_);
lean_ctor_set(v___x_2093_, 3, v___x_2092_);
lean_ctor_set(v___x_2093_, 4, v___x_2091_);
lean_ctor_set(v___x_2093_, 5, v___x_2091_);
lean_ctor_set(v___x_2093_, 6, v___x_2091_);
lean_ctor_set(v___x_2093_, 7, v___x_2091_);
lean_ctor_set(v___x_2093_, 8, v___x_2091_);
lean_ctor_set(v___x_2093_, 9, v___x_2091_);
lean_ctor_set(v___x_2093_, 10, v___x_2091_);
return v___x_2093_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__3(void){
_start:
{
lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
v___x_2094_ = lean_unsigned_to_nat(32u);
v___x_2095_ = lean_mk_empty_array_with_capacity(v___x_2094_);
v___x_2096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2096_, 0, v___x_2095_);
return v___x_2096_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__4(void){
_start:
{
size_t v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v___x_2097_ = ((size_t)5ULL);
v___x_2098_ = lean_unsigned_to_nat(0u);
v___x_2099_ = lean_unsigned_to_nat(32u);
v___x_2100_ = lean_mk_empty_array_with_capacity(v___x_2099_);
v___x_2101_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__3);
v___x_2102_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2102_, 0, v___x_2101_);
lean_ctor_set(v___x_2102_, 1, v___x_2100_);
lean_ctor_set(v___x_2102_, 2, v___x_2098_);
lean_ctor_set(v___x_2102_, 3, v___x_2098_);
lean_ctor_set_usize(v___x_2102_, 4, v___x_2097_);
return v___x_2102_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__5(void){
_start:
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
v___x_2103_ = lean_box(1);
v___x_2104_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__4);
v___x_2105_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__1);
v___x_2106_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2105_);
lean_ctor_set(v___x_2106_, 1, v___x_2104_);
lean_ctor_set(v___x_2106_, 2, v___x_2103_);
return v___x_2106_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__7(void){
_start:
{
lean_object* v___x_2108_; lean_object* v___x_2109_; 
v___x_2108_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__6));
v___x_2109_ = l_Lean_stringToMessageData(v___x_2108_);
return v___x_2109_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__9(void){
_start:
{
lean_object* v___x_2111_; lean_object* v___x_2112_; 
v___x_2111_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__8));
v___x_2112_ = l_Lean_stringToMessageData(v___x_2111_);
return v___x_2112_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__11(void){
_start:
{
lean_object* v___x_2114_; lean_object* v___x_2115_; 
v___x_2114_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__10));
v___x_2115_ = l_Lean_stringToMessageData(v___x_2114_);
return v___x_2115_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__13(void){
_start:
{
lean_object* v___x_2117_; lean_object* v___x_2118_; 
v___x_2117_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__12));
v___x_2118_ = l_Lean_stringToMessageData(v___x_2117_);
return v___x_2118_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__15(void){
_start:
{
lean_object* v___x_2120_; lean_object* v___x_2121_; 
v___x_2120_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__14));
v___x_2121_ = l_Lean_stringToMessageData(v___x_2120_);
return v___x_2121_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__17(void){
_start:
{
lean_object* v___x_2123_; lean_object* v___x_2124_; 
v___x_2123_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__16));
v___x_2124_ = l_Lean_stringToMessageData(v___x_2123_);
return v___x_2124_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__19(void){
_start:
{
lean_object* v___x_2126_; lean_object* v___x_2127_; 
v___x_2126_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__18));
v___x_2127_ = l_Lean_stringToMessageData(v___x_2126_);
return v___x_2127_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__21(void){
_start:
{
lean_object* v___x_2129_; lean_object* v___x_2130_; 
v___x_2129_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__20));
v___x_2130_ = l_Lean_stringToMessageData(v___x_2129_);
return v___x_2130_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__23(void){
_start:
{
lean_object* v___x_2132_; lean_object* v___x_2133_; 
v___x_2132_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__22));
v___x_2133_ = l_Lean_stringToMessageData(v___x_2132_);
return v___x_2133_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__25(void){
_start:
{
lean_object* v___x_2135_; lean_object* v___x_2136_; 
v___x_2135_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__24));
v___x_2136_ = l_Lean_stringToMessageData(v___x_2135_);
return v___x_2136_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__27(void){
_start:
{
lean_object* v___x_2138_; lean_object* v___x_2139_; 
v___x_2138_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__26));
v___x_2139_ = l_Lean_stringToMessageData(v___x_2138_);
return v___x_2139_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg(lean_object* v_msg_2140_, lean_object* v_declHint_2141_, lean_object* v___y_2142_){
_start:
{
lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v_env_2146_; uint8_t v___x_2147_; 
v___x_2144_ = lean_box(0);
v___x_2145_ = lean_st_ref_get(v___y_2142_);
v_env_2146_ = lean_ctor_get(v___x_2145_, 0);
lean_inc_ref(v_env_2146_);
lean_dec(v___x_2145_);
v___x_2147_ = l_Lean_Name_isAnonymous(v_declHint_2141_);
if (v___x_2147_ == 0)
{
uint8_t v_isExporting_2148_; 
v_isExporting_2148_ = lean_ctor_get_uint8(v_env_2146_, sizeof(void*)*13);
if (v_isExporting_2148_ == 0)
{
uint8_t v_tag_2149_; 
lean_dec_ref(v_env_2146_);
lean_dec(v_declHint_2141_);
v_tag_2149_ = 0;
struct lean_results_1 _res = {v_msg_2140_, v_tag_2149_};
return _res;
}
else
{
lean_object* v___x_2150_; uint8_t v___x_2151_; 
lean_inc_ref(v_env_2146_);
v___x_2150_ = l_Lean_Environment_setExporting(v_env_2146_, v___x_2147_);
v___x_2151_ = l_Lean_Environment_contains(v___x_2150_, v_declHint_2141_, v_isExporting_2148_);
if (v___x_2151_ == 0)
{
uint8_t v_tag_2152_; 
lean_dec_ref(v___x_2150_);
lean_dec_ref(v_env_2146_);
lean_dec(v_declHint_2141_);
v_tag_2152_ = 0;
struct lean_results_1 _res = {v_msg_2140_, v_tag_2152_};
return _res;
}
else
{
lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v_c_2158_; lean_object* v___x_2159_; 
v___x_2153_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__2);
v___x_2154_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__5);
v___x_2155_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2150_);
v___x_2156_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2150_);
lean_ctor_set(v___x_2156_, 1, v___x_2153_);
lean_ctor_set(v___x_2156_, 2, v___x_2154_);
lean_ctor_set(v___x_2156_, 3, v___x_2155_);
lean_inc(v_declHint_2141_);
v___x_2157_ = l_Lean_MessageData_ofConstName(v_declHint_2141_, v___x_2147_);
v_c_2158_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_2158_, 0, v___x_2156_);
lean_ctor_set(v_c_2158_, 1, v___x_2157_);
v___x_2159_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2150_, v_declHint_2141_);
lean_dec_ref(v___x_2150_);
if (!lean_is_scalar(v___x_2159_))
{
lean_object* v_val_2167_; lean_object* v___x_2168_; lean_object* v_modules_2169_; lean_object* v_moduleNames_2170_; lean_object* v_mod_2171_; uint8_t v___x_2184_; 
v_val_2167_ = lean_ctor_get(v___x_2159_, 0);
lean_inc(v_val_2167_);
lean_dec_ref_known(v___x_2159_, 1);
v___x_2168_ = l_Lean_Environment_header(v_env_2146_);
lean_dec_ref(v_env_2146_);
v_modules_2169_ = lean_ctor_get(v___x_2168_, 3);
lean_inc_ref(v_modules_2169_);
v_moduleNames_2170_ = lean_ctor_get(v___x_2168_, 4);
lean_inc_ref(v_moduleNames_2170_);
lean_dec_ref(v___x_2168_);
v_mod_2171_ = lean_array_get(v___x_2144_, v_moduleNames_2170_, v_val_2167_);
lean_dec_ref(v_moduleNames_2170_);
v___x_2184_ = l_Lean_isPrivateName(v_declHint_2141_);
lean_dec(v_declHint_2141_);
if (v___x_2184_ == 0)
{
lean_object* v___x_2185_; uint8_t v___x_2186_; 
v___x_2185_ = lean_array_get_size(v_modules_2169_);
v___x_2186_ = lean_nat_dec_lt(v_val_2167_, v___x_2185_);
if (v___x_2186_ == 0)
{
lean_dec_ref(v_modules_2169_);
lean_dec(v_val_2167_);
goto v___jp_2172_;
}
else
{
lean_object* v___x_2187_; lean_object* v_toImport_2188_; uint8_t v_isExported_2189_; 
v___x_2187_ = lean_array_fget(v_modules_2169_, v_val_2167_);
lean_dec(v_val_2167_);
lean_dec_ref(v_modules_2169_);
v_toImport_2188_ = lean_ctor_get(v___x_2187_, 0);
lean_inc_ref(v_toImport_2188_);
lean_dec(v___x_2187_);
v_isExported_2189_ = lean_ctor_get_uint8(v_toImport_2188_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2188_);
if (v_isExported_2189_ == 0)
{
goto v___jp_2172_;
}
else
{
lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; uint8_t v_tag_2203_; 
v___x_2190_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__17);
v___x_2191_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2191_, 0, v___x_2190_);
lean_ctor_set(v___x_2191_, 1, v_c_2158_);
v___x_2192_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__19);
v___x_2193_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2193_, 0, v___x_2191_);
lean_ctor_set(v___x_2193_, 1, v___x_2192_);
v___x_2194_ = l_Lean_MessageData_ofName(v_mod_2171_);
lean_inc_ref(v___x_2194_);
v___x_2195_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2195_, 0, v___x_2193_);
lean_ctor_set(v___x_2195_, 1, v___x_2194_);
v___x_2196_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__21);
v___x_2197_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2197_, 0, v___x_2195_);
lean_ctor_set(v___x_2197_, 1, v___x_2196_);
v___x_2198_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2197_);
lean_ctor_set(v___x_2198_, 1, v___x_2194_);
v___x_2199_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__23);
v___x_2200_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2200_, 0, v___x_2198_);
lean_ctor_set(v___x_2200_, 1, v___x_2199_);
v___x_2201_ = l_Lean_MessageData_note(v___x_2200_);
v___x_2202_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2202_, 0, v_msg_2140_);
lean_ctor_set(v___x_2202_, 1, v___x_2201_);
v_tag_2203_ = 0;
struct lean_results_1 _res = {v___x_2202_, v_tag_2203_};
return _res;
}
}
}
else
{
lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; uint8_t v_tag_2214_; 
lean_dec_ref(v_modules_2169_);
lean_dec(v_val_2167_);
v___x_2204_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__7);
v___x_2205_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2204_);
lean_ctor_set(v___x_2205_, 1, v_c_2158_);
v___x_2206_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__25);
v___x_2207_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2205_);
lean_ctor_set(v___x_2207_, 1, v___x_2206_);
v___x_2208_ = l_Lean_MessageData_ofName(v_mod_2171_);
v___x_2209_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2209_, 0, v___x_2207_);
lean_ctor_set(v___x_2209_, 1, v___x_2208_);
v___x_2210_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__27);
v___x_2211_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2209_);
lean_ctor_set(v___x_2211_, 1, v___x_2210_);
v___x_2212_ = l_Lean_MessageData_note(v___x_2211_);
v___x_2213_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2213_, 0, v_msg_2140_);
lean_ctor_set(v___x_2213_, 1, v___x_2212_);
v_tag_2214_ = 0;
struct lean_results_1 _res = {v___x_2213_, v_tag_2214_};
return _res;
}
v___jp_2172_:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; uint8_t v_tag_2183_; 
v___x_2173_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__11);
v___x_2174_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2174_, 0, v___x_2173_);
lean_ctor_set(v___x_2174_, 1, v_c_2158_);
v___x_2175_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__13);
v___x_2176_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2176_, 0, v___x_2174_);
lean_ctor_set(v___x_2176_, 1, v___x_2175_);
v___x_2177_ = l_Lean_MessageData_ofName(v_mod_2171_);
v___x_2178_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2178_, 0, v___x_2176_);
lean_ctor_set(v___x_2178_, 1, v___x_2177_);
v___x_2179_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__15);
v___x_2180_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2180_, 0, v___x_2178_);
lean_ctor_set(v___x_2180_, 1, v___x_2179_);
v___x_2181_ = l_Lean_MessageData_note(v___x_2180_);
v___x_2182_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2182_, 0, v_msg_2140_);
lean_ctor_set(v___x_2182_, 1, v___x_2181_);
v_tag_2183_ = 0;
struct lean_results_1 _res = {v___x_2182_, v_tag_2183_};
return _res;
}
}
else
{
lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; uint8_t v_tag_2166_; 
lean_dec_ref(v_env_2146_);
lean_dec(v_declHint_2141_);
v___x_2160_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__7);
v___x_2161_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2161_, 0, v___x_2160_);
lean_ctor_set(v___x_2161_, 1, v_c_2158_);
v___x_2162_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___closed__9);
v___x_2163_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2163_, 0, v___x_2161_);
lean_ctor_set(v___x_2163_, 1, v___x_2162_);
v___x_2164_ = l_Lean_MessageData_note(v___x_2163_);
v___x_2165_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2165_, 0, v_msg_2140_);
lean_ctor_set(v___x_2165_, 1, v___x_2164_);
v_tag_2166_ = 0;
struct lean_results_1 _res = {v___x_2165_, v_tag_2166_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2215_; 
lean_dec_ref(v_env_2146_);
lean_dec(v_declHint_2141_);
v_tag_2215_ = 0;
struct lean_results_1 _res = {v_msg_2140_, v_tag_2215_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg___boxed(lean_object* v_msg_2216_, lean_object* v_declHint_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_){
_start:
{
lean_object* v_res_2220_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg(v_msg_2216_, v_declHint_2217_, v___y_2218_);
v_res_2220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2220_, 0, _res.v0);
}
lean_dec(v___y_2218_);
return v_res_2220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17(lean_object* v_msg_2221_, lean_object* v_declHint_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_){
_start:
{
lean_object* v___y_2229_; uint8_t v___y_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; uint8_t v_tag_2233_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg(v_msg_2221_, v_declHint_2222_, v___y_2227_);
v___y_2229_ = _res.v0;
v___y_2230_ = _res.v1;
}
v___x_2231_ = l_Lean_unknownIdentifierMessageTag;
v___x_2232_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2232_, 0, v___x_2231_);
lean_ctor_set(v___x_2232_, 1, v___y_2229_);
v_tag_2233_ = 0;
struct lean_results_1 _res = {v___x_2232_, v_tag_2233_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17___boxed(lean_object* v_msg_2234_, lean_object* v_declHint_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
lean_object* v_res_2242_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17(v_msg_2234_, v_declHint_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_);
v_res_2242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2242_, 0, _res.v0);
}
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
lean_dec(v___y_2238_);
lean_dec_ref(v___y_2237_);
lean_dec(v___y_2236_);
return v_res_2242_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16___redArg(lean_object* v_ref_2243_, lean_object* v_msg_2244_, lean_object* v_declHint_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_){
_start:
{
lean_object* v___y_2252_; uint8_t v___y_2253_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17(v_msg_2244_, v_declHint_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_);
v___y_2252_ = _res.v0;
v___y_2253_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18___redArg(v_ref_2243_, v___y_2252_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16___redArg___boxed(lean_object* v_ref_2256_, lean_object* v_msg_2257_, lean_object* v_declHint_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_){
_start:
{
lean_object* v_res_2265_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16___redArg(v_ref_2256_, v_msg_2257_, v_declHint_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_);
v_res_2265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2265_, 0, _res.v0);
}
lean_dec(v___y_2263_);
lean_dec_ref(v___y_2262_);
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec(v___y_2259_);
lean_dec(v_ref_2256_);
return v_res_2265_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__1(void){
_start:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___x_2267_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__0));
v___x_2268_ = l_Lean_stringToMessageData(v___x_2267_);
return v___x_2268_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__3(void){
_start:
{
lean_object* v___x_2270_; lean_object* v___x_2271_; 
v___x_2270_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__2));
v___x_2271_ = l_Lean_stringToMessageData(v___x_2270_);
return v___x_2271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg(lean_object* v_ref_2272_, lean_object* v_constName_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_){
_start:
{
lean_object* v___x_2280_; uint8_t v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; 
v___x_2280_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__1);
v___x_2281_ = 0;
lean_inc(v_constName_2273_);
v___x_2282_ = l_Lean_MessageData_ofConstName(v_constName_2273_, v___x_2281_);
v___x_2283_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2283_, 0, v___x_2280_);
lean_ctor_set(v___x_2283_, 1, v___x_2282_);
v___x_2284_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___closed__3);
v___x_2285_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2285_, 0, v___x_2283_);
lean_ctor_set(v___x_2285_, 1, v___x_2284_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16___redArg(v_ref_2272_, v___x_2285_, v_constName_2273_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg___boxed(lean_object* v_ref_2288_, lean_object* v_constName_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_){
_start:
{
lean_object* v_res_2296_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg(v_ref_2288_, v_constName_2289_, v___y_2290_, v___y_2291_, v___y_2292_, v___y_2293_, v___y_2294_);
v_res_2296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2296_, 0, _res.v0);
}
lean_dec(v___y_2294_);
lean_dec_ref(v___y_2293_);
lean_dec(v___y_2292_);
lean_dec_ref(v___y_2291_);
lean_dec(v___y_2290_);
lean_dec(v_ref_2288_);
return v_res_2296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7___redArg(lean_object* v_constName_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_){
_start:
{
lean_object* v_ref_2304_; 
v_ref_2304_ = lean_ctor_get(v___y_2301_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg(v_ref_2304_, v_constName_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7___redArg___boxed(lean_object* v_constName_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_){
_start:
{
lean_object* v_res_2314_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7___redArg(v_constName_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_);
v_res_2314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2314_, 0, _res.v0);
}
lean_dec(v___y_2312_);
lean_dec_ref(v___y_2311_);
lean_dec(v___y_2310_);
lean_dec_ref(v___y_2309_);
lean_dec(v___y_2308_);
return v_res_2314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5(lean_object* v_constName_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_){
_start:
{
lean_object* v___x_2322_; lean_object* v_env_2323_; uint8_t v___x_2324_; lean_object* v___x_2325_; 
v___x_2322_ = lean_st_ref_get(v___y_2320_);
v_env_2323_ = lean_ctor_get(v___x_2322_, 0);
lean_inc_ref(v_env_2323_);
lean_dec(v___x_2322_);
v___x_2324_ = 0;
v___x_2325_ = l_Lean_Environment_find_x3f(v_env_2323_, v_constName_2315_, v___x_2324_);
lean_dec_ref(v_env_2323_);
if (!lean_is_scalar(v___x_2325_))
{
lean_object* v_val_2328_; uint8_t v_tag_2329_; 
lean_dec(v_constName_2315_);
v_val_2328_ = lean_ctor_get(v___x_2325_, 0);
lean_inc(v_val_2328_);
lean_dec_ref_known(v___x_2325_, 1);
v_tag_2329_ = 0;
struct lean_results_1 _res = {v_val_2328_, v_tag_2329_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7___redArg(v_constName_2315_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_, v___y_2320_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5___boxed(lean_object* v_constName_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_){
_start:
{
lean_object* v_res_2337_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5(v_constName_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_);
v_res_2337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2337_, 0, _res.v0);
}
lean_dec(v___y_2335_);
lean_dec_ref(v___y_2334_);
lean_dec(v___y_2333_);
lean_dec_ref(v___y_2332_);
lean_dec(v___y_2331_);
return v_res_2337_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__3(void){
_start:
{
lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; 
v___x_2341_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__2));
v___x_2342_ = lean_unsigned_to_nat(53u);
v___x_2343_ = lean_unsigned_to_nat(62u);
v___x_2344_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__1));
v___x_2345_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__0));
v___x_2346_ = l_mkPanicMessageWithDecl(v___x_2345_, v___x_2344_, v___x_2343_, v___x_2342_, v___x_2341_);
return v___x_2346_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8(size_t v_sz_2347_, size_t v_i_2348_, lean_object* v_bs_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_){
_start:
{
uint8_t v___x_2356_; 
v___x_2356_ = lean_usize_dec_lt(v_i_2348_, v_sz_2347_);
if (v___x_2356_ == 0)
{
uint8_t v_tag_2357_; 
v_tag_2357_ = 0;
struct lean_results_1 _res = {v_bs_2349_, v_tag_2357_};
return _res;
}
else
{
lean_object* v_v_2358_; lean_object* v___x_2359_; lean_object* v_bs_x27_2360_; lean_object* v_a_2362_; lean_object* v___y_2368_; uint8_t v___y_2369_; 
v_v_2358_ = lean_array_uget(v_bs_2349_, v_i_2348_);
v___x_2359_ = lean_unsigned_to_nat(0u);
v_bs_x27_2360_ = lean_array_uset(v_bs_2349_, v_i_2348_, v___x_2359_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5(v_v_2358_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___y_2368_ = _res.v0;
v___y_2369_ = _res.v1;
}
if (v___y_2369_ == 0)
{
if (lean_obj_tag(v___y_2368_) == 6)
{
lean_object* v_val_2370_; lean_object* v_numFields_2371_; uint8_t v___x_2372_; lean_object* v___x_2373_; 
v_val_2370_ = lean_ctor_get(v___y_2368_, 0);
lean_inc_ref(v_val_2370_);
lean_dec_ref_known(v___y_2368_, 1);
v_numFields_2371_ = lean_ctor_get(v_val_2370_, 4);
lean_inc(v_numFields_2371_);
lean_dec_ref(v_val_2370_);
v___x_2372_ = 0;
v___x_2373_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2373_, 0, v_numFields_2371_);
lean_ctor_set(v___x_2373_, 1, v___x_2359_);
lean_ctor_set_uint8(v___x_2373_, sizeof(void*)*2, v___x_2372_);
v_a_2362_ = v___x_2373_;
goto v___jp_2361_;
}
else
{
lean_object* v___x_2374_; lean_object* v___y_2375_; uint8_t v___y_2376_; 
lean_dec(v___y_2368_);
v___x_2374_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__6(v___x_2374_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v___y_2375_ = _res.v0;
v___y_2376_ = _res.v1;
}
if (v___y_2376_ == 0)
{
v_a_2362_ = v___y_2375_;
goto v___jp_2361_;
}
else
{
uint8_t v_tag_2377_; 
lean_dec_ref(v_bs_x27_2360_);
v_tag_2377_ = 1;
struct lean_results_1 _res = {v___y_2375_, v_tag_2377_};
return _res;
}
}
}
else
{
uint8_t v_tag_2378_; 
lean_dec_ref(v_bs_x27_2360_);
v_tag_2378_ = 1;
struct lean_results_1 _res = {v___y_2368_, v_tag_2378_};
return _res;
}
v___jp_2361_:
{
size_t v___x_2363_; size_t v___x_2364_; lean_object* v___x_2365_; 
v___x_2363_ = ((size_t)1ULL);
v___x_2364_ = lean_usize_add(v_i_2348_, v___x_2363_);
v___x_2365_ = lean_array_uset(v_bs_x27_2360_, v_i_2348_, v_a_2362_);
v_i_2348_ = v___x_2364_;
v_bs_2349_ = v___x_2365_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8___boxed(lean_object* v_sz_2379_, lean_object* v_i_2380_, lean_object* v_bs_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_){
_start:
{
size_t v_sz_boxed_2388_; size_t v_i_boxed_2389_; lean_object* v_res_2390_; 
v_sz_boxed_2388_ = lean_unbox_usize(v_sz_2379_);
lean_dec(v_sz_2379_);
v_i_boxed_2389_ = lean_unbox_usize(v_i_2380_);
lean_dec(v_i_2380_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8(v_sz_boxed_2388_, v_i_boxed_2389_, v_bs_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_);
v_res_2390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2390_, 0, _res.v0);
}
lean_dec(v___y_2386_);
lean_dec_ref(v___y_2385_);
lean_dec(v___y_2384_);
lean_dec_ref(v___y_2383_);
lean_dec(v___y_2382_);
return v_res_2390_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7___redArg(lean_object* v_declName_2391_, lean_object* v___y_2392_){
_start:
{
lean_object* v___x_2394_; lean_object* v_env_2395_; lean_object* v___x_2396_; uint8_t v_tag_2397_; 
v___x_2394_ = lean_st_ref_get(v___y_2392_);
v_env_2395_ = lean_ctor_get(v___x_2394_, 0);
lean_inc_ref(v_env_2395_);
lean_dec(v___x_2394_);
v___x_2396_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_2395_, v_declName_2391_);
lean_dec_ref(v_env_2395_);
v_tag_2397_ = 0;
struct lean_results_1 _res = {v___x_2396_, v_tag_2397_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7___redArg___boxed(lean_object* v_declName_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_){
_start:
{
lean_object* v_res_2401_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7___redArg(v_declName_2398_, v___y_2399_);
v_res_2401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2401_, 0, _res.v0);
}
lean_dec(v___y_2399_);
return v_res_2401_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__0(void){
_start:
{
lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
v___x_2402_ = lean_box(0);
v___x_2403_ = lean_unsigned_to_nat(16u);
v___x_2404_ = lean_mk_array(v___x_2403_, v___x_2402_);
return v___x_2404_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__1(void){
_start:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; 
v___x_2405_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__0, &l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__0_once, _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__0);
v___x_2406_ = lean_unsigned_to_nat(0u);
v___x_2407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2407_, 0, v___x_2406_);
lean_ctor_set(v___x_2407_, 1, v___x_2405_);
return v___x_2407_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4(lean_object* v_e_2410_, uint8_t v_alsoCasesOn_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_){
_start:
{
uint8_t v___x_2421_; 
v___x_2421_ = l_Lean_Expr_isApp(v_e_2410_);
if (v___x_2421_ == 0)
{
lean_object* v___x_2422_; uint8_t v_tag_2423_; 
v___x_2422_ = lean_box(0);
v_tag_2423_ = 0;
struct lean_results_1 _res = {v___x_2422_, v_tag_2423_};
return _res;
}
else
{
lean_object* v___x_2424_; 
v___x_2424_ = l_Lean_Expr_getAppFn(v_e_2410_);
if (lean_ptr_tag(v___x_2424_) == 4)
{
lean_object* v_declName_2425_; lean_object* v_us_2426_; lean_object* v___x_2427_; lean_object* v___y_2428_; uint8_t v___y_2429_; 
v_declName_2425_ = lean_ctor_get(v___x_2424_, 0);
lean_inc_n(v_declName_2425_, 2);
v_us_2426_ = lean_ctor_get(v___x_2424_, 1);
lean_inc(v_us_2426_);
lean_dec_ref_known(v___x_2424_, 2);
v___x_2427_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7___redArg(v_declName_2425_, v___y_2416_);
v___y_2428_ = _res.v0;
v___y_2429_ = _res.v1;
}
if (lean_obj_tag(v___y_2428_) == 1)
{
lean_object* v_val_2430_; lean_object* v___x_2432_; uint8_t v_isShared_2433_; uint8_t v_isSharedCheck_2464_; 
v_val_2430_ = lean_ctor_get(v___y_2428_, 0);
v_isSharedCheck_2464_ = !lean_is_exclusive(v___y_2428_);
if (v_isSharedCheck_2464_ == 0)
{
v___x_2432_ = v___y_2428_;
v_isShared_2433_ = v_isSharedCheck_2464_;
goto v_resetjp_2431_;
}
else
{
lean_inc(v_val_2430_);
lean_dec(v___y_2428_);
v___x_2432_ = lean_box(0);
v_isShared_2433_ = v_isSharedCheck_2464_;
goto v_resetjp_2431_;
}
v_resetjp_2431_:
{
lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; uint8_t v___x_2438_; 
v___x_2434_ = l_Lean_Expr_getAppNumArgs(v_e_2410_);
v___x_2435_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2434_, v_e_2410_);
lean_dec(v___x_2434_);
v___x_2436_ = lean_array_get_size(v___x_2435_);
v___x_2437_ = l_Lean_Meta_Match_MatcherInfo_arity(v_val_2430_);
v___x_2438_ = lean_nat_dec_lt(v___x_2436_, v___x_2437_);
lean_dec(v___x_2437_);
if (v___x_2438_ == 0)
{
lean_object* v_numParams_2439_; lean_object* v_numDiscrs_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2459_; 
v_numParams_2439_ = lean_ctor_get(v_val_2430_, 0);
v_numDiscrs_2440_ = lean_ctor_get(v_val_2430_, 1);
v___x_2441_ = lean_array_mk(v_us_2426_);
v___x_2442_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_2439_);
v___x_2443_ = l_Array_extract___redArg(v___x_2435_, v___x_2442_, v_numParams_2439_);
v___x_2444_ = l_Lean_Meta_Match_MatcherInfo_getMotivePos(v_val_2430_);
v___x_2445_ = lean_array_get(v___x_2427_, v___x_2435_, v___x_2444_);
lean_dec(v___x_2444_);
v___x_2446_ = lean_unsigned_to_nat(1u);
v___x_2447_ = lean_nat_add(v_numParams_2439_, v___x_2446_);
v___x_2448_ = lean_nat_add(v___x_2447_, v_numDiscrs_2440_);
lean_inc(v___x_2448_);
lean_inc_ref_n(v___x_2435_, 2);
v___x_2449_ = l_Array_toSubarray___redArg(v___x_2435_, v___x_2447_, v___x_2448_);
v___x_2450_ = l_Subarray_copy___redArg(v___x_2449_);
v___x_2451_ = l_Lean_Meta_Match_MatcherInfo_numAlts(v_val_2430_);
v___x_2452_ = lean_nat_add(v___x_2448_, v___x_2451_);
lean_dec(v___x_2451_);
lean_inc(v___x_2452_);
v___x_2453_ = l_Array_toSubarray___redArg(v___x_2435_, v___x_2448_, v___x_2452_);
v___x_2454_ = l_Subarray_copy___redArg(v___x_2453_);
v___x_2455_ = l_Array_toSubarray___redArg(v___x_2435_, v___x_2452_, v___x_2436_);
v___x_2456_ = l_Subarray_copy___redArg(v___x_2455_);
v___x_2457_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2457_, 0, v_val_2430_);
lean_ctor_set(v___x_2457_, 1, v_declName_2425_);
lean_ctor_set(v___x_2457_, 2, v___x_2441_);
lean_ctor_set(v___x_2457_, 3, v___x_2443_);
lean_ctor_set(v___x_2457_, 4, v___x_2445_);
lean_ctor_set(v___x_2457_, 5, v___x_2450_);
lean_ctor_set(v___x_2457_, 6, v___x_2454_);
lean_ctor_set(v___x_2457_, 7, v___x_2456_);
if (v_isShared_2433_ == 0)
{
lean_ctor_set(v___x_2432_, 0, v___x_2457_);
v___x_2459_ = v___x_2432_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2461_; 
v_reuseFailAlloc_2461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2461_, 0, v___x_2457_);
v___x_2459_ = v_reuseFailAlloc_2461_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
uint8_t v_tag_2460_; 
v_tag_2460_ = 0;
struct lean_results_1 _res = {v___x_2459_, v_tag_2460_};
return _res;
}
}
else
{
lean_object* v___x_2462_; uint8_t v_tag_2463_; 
lean_dec_ref(v___x_2435_);
lean_del_object(v___x_2432_);
lean_dec(v_val_2430_);
lean_dec(v_us_2426_);
lean_dec(v_declName_2425_);
v___x_2462_ = lean_box(0);
v_tag_2463_ = 0;
struct lean_results_1 _res = {v___x_2462_, v_tag_2463_};
return _res;
}
}
}
else
{
lean_object* v___x_2465_; 
lean_dec(v___y_2428_);
v___x_2465_ = lean_st_ref_get(v___y_2416_);
if (v_alsoCasesOn_2411_ == 0)
{
lean_dec(v___x_2465_);
lean_dec(v_us_2426_);
lean_dec(v_declName_2425_);
goto v___jp_2418_;
}
else
{
lean_object* v_env_2466_; uint8_t v___x_2467_; 
v_env_2466_ = lean_ctor_get(v___x_2465_, 0);
lean_inc_ref(v_env_2466_);
lean_dec(v___x_2465_);
lean_inc(v_declName_2425_);
v___x_2467_ = l_Lean_isCasesOnRecursor(v_env_2466_, v_declName_2425_);
lean_dec_ref(v_env_2466_);
if (v___x_2467_ == 0)
{
lean_dec(v_us_2426_);
lean_dec(v_declName_2425_);
goto v___jp_2418_;
}
else
{
lean_object* v_indName_2468_; lean_object* v___y_2469_; uint8_t v___y_2470_; 
v_indName_2468_ = l_Lean_Name_getPrefix(v_declName_2425_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5(v_indName_2468_, v___y_2412_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_);
v___y_2469_ = _res.v0;
v___y_2470_ = _res.v1;
}
if (v___y_2470_ == 0)
{
if (lean_obj_tag(v___y_2469_) == 5)
{
lean_object* v_val_2471_; lean_object* v___x_2473_; uint8_t v_isShared_2474_; uint8_t v_isSharedCheck_2536_; 
v_val_2471_ = lean_ctor_get(v___y_2469_, 0);
v_isSharedCheck_2536_ = !lean_is_exclusive(v___y_2469_);
if (v_isSharedCheck_2536_ == 0)
{
v___x_2473_ = v___y_2469_;
v_isShared_2474_ = v_isSharedCheck_2536_;
goto v_resetjp_2472_;
}
else
{
lean_inc(v_val_2471_);
lean_dec(v___y_2469_);
v___x_2473_ = lean_box(0);
v_isShared_2474_ = v_isSharedCheck_2536_;
goto v_resetjp_2472_;
}
v_resetjp_2472_:
{
lean_object* v_toConstantVal_2475_; lean_object* v_numParams_2476_; lean_object* v_numIndices_2477_; lean_object* v_ctors_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; uint8_t v___x_2488_; 
v_toConstantVal_2475_ = lean_ctor_get(v_val_2471_, 0);
lean_inc_ref(v_toConstantVal_2475_);
v_numParams_2476_ = lean_ctor_get(v_val_2471_, 1);
lean_inc(v_numParams_2476_);
v_numIndices_2477_ = lean_ctor_get(v_val_2471_, 2);
lean_inc(v_numIndices_2477_);
v_ctors_2478_ = lean_ctor_get(v_val_2471_, 4);
lean_inc(v_ctors_2478_);
v___x_2479_ = l_Lean_Expr_getAppNumArgs(v_e_2410_);
v___x_2480_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2479_, v_e_2410_);
lean_dec(v___x_2479_);
v___x_2481_ = lean_unsigned_to_nat(1u);
v___x_2482_ = lean_nat_add(v_numParams_2476_, v___x_2481_);
v___x_2483_ = lean_nat_add(v___x_2482_, v_numIndices_2477_);
v___x_2484_ = lean_nat_add(v___x_2483_, v___x_2481_);
lean_dec(v___x_2483_);
v___x_2485_ = l_Lean_InductiveVal_numCtors(v_val_2471_);
lean_dec_ref(v_val_2471_);
v___x_2486_ = lean_nat_add(v___x_2484_, v___x_2485_);
lean_dec(v___x_2485_);
v___x_2487_ = lean_array_get_size(v___x_2480_);
v___x_2488_ = lean_nat_dec_le(v___x_2486_, v___x_2487_);
if (v___x_2488_ == 0)
{
lean_object* v___x_2489_; uint8_t v_tag_2490_; 
lean_dec(v___x_2486_);
lean_dec(v___x_2484_);
lean_dec(v___x_2482_);
lean_dec_ref(v___x_2480_);
lean_dec(v_ctors_2478_);
lean_dec(v_numIndices_2477_);
lean_dec(v_numParams_2476_);
lean_dec_ref(v_toConstantVal_2475_);
lean_del_object(v___x_2473_);
lean_dec(v_us_2426_);
lean_dec(v_declName_2425_);
v___x_2489_ = lean_box(0);
v_tag_2490_ = 0;
struct lean_results_1 _res = {v___x_2489_, v_tag_2490_};
return _res;
}
else
{
lean_object* v___x_2491_; lean_object* v_params_2492_; lean_object* v_motive_2493_; lean_object* v_discrs_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v_discrInfos_2497_; lean_object* v_alts_2498_; lean_object* v___y_2500_; lean_object* v___y_2501_; lean_object* v_lower_2527_; lean_object* v_upper_2528_; uint8_t v___x_2535_; 
v___x_2491_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_2476_);
lean_inc_ref_n(v___x_2480_, 3);
v_params_2492_ = l_Array_toSubarray___redArg(v___x_2480_, v___x_2491_, v_numParams_2476_);
v_motive_2493_ = lean_array_get(v___x_2427_, v___x_2480_, v_numParams_2476_);
lean_dec(v_numParams_2476_);
lean_inc(v___x_2484_);
v_discrs_2494_ = l_Array_toSubarray___redArg(v___x_2480_, v___x_2482_, v___x_2484_);
v___x_2495_ = lean_nat_add(v_numIndices_2477_, v___x_2481_);
lean_dec(v_numIndices_2477_);
v___x_2496_ = lean_box(0);
v_discrInfos_2497_ = lean_mk_array(v___x_2495_, v___x_2496_);
lean_inc(v___x_2486_);
v_alts_2498_ = l_Array_toSubarray___redArg(v___x_2480_, v___x_2484_, v___x_2486_);
v___x_2535_ = lean_nat_dec_le(v___x_2486_, v___x_2491_);
if (v___x_2535_ == 0)
{
v_lower_2527_ = v___x_2486_;
v_upper_2528_ = v___x_2487_;
goto v___jp_2526_;
}
else
{
lean_dec(v___x_2486_);
v_lower_2527_ = v___x_2491_;
v_upper_2528_ = v___x_2487_;
goto v___jp_2526_;
}
v___jp_2499_:
{
lean_object* v___x_2502_; size_t v_sz_2503_; size_t v___x_2504_; lean_object* v___y_2505_; uint8_t v___y_2506_; 
v___x_2502_ = lean_array_mk(v_ctors_2478_);
v_sz_2503_ = lean_array_size(v___x_2502_);
v___x_2504_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__8(v_sz_2503_, v___x_2504_, v___x_2502_, v___y_2412_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_);
v___y_2505_ = _res.v0;
v___y_2506_ = _res.v1;
}
if (v___y_2506_ == 0)
{
lean_object* v_start_2507_; lean_object* v_stop_2508_; lean_object* v_start_2509_; lean_object* v_stop_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2522_; 
v_start_2507_ = lean_ctor_get(v_params_2492_, 1);
v_stop_2508_ = lean_ctor_get(v_params_2492_, 2);
v_start_2509_ = lean_ctor_get(v_discrs_2494_, 1);
v_stop_2510_ = lean_ctor_get(v_discrs_2494_, 2);
v___x_2511_ = lean_nat_sub(v_stop_2508_, v_start_2507_);
v___x_2512_ = lean_nat_sub(v_stop_2510_, v_start_2509_);
v___x_2513_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__1, &l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__1_once, _init_l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__1);
v___x_2514_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2514_, 0, v___x_2511_);
lean_ctor_set(v___x_2514_, 1, v___x_2512_);
lean_ctor_set(v___x_2514_, 2, v___y_2505_);
lean_ctor_set(v___x_2514_, 3, v___y_2501_);
lean_ctor_set(v___x_2514_, 4, v_discrInfos_2497_);
lean_ctor_set(v___x_2514_, 5, v___x_2513_);
v___x_2515_ = lean_array_mk(v_us_2426_);
v___x_2516_ = l_Subarray_copy___redArg(v_params_2492_);
v___x_2517_ = l_Subarray_copy___redArg(v_discrs_2494_);
v___x_2518_ = l_Subarray_copy___redArg(v_alts_2498_);
v___x_2519_ = l_Subarray_copy___redArg(v___y_2500_);
v___x_2520_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2520_, 0, v___x_2514_);
lean_ctor_set(v___x_2520_, 1, v_declName_2425_);
lean_ctor_set(v___x_2520_, 2, v___x_2515_);
lean_ctor_set(v___x_2520_, 3, v___x_2516_);
lean_ctor_set(v___x_2520_, 4, v_motive_2493_);
lean_ctor_set(v___x_2520_, 5, v___x_2517_);
lean_ctor_set(v___x_2520_, 6, v___x_2518_);
lean_ctor_set(v___x_2520_, 7, v___x_2519_);
if (v_isShared_2474_ == 0)
{
lean_ctor_set_tag(v___x_2473_, 1);
lean_ctor_set(v___x_2473_, 0, v___x_2520_);
v___x_2522_ = v___x_2473_;
goto v_reusejp_2521_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v___x_2520_);
v___x_2522_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2521_;
}
v_reusejp_2521_:
{
uint8_t v_tag_2523_; 
v_tag_2523_ = 0;
struct lean_results_1 _res = {v___x_2522_, v_tag_2523_};
return _res;
}
}
else
{
uint8_t v_tag_2525_; 
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
lean_dec_ref(v_alts_2498_);
lean_dec_ref(v_discrInfos_2497_);
lean_dec_ref(v_discrs_2494_);
lean_dec(v_motive_2493_);
lean_dec_ref(v_params_2492_);
lean_del_object(v___x_2473_);
lean_dec(v_us_2426_);
lean_dec(v_declName_2425_);
v_tag_2525_ = 1;
struct lean_results_1 _res = {v___y_2505_, v_tag_2525_};
return _res;
}
}
v___jp_2526_:
{
lean_object* v_levelParams_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; uint8_t v___x_2533_; 
v_levelParams_2529_ = lean_ctor_get(v_toConstantVal_2475_, 1);
lean_inc(v_levelParams_2529_);
lean_dec_ref(v_toConstantVal_2475_);
v___x_2530_ = l_Array_toSubarray___redArg(v___x_2480_, v_lower_2527_, v_upper_2528_);
v___x_2531_ = l_List_lengthTR___redArg(v_levelParams_2529_);
lean_dec(v_levelParams_2529_);
v___x_2532_ = l_List_lengthTR___redArg(v_us_2426_);
v___x_2533_ = lean_nat_dec_eq(v___x_2531_, v___x_2532_);
lean_dec(v___x_2532_);
lean_dec(v___x_2531_);
if (v___x_2533_ == 0)
{
lean_object* v___x_2534_; 
v___x_2534_ = ((lean_object*)(l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___closed__2));
v___y_2500_ = v___x_2530_;
v___y_2501_ = v___x_2534_;
goto v___jp_2499_;
}
else
{
v___y_2500_ = v___x_2530_;
v___y_2501_ = v___x_2496_;
goto v___jp_2499_;
}
}
}
}
}
else
{
lean_object* v___x_2537_; uint8_t v_tag_2538_; 
lean_dec(v___y_2469_);
lean_dec(v_us_2426_);
lean_dec(v_declName_2425_);
v___x_2537_ = lean_box(0);
v_tag_2538_ = 0;
struct lean_results_1 _res = {v___x_2537_, v_tag_2538_};
return _res;
}
}
else
{
uint8_t v_tag_2539_; 
lean_dec(v_us_2426_);
lean_dec(v_declName_2425_);
v_tag_2539_ = 1;
struct lean_results_1 _res = {v___y_2469_, v_tag_2539_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_2424_);
goto v___jp_2418_;
}
}
v___jp_2418_:
{
lean_object* v___x_2419_; uint8_t v_tag_2420_; 
v___x_2419_ = lean_box(0);
v_tag_2420_ = 0;
struct lean_results_1 _res = {v___x_2419_, v_tag_2420_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4___boxed(lean_object* v_e_2540_, lean_object* v_alsoCasesOn_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_){
_start:
{
uint8_t v_alsoCasesOn_boxed_2548_; lean_object* v_res_2549_; 
v_alsoCasesOn_boxed_2548_ = lean_unbox(v_alsoCasesOn_2541_);
{
struct lean_results_1 _res = l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4(v_e_2540_, v_alsoCasesOn_boxed_2548_, v___y_2542_, v___y_2543_, v___y_2544_, v___y_2545_, v___y_2546_);
v_res_2549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2549_, 0, _res.v0);
}
lean_dec(v___y_2546_);
lean_dec_ref(v___y_2545_);
lean_dec(v___y_2544_);
lean_dec_ref(v___y_2543_);
lean_dec(v___y_2542_);
lean_dec_ref(v_e_2540_);
return v_res_2549_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__4(lean_object* v___x_2550_, lean_object* v_____do__lift_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_){
_start:
{
lean_object* v_toCold_2558_; lean_object* v_options_2559_; uint8_t v_hasTrace_2560_; 
v_toCold_2558_ = lean_ctor_get(v___y_2555_, 0);
v_options_2559_ = lean_ctor_get(v_toCold_2558_, 2);
v_hasTrace_2560_ = lean_ctor_get_uint8(v_options_2559_, sizeof(void*)*1);
if (v_hasTrace_2560_ == 0)
{
uint8_t v_tag_2561_; lean_object* v___x_2562_; 
lean_dec(v___x_2550_);
v_tag_2561_ = 0;
v___x_2562_ = lean_box(v_hasTrace_2560_);
struct lean_results_1 _res = {v___x_2562_, v_tag_2561_};
return _res;
}
else
{
lean_object* v___x_2563_; lean_object* v___x_2564_; uint8_t v___x_2565_; uint8_t v_tag_2566_; lean_object* v___x_2567_; 
v___x_2563_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__1));
v___x_2564_ = l_Lean_Name_append(v___x_2563_, v___x_2550_);
v___x_2565_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_2551_, v_options_2559_, v___x_2564_);
lean_dec(v___x_2564_);
v_tag_2566_ = 0;
v___x_2567_ = lean_box(v___x_2565_);
struct lean_results_1 _res = {v___x_2567_, v_tag_2566_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__4___boxed(lean_object* v___x_2568_, lean_object* v_____do__lift_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_){
_start:
{
lean_object* v_res_2576_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__4(v___x_2568_, v_____do__lift_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_);
v_res_2576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2576_, 0, _res.v0);
}
lean_dec(v___y_2574_);
lean_dec_ref(v___y_2573_);
lean_dec(v___y_2572_);
lean_dec_ref(v___y_2571_);
lean_dec(v___y_2570_);
lean_dec_ref(v_____do__lift_2569_);
return v_res_2576_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__0(lean_object* v_recArgInfos_2577_, lean_object* v_positions_2578_, lean_object* v_recFnNames_2579_, lean_object* v_containsRecFn_2580_, lean_object* v_below_2581_, size_t v_sz_2582_, size_t v_i_2583_, lean_object* v_bs_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_){
_start:
{
uint8_t v___x_2591_; 
v___x_2591_ = lean_usize_dec_lt(v_i_2583_, v_sz_2582_);
if (v___x_2591_ == 0)
{
uint8_t v_tag_2592_; 
lean_dec_ref(v_below_2581_);
lean_dec_ref(v_containsRecFn_2580_);
lean_dec_ref(v_recFnNames_2579_);
lean_dec_ref(v_positions_2578_);
lean_dec_ref(v_recArgInfos_2577_);
v_tag_2592_ = 0;
struct lean_results_1 _res = {v_bs_2584_, v_tag_2592_};
return _res;
}
else
{
lean_object* v_v_2593_; lean_object* v___x_2594_; lean_object* v_bs_x27_2595_; lean_object* v___y_2596_; uint8_t v___y_2597_; 
v_v_2593_ = lean_array_uget(v_bs_2584_, v_i_2583_);
v___x_2594_ = lean_unsigned_to_nat(0u);
v_bs_x27_2595_ = lean_array_uset(v_bs_2584_, v_i_2583_, v___x_2594_);
lean_inc_ref(v___y_2588_);
lean_inc_ref(v_below_2581_);
lean_inc_ref(v_containsRecFn_2580_);
lean_inc_ref(v_recFnNames_2579_);
lean_inc_ref(v_positions_2578_);
lean_inc_ref(v_recArgInfos_2577_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2577_, v_positions_2578_, v_recFnNames_2579_, v_containsRecFn_2580_, v_below_2581_, v_v_2593_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_);
v___y_2596_ = _res.v0;
v___y_2597_ = _res.v1;
}
if (v___y_2597_ == 0)
{
size_t v___x_2598_; size_t v___x_2599_; lean_object* v___x_2600_; 
v___x_2598_ = ((size_t)1ULL);
v___x_2599_ = lean_usize_add(v_i_2583_, v___x_2598_);
v___x_2600_ = lean_array_uset(v_bs_x27_2595_, v_i_2583_, v___y_2596_);
v_i_2583_ = v___x_2599_;
v_bs_2584_ = v___x_2600_;
goto _start;
}
else
{
uint8_t v_tag_2603_; 
lean_dec_ref(v_bs_x27_2595_);
lean_dec_ref(v_below_2581_);
lean_dec_ref(v_containsRecFn_2580_);
lean_dec_ref(v_recFnNames_2579_);
lean_dec_ref(v_positions_2578_);
lean_dec_ref(v_recArgInfos_2577_);
v_tag_2603_ = 1;
struct lean_results_1 _res = {v___y_2596_, v_tag_2603_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__1(void){
_start:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; 
v___x_2605_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__0));
v___x_2606_ = l_Lean_stringToMessageData(v___x_2605_);
return v___x_2606_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__3(void){
_start:
{
lean_object* v___x_2608_; lean_object* v___x_2609_; 
v___x_2608_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__2));
v___x_2609_ = l_Lean_stringToMessageData(v___x_2608_);
return v___x_2609_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__1(lean_object* v_body_2610_, lean_object* v_recArgInfos_2611_, lean_object* v_positions_2612_, lean_object* v_recFnNames_2613_, lean_object* v_containsRecFn_2614_, lean_object* v_below_2615_, uint8_t v___x_2616_, uint8_t v_a_2617_, lean_object* v_x_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_){
_start:
{
lean_object* v___x_2625_; lean_object* v___y_2626_; uint8_t v___y_2627_; 
v___x_2625_ = lean_expr_instantiate1(v_body_2610_, v_x_2618_);
lean_inc_ref(v___y_2622_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2611_, v_positions_2612_, v_recFnNames_2613_, v_containsRecFn_2614_, v_below_2615_, v___x_2625_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_);
v___y_2626_ = _res.v0;
v___y_2627_ = _res.v1;
}
if (v___y_2627_ == 0)
{
lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; uint8_t v___x_2631_; lean_object* v___y_2632_; uint8_t v___y_2633_; 
v___x_2628_ = lean_unsigned_to_nat(1u);
v___x_2629_ = lean_mk_empty_array_with_capacity(v___x_2628_);
v___x_2630_ = lean_array_push(v___x_2629_, v_x_2618_);
v___x_2631_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2630_, v___y_2626_, v___x_2616_, v_a_2617_, v___x_2616_, v_a_2617_, v___x_2631_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_);
v___y_2632_ = _res.v0;
v___y_2633_ = _res.v1;
}
lean_dec_ref(v___x_2630_);
struct lean_results_1 _res = {v___y_2632_, v___y_2633_};
return _res;
}
else
{
lean_dec_ref(v_x_2618_);
struct lean_results_1 _res = {v___y_2626_, v___y_2627_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__1___boxed(lean_object* v_body_2634_, lean_object* v_recArgInfos_2635_, lean_object* v_positions_2636_, lean_object* v_recFnNames_2637_, lean_object* v_containsRecFn_2638_, lean_object* v_below_2639_, lean_object* v___x_2640_, lean_object* v_a_2641_, lean_object* v_x_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_){
_start:
{
uint8_t v___x_25397__boxed_2649_; uint8_t v_a_25398__boxed_2650_; lean_object* v_res_2651_; 
v___x_25397__boxed_2649_ = lean_unbox(v___x_2640_);
v_a_25398__boxed_2650_ = lean_unbox(v_a_2641_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__1(v_body_2634_, v_recArgInfos_2635_, v_positions_2636_, v_recFnNames_2637_, v_containsRecFn_2638_, v_below_2639_, v___x_25397__boxed_2649_, v_a_25398__boxed_2650_, v_x_2642_, v___y_2643_, v___y_2644_, v___y_2645_, v___y_2646_, v___y_2647_);
v_res_2651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2651_, 0, _res.v0);
}
lean_dec(v___y_2647_);
lean_dec_ref(v___y_2646_);
lean_dec(v___y_2645_);
lean_dec_ref(v___y_2644_);
lean_dec(v___y_2643_);
lean_dec_ref(v_body_2634_);
return v_res_2651_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__2(lean_object* v_body_2652_, lean_object* v_recArgInfos_2653_, lean_object* v_positions_2654_, lean_object* v_recFnNames_2655_, lean_object* v_containsRecFn_2656_, lean_object* v_below_2657_, uint8_t v___x_2658_, uint8_t v_a_2659_, lean_object* v_x_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_){
_start:
{
lean_object* v___x_2667_; lean_object* v___y_2668_; uint8_t v___y_2669_; 
v___x_2667_ = lean_expr_instantiate1(v_body_2652_, v_x_2660_);
lean_inc_ref(v___y_2664_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2653_, v_positions_2654_, v_recFnNames_2655_, v_containsRecFn_2656_, v_below_2657_, v___x_2667_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_);
v___y_2668_ = _res.v0;
v___y_2669_ = _res.v1;
}
if (v___y_2669_ == 0)
{
lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; uint8_t v___x_2673_; lean_object* v___y_2674_; uint8_t v___y_2675_; 
v___x_2670_ = lean_unsigned_to_nat(1u);
v___x_2671_ = lean_mk_empty_array_with_capacity(v___x_2670_);
v___x_2672_ = lean_array_push(v___x_2671_, v_x_2660_);
v___x_2673_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_2672_, v___y_2668_, v___x_2658_, v_a_2659_, v_a_2659_, v___x_2673_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_);
v___y_2674_ = _res.v0;
v___y_2675_ = _res.v1;
}
lean_dec_ref(v___x_2672_);
struct lean_results_1 _res = {v___y_2674_, v___y_2675_};
return _res;
}
else
{
lean_dec_ref(v_x_2660_);
struct lean_results_1 _res = {v___y_2668_, v___y_2669_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__2___boxed(lean_object* v_body_2676_, lean_object* v_recArgInfos_2677_, lean_object* v_positions_2678_, lean_object* v_recFnNames_2679_, lean_object* v_containsRecFn_2680_, lean_object* v_below_2681_, lean_object* v___x_2682_, lean_object* v_a_2683_, lean_object* v_x_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_){
_start:
{
uint8_t v___x_25415__boxed_2691_; uint8_t v_a_25416__boxed_2692_; lean_object* v_res_2693_; 
v___x_25415__boxed_2691_ = lean_unbox(v___x_2682_);
v_a_25416__boxed_2692_ = lean_unbox(v_a_2683_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__2(v_body_2676_, v_recArgInfos_2677_, v_positions_2678_, v_recFnNames_2679_, v_containsRecFn_2680_, v_below_2681_, v___x_25415__boxed_2691_, v_a_25416__boxed_2692_, v_x_2684_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_, v___y_2689_);
v_res_2693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2693_, 0, _res.v0);
}
lean_dec(v___y_2689_);
lean_dec_ref(v___y_2688_);
lean_dec(v___y_2687_);
lean_dec_ref(v___y_2686_);
lean_dec(v___y_2685_);
lean_dec_ref(v_body_2676_);
return v_res_2693_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__3___boxed(lean_object* v_body_2694_, lean_object* v_recArgInfos_2695_, lean_object* v_positions_2696_, lean_object* v_recFnNames_2697_, lean_object* v_containsRecFn_2698_, lean_object* v_below_2699_, lean_object* v_x_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_){
_start:
{
lean_object* v_res_2707_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__3(v_body_2694_, v_recArgInfos_2695_, v_positions_2696_, v_recFnNames_2697_, v_containsRecFn_2698_, v_below_2699_, v_x_2700_, v___y_2701_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
v_res_2707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2707_, 0, _res.v0);
}
lean_dec(v___y_2705_);
lean_dec_ref(v___y_2704_);
lean_dec(v___y_2703_);
lean_dec_ref(v___y_2702_);
lean_dec(v___y_2701_);
lean_dec_ref(v_x_2700_);
lean_dec_ref(v_body_2694_);
return v_res_2707_;
}
}
static lean_object* _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2709_; lean_object* v___x_2710_; 
v___x_2709_ = ((lean_object*)(l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__0));
v___x_2710_ = l_Lean_stringToMessageData(v___x_2709_);
return v___x_2710_;
}
}
static lean_object* _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2712_; lean_object* v___x_2713_; 
v___x_2712_ = ((lean_object*)(l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__2));
v___x_2713_ = l_Lean_stringToMessageData(v___x_2712_);
return v___x_2713_;
}
}
static lean_object* _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__5(void){
_start:
{
lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2715_ = ((lean_object*)(l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__4));
v___x_2716_ = l_Lean_stringToMessageData(v___x_2715_);
return v___x_2716_;
}
}
static lean_object* _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__7(void){
_start:
{
lean_object* v___x_2718_; lean_object* v___x_2719_; 
v___x_2718_ = ((lean_object*)(l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__6));
v___x_2719_ = l_Lean_stringToMessageData(v___x_2718_);
return v___x_2719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0(lean_object* v___x_2720_, lean_object* v_b_2721_, lean_object* v_recArgInfos_2722_, lean_object* v_positions_2723_, lean_object* v_recFnNames_2724_, lean_object* v_containsRecFn_2725_, uint8_t v___x_2726_, uint8_t v_a_2727_, lean_object* v___x_2728_, lean_object* v_a_2729_, lean_object* v_e_2730_, lean_object* v___x_2731_, lean_object* v_xs_2732_, lean_object* v_altBody_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_){
_start:
{
lean_object* v___y_2741_; lean_object* v___y_2742_; lean_object* v___y_2743_; lean_object* v___y_2744_; lean_object* v___y_2745_; lean_object* v___y_2753_; lean_object* v___y_2754_; lean_object* v___y_2755_; lean_object* v___y_2756_; lean_object* v___y_2757_; lean_object* v_toCold_2770_; lean_object* v_options_2771_; uint8_t v_hasTrace_2772_; 
v_toCold_2770_ = lean_ctor_get(v___y_2737_, 0);
v_options_2771_ = lean_ctor_get(v_toCold_2770_, 2);
v_hasTrace_2772_ = lean_ctor_get_uint8(v_options_2771_, sizeof(void*)*1);
if (v_hasTrace_2772_ == 0)
{
lean_dec(v___x_2731_);
v___y_2753_ = v___y_2734_;
v___y_2754_ = v___y_2735_;
v___y_2755_ = v___y_2736_;
v___y_2756_ = v___y_2737_;
v___y_2757_ = v___y_2738_;
goto v___jp_2752_;
}
else
{
lean_object* v_inheritedTraceOptions_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; uint8_t v___x_2776_; 
v_inheritedTraceOptions_2773_ = lean_ctor_get(v_toCold_2770_, 11);
v___x_2774_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__0___closed__1));
lean_inc(v___x_2731_);
v___x_2775_ = l_Lean_Name_append(v___x_2774_, v___x_2731_);
v___x_2776_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2773_, v_options_2771_, v___x_2775_);
lean_dec(v___x_2775_);
if (v___x_2776_ == 0)
{
lean_dec(v___x_2731_);
v___y_2753_ = v___y_2734_;
v___y_2754_ = v___y_2735_;
v___y_2755_ = v___y_2736_;
v___y_2756_ = v___y_2737_;
v___y_2757_ = v___y_2738_;
goto v___jp_2752_;
}
else
{
lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___y_2789_; uint8_t v___y_2790_; 
v___x_2777_ = lean_obj_once(&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__5, &l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__5_once, _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__5);
v___x_2778_ = l_Nat_reprFast(v_b_2721_);
v___x_2779_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2779_, 0, v___x_2778_);
v___x_2780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2779_);
v___x_2781_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2781_, 0, v___x_2777_);
lean_ctor_set(v___x_2781_, 1, v___x_2780_);
v___x_2782_ = lean_obj_once(&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__7, &l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__7_once, _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__7);
v___x_2783_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2783_, 0, v___x_2781_);
lean_ctor_set(v___x_2783_, 1, v___x_2782_);
lean_inc_ref(v_xs_2732_);
v___x_2784_ = lean_array_to_list(v_xs_2732_);
v___x_2785_ = lean_box(0);
v___x_2786_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__6(v___x_2784_, v___x_2785_);
v___x_2787_ = l_Lean_MessageData_ofList(v___x_2786_);
v___x_2788_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2788_, 0, v___x_2783_);
lean_ctor_set(v___x_2788_, 1, v___x_2787_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7___redArg(v___x_2731_, v___x_2788_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_);
v___y_2789_ = _res.v0;
v___y_2790_ = _res.v1;
}
if (v___y_2790_ == 0)
{
lean_dec(v___y_2789_);
v___y_2753_ = v___y_2734_;
v___y_2754_ = v___y_2735_;
v___y_2755_ = v___y_2736_;
v___y_2756_ = v___y_2737_;
v___y_2757_ = v___y_2738_;
goto v___jp_2752_;
}
else
{
uint8_t v_tag_2791_; 
lean_dec_ref(v_altBody_2733_);
lean_dec_ref(v_xs_2732_);
lean_dec_ref(v_e_2730_);
lean_dec_ref(v_a_2729_);
lean_dec_ref(v_containsRecFn_2725_);
lean_dec_ref(v_recFnNames_2724_);
lean_dec_ref(v_positions_2723_);
lean_dec_ref(v_recArgInfos_2722_);
v_tag_2791_ = 1;
struct lean_results_1 _res = {v___y_2789_, v_tag_2791_};
return _res;
}
}
}
v___jp_2740_:
{
lean_object* v___x_2746_; lean_object* v___y_2747_; uint8_t v___y_2748_; 
v___x_2746_ = lean_array_get_borrowed(v___x_2720_, v_xs_2732_, v_b_2721_);
lean_inc_ref(v___y_2744_);
lean_inc(v___x_2746_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2722_, v_positions_2723_, v_recFnNames_2724_, v_containsRecFn_2725_, v___x_2746_, v_altBody_2733_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_, v___y_2745_);
v___y_2747_ = _res.v0;
v___y_2748_ = _res.v1;
}
if (v___y_2748_ == 0)
{
uint8_t v___x_2749_; lean_object* v___y_2750_; uint8_t v___y_2751_; 
v___x_2749_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2732_, v___y_2747_, v___x_2726_, v_a_2727_, v___x_2726_, v_a_2727_, v___x_2749_, v___y_2742_, v___y_2743_, v___y_2744_, v___y_2745_);
v___y_2750_ = _res.v0;
v___y_2751_ = _res.v1;
}
lean_dec_ref(v_xs_2732_);
struct lean_results_1 _res = {v___y_2750_, v___y_2751_};
return _res;
}
else
{
lean_dec_ref(v_xs_2732_);
struct lean_results_1 _res = {v___y_2747_, v___y_2748_};
return _res;
}
}
v___jp_2752_:
{
lean_object* v___x_2758_; uint8_t v___x_2759_; 
v___x_2758_ = lean_array_get_size(v_xs_2732_);
v___x_2759_ = lean_nat_dec_eq(v___x_2758_, v___x_2728_);
if (v___x_2759_ == 0)
{
lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___y_2767_; uint8_t v___y_2768_; uint8_t v_tag_2769_; 
lean_dec_ref(v_altBody_2733_);
lean_dec_ref(v_xs_2732_);
lean_dec_ref(v_containsRecFn_2725_);
lean_dec_ref(v_recFnNames_2724_);
lean_dec_ref(v_positions_2723_);
lean_dec_ref(v_recArgInfos_2722_);
v___x_2760_ = lean_obj_once(&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__1, &l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__1_once, _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__1);
v___x_2761_ = l_Lean_indentExpr(v_a_2729_);
v___x_2762_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2762_, 0, v___x_2760_);
lean_ctor_set(v___x_2762_, 1, v___x_2761_);
v___x_2763_ = lean_obj_once(&l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__3, &l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__3_once, _init_l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___closed__3);
v___x_2764_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2764_, 0, v___x_2762_);
lean_ctor_set(v___x_2764_, 1, v___x_2763_);
v___x_2765_ = l_Lean_indentExpr(v_e_2730_);
v___x_2766_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2766_, 0, v___x_2764_);
lean_ctor_set(v___x_2766_, 1, v___x_2765_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___redArg(v___x_2766_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_);
v___y_2767_ = _res.v0;
v___y_2768_ = _res.v1;
}
v_tag_2769_ = 1;
struct lean_results_1 _res = {v___y_2767_, v_tag_2769_};
return _res;
}
else
{
lean_dec_ref(v_e_2730_);
lean_dec_ref(v_a_2729_);
v___y_2741_ = v___y_2753_;
v___y_2742_ = v___y_2754_;
v___y_2743_ = v___y_2755_;
v___y_2744_ = v___y_2756_;
v___y_2745_ = v___y_2757_;
goto v___jp_2740_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___boxed(lean_object** _args){
lean_object* v___x_2792_ = _args[0];
lean_object* v_b_2793_ = _args[1];
lean_object* v_recArgInfos_2794_ = _args[2];
lean_object* v_positions_2795_ = _args[3];
lean_object* v_recFnNames_2796_ = _args[4];
lean_object* v_containsRecFn_2797_ = _args[5];
lean_object* v___x_2798_ = _args[6];
lean_object* v_a_2799_ = _args[7];
lean_object* v___x_2800_ = _args[8];
lean_object* v_a_2801_ = _args[9];
lean_object* v_e_2802_ = _args[10];
lean_object* v___x_2803_ = _args[11];
lean_object* v_xs_2804_ = _args[12];
lean_object* v_altBody_2805_ = _args[13];
lean_object* v___y_2806_ = _args[14];
lean_object* v___y_2807_ = _args[15];
lean_object* v___y_2808_ = _args[16];
lean_object* v___y_2809_ = _args[17];
lean_object* v___y_2810_ = _args[18];
lean_object* v___y_2811_ = _args[19];
_start:
{
uint8_t v___x_25491__boxed_2812_; uint8_t v_a_25492__boxed_2813_; lean_object* v_res_2814_; 
v___x_25491__boxed_2812_ = lean_unbox(v___x_2798_);
v_a_25492__boxed_2813_ = lean_unbox(v_a_2799_);
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0(v___x_2792_, v_b_2793_, v_recArgInfos_2794_, v_positions_2795_, v_recFnNames_2796_, v_containsRecFn_2797_, v___x_25491__boxed_2812_, v_a_25492__boxed_2813_, v___x_2800_, v_a_2801_, v_e_2802_, v___x_2803_, v_xs_2804_, v_altBody_2805_, v___y_2806_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_);
v_res_2814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2814_, 0, _res.v0);
}
lean_dec(v___y_2810_);
lean_dec_ref(v___y_2809_);
lean_dec(v___y_2808_);
lean_dec_ref(v___y_2807_);
lean_dec(v___y_2806_);
lean_dec(v___x_2800_);
lean_dec(v_b_2793_);
lean_dec_ref(v___x_2792_);
return v_res_2814_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9(lean_object* v_recArgInfos_2815_, lean_object* v_positions_2816_, lean_object* v_recFnNames_2817_, lean_object* v_containsRecFn_2818_, uint8_t v_a_2819_, lean_object* v_e_2820_, lean_object* v_as_2821_, lean_object* v_bs_2822_, lean_object* v_i_2823_, lean_object* v_cs_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_){
_start:
{
lean_object* v___x_2831_; uint8_t v___x_2832_; 
v___x_2831_ = lean_array_get_size(v_as_2821_);
v___x_2832_ = lean_nat_dec_lt(v_i_2823_, v___x_2831_);
if (v___x_2832_ == 0)
{
uint8_t v_tag_2833_; 
lean_dec(v_i_2823_);
lean_dec_ref(v_e_2820_);
lean_dec_ref(v_containsRecFn_2818_);
lean_dec_ref(v_recFnNames_2817_);
lean_dec_ref(v_positions_2816_);
lean_dec_ref(v_recArgInfos_2815_);
v_tag_2833_ = 0;
struct lean_results_1 _res = {v_cs_2824_, v_tag_2833_};
return _res;
}
else
{
lean_object* v___x_2834_; uint8_t v___x_2835_; 
v___x_2834_ = lean_array_get_size(v_bs_2822_);
v___x_2835_ = lean_nat_dec_lt(v_i_2823_, v___x_2834_);
if (v___x_2835_ == 0)
{
uint8_t v_tag_2836_; 
lean_dec(v_i_2823_);
lean_dec_ref(v_e_2820_);
lean_dec_ref(v_containsRecFn_2818_);
lean_dec_ref(v_recFnNames_2817_);
lean_dec_ref(v_positions_2816_);
lean_dec_ref(v_recArgInfos_2815_);
v_tag_2836_ = 0;
struct lean_results_1 _res = {v_cs_2824_, v_tag_2836_};
return _res;
}
else
{
lean_object* v___x_2837_; uint8_t v___x_2838_; lean_object* v___x_2839_; lean_object* v_a_2840_; lean_object* v_b_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___f_2846_; lean_object* v___y_2847_; uint8_t v___y_2848_; 
v___x_2837_ = l_Lean_instInhabitedExpr;
v___x_2838_ = 0;
v___x_2839_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3));
v_a_2840_ = lean_array_fget_borrowed(v_as_2821_, v_i_2823_);
v_b_2841_ = lean_array_fget_borrowed(v_bs_2822_, v_i_2823_);
v___x_2842_ = lean_unsigned_to_nat(1u);
v___x_2843_ = lean_nat_add(v_b_2841_, v___x_2842_);
v___x_2844_ = lean_box(v___x_2838_);
v___x_2845_ = lean_box(v_a_2819_);
lean_inc_ref(v_e_2820_);
lean_inc_n(v_a_2840_, 2);
lean_inc(v___x_2843_);
lean_inc_ref(v_containsRecFn_2818_);
lean_inc_ref(v_recFnNames_2817_);
lean_inc_ref(v_positions_2816_);
lean_inc_ref(v_recArgInfos_2815_);
lean_inc(v_b_2841_);
v___f_2846_ = lean_alloc_closure((void*)(l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___lam__0___boxed), 20, 12);
lean_closure_set(v___f_2846_, 0, v___x_2837_);
lean_closure_set(v___f_2846_, 1, v_b_2841_);
lean_closure_set(v___f_2846_, 2, v_recArgInfos_2815_);
lean_closure_set(v___f_2846_, 3, v_positions_2816_);
lean_closure_set(v___f_2846_, 4, v_recFnNames_2817_);
lean_closure_set(v___f_2846_, 5, v_containsRecFn_2818_);
lean_closure_set(v___f_2846_, 6, v___x_2844_);
lean_closure_set(v___f_2846_, 7, v___x_2845_);
lean_closure_set(v___f_2846_, 8, v___x_2843_);
lean_closure_set(v___f_2846_, 9, v_a_2840_);
lean_closure_set(v___f_2846_, 10, v_e_2820_);
lean_closure_set(v___f_2846_, 11, v___x_2839_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__8___redArg(v_a_2840_, v___x_2843_, v___f_2846_, v___x_2838_, v___y_2825_, v___y_2826_, v___y_2827_, v___y_2828_, v___y_2829_);
v___y_2847_ = _res.v0;
v___y_2848_ = _res.v1;
}
if (v___y_2848_ == 0)
{
lean_object* v___x_2849_; lean_object* v___x_2850_; 
v___x_2849_ = lean_nat_add(v_i_2823_, v___x_2842_);
lean_dec(v_i_2823_);
v___x_2850_ = lean_array_push(v_cs_2824_, v___y_2847_);
v_i_2823_ = v___x_2849_;
v_cs_2824_ = v___x_2850_;
goto _start;
}
else
{
uint8_t v_tag_2853_; 
lean_dec_ref(v_cs_2824_);
lean_dec(v_i_2823_);
lean_dec_ref(v_e_2820_);
lean_dec_ref(v_containsRecFn_2818_);
lean_dec_ref(v_recFnNames_2817_);
lean_dec_ref(v_positions_2816_);
lean_dec_ref(v_recArgInfos_2815_);
v_tag_2853_ = 1;
struct lean_results_1 _res = {v___y_2847_, v_tag_2853_};
return _res;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__5(void){
_start:
{
lean_object* v___x_2855_; lean_object* v___x_2856_; 
v___x_2855_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__4));
v___x_2856_ = l_Lean_stringToMessageData(v___x_2855_);
return v___x_2856_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__7(void){
_start:
{
lean_object* v___x_2858_; lean_object* v___x_2859_; 
v___x_2858_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__6));
v___x_2859_ = l_Lean_stringToMessageData(v___x_2858_);
return v___x_2859_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__9(void){
_start:
{
lean_object* v___x_2861_; lean_object* v___x_2862_; 
v___x_2861_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__8));
v___x_2862_ = l_Lean_stringToMessageData(v___x_2861_);
return v___x_2862_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(lean_object* v_recArgInfos_2863_, lean_object* v_positions_2864_, lean_object* v_recFnNames_2865_, lean_object* v_containsRecFn_2866_, lean_object* v_below_2867_, lean_object* v_e_2868_, lean_object* v_a_2869_, lean_object* v_a_2870_, lean_object* v_a_2871_, lean_object* v_a_2872_, lean_object* v_a_2873_){
_start:
{
lean_object* v___y_2876_; lean_object* v___y_2877_; lean_object* v___y_2878_; lean_object* v___y_2879_; lean_object* v___y_2880_; lean_object* v___y_2881_; lean_object* v_fixedParamPerm_2882_; lean_object* v___y_2883_; lean_object* v_a_2884_; lean_object* v___y_2896_; lean_object* v_f_2897_; lean_object* v_args_2898_; lean_object* v___y_2899_; lean_object* v___y_2900_; lean_object* v___y_2901_; lean_object* v___y_2902_; lean_object* v___y_2903_; lean_object* v_e_2943_; lean_object* v___y_2944_; lean_object* v___y_2945_; lean_object* v___y_2946_; lean_object* v___y_2947_; lean_object* v___y_2948_; lean_object* v___x_2954_; 
lean_inc_ref(v_containsRecFn_2866_);
lean_inc(v_a_2873_);
lean_inc_ref(v_a_2872_);
lean_inc(v_a_2871_);
lean_inc_ref(v_a_2870_);
lean_inc(v_a_2869_);
lean_inc_ref(v_e_2868_);
v___x_2954_ = lean_apply_7(v_containsRecFn_2866_, v_e_2868_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_, lean_box(0));
if (lean_ptr_tag(v___x_2954_) == 0)
{
lean_object* v_a_2955_; uint8_t v___x_2956_; 
v_a_2955_ = lean_ctor_get(v___x_2954_, 0);
lean_inc(v_a_2955_);
lean_dec_ref_known(v___x_2954_, 1);
v___x_2956_ = lean_unbox(v_a_2955_);
if (v___x_2956_ == 0)
{
uint8_t v_tag_2957_; 
lean_dec(v_a_2955_);
lean_dec_ref(v_a_2872_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
v_tag_2957_ = 0;
struct lean_results_1 _res = {v_e_2868_, v_tag_2957_};
return _res;
}
else
{
uint8_t v___x_2958_; 
v___x_2958_ = 0;
switch(lean_ptr_tag(v_e_2868_))
{
case 6:
{
lean_object* v_binderName_2959_; lean_object* v_binderType_2960_; lean_object* v_body_2961_; uint8_t v_binderInfo_2962_; lean_object* v___x_2963_; lean_object* v___f_2964_; lean_object* v___y_2965_; uint8_t v___y_2966_; 
v_binderName_2959_ = lean_ctor_get(v_e_2868_, 0);
lean_inc(v_binderName_2959_);
v_binderType_2960_ = lean_ctor_get(v_e_2868_, 1);
lean_inc_ref(v_binderType_2960_);
v_body_2961_ = lean_ctor_get(v_e_2868_, 2);
lean_inc_ref(v_body_2961_);
v_binderInfo_2962_ = lean_ctor_get_uint8(v_e_2868_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2868_, 3);
v___x_2963_ = lean_box(v___x_2958_);
lean_inc_ref(v_below_2867_);
lean_inc_ref(v_containsRecFn_2866_);
lean_inc_ref(v_recFnNames_2865_);
lean_inc_ref(v_positions_2864_);
lean_inc_ref(v_recArgInfos_2863_);
v___f_2964_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__1___boxed), 15, 8);
lean_closure_set(v___f_2964_, 0, v_body_2961_);
lean_closure_set(v___f_2964_, 1, v_recArgInfos_2863_);
lean_closure_set(v___f_2964_, 2, v_positions_2864_);
lean_closure_set(v___f_2964_, 3, v_recFnNames_2865_);
lean_closure_set(v___f_2964_, 4, v_containsRecFn_2866_);
lean_closure_set(v___f_2964_, 5, v_below_2867_);
lean_closure_set(v___f_2964_, 6, v___x_2963_);
lean_closure_set(v___f_2964_, 7, v_a_2955_);
lean_inc_ref(v_a_2872_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v_below_2867_, v_binderType_2960_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_2965_ = _res.v0;
v___y_2966_ = _res.v1;
}
if (v___y_2966_ == 0)
{
uint8_t v___x_2967_; lean_object* v___y_2968_; uint8_t v___y_2969_; 
v___x_2967_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg(v_binderName_2959_, v_binderInfo_2962_, v___y_2965_, v___f_2964_, v___x_2967_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_2968_ = _res.v0;
v___y_2969_ = _res.v1;
}
lean_dec_ref(v_a_2872_);
struct lean_results_1 _res = {v___y_2968_, v___y_2969_};
return _res;
}
else
{
lean_dec_ref(v___f_2964_);
lean_dec(v_binderName_2959_);
lean_dec_ref(v_a_2872_);
struct lean_results_1 _res = {v___y_2965_, v___y_2966_};
return _res;
}
}
case 7:
{
lean_object* v_binderName_2970_; lean_object* v_binderType_2971_; lean_object* v_body_2972_; uint8_t v_binderInfo_2973_; lean_object* v___x_2974_; lean_object* v___f_2975_; lean_object* v___y_2976_; uint8_t v___y_2977_; 
v_binderName_2970_ = lean_ctor_get(v_e_2868_, 0);
lean_inc(v_binderName_2970_);
v_binderType_2971_ = lean_ctor_get(v_e_2868_, 1);
lean_inc_ref(v_binderType_2971_);
v_body_2972_ = lean_ctor_get(v_e_2868_, 2);
lean_inc_ref(v_body_2972_);
v_binderInfo_2973_ = lean_ctor_get_uint8(v_e_2868_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2868_, 3);
v___x_2974_ = lean_box(v___x_2958_);
lean_inc_ref(v_below_2867_);
lean_inc_ref(v_containsRecFn_2866_);
lean_inc_ref(v_recFnNames_2865_);
lean_inc_ref(v_positions_2864_);
lean_inc_ref(v_recArgInfos_2863_);
v___f_2975_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__2___boxed), 15, 8);
lean_closure_set(v___f_2975_, 0, v_body_2972_);
lean_closure_set(v___f_2975_, 1, v_recArgInfos_2863_);
lean_closure_set(v___f_2975_, 2, v_positions_2864_);
lean_closure_set(v___f_2975_, 3, v_recFnNames_2865_);
lean_closure_set(v___f_2975_, 4, v_containsRecFn_2866_);
lean_closure_set(v___f_2975_, 5, v_below_2867_);
lean_closure_set(v___f_2975_, 6, v___x_2974_);
lean_closure_set(v___f_2975_, 7, v_a_2955_);
lean_inc_ref(v_a_2872_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v_below_2867_, v_binderType_2971_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_2976_ = _res.v0;
v___y_2977_ = _res.v1;
}
if (v___y_2977_ == 0)
{
uint8_t v___x_2978_; lean_object* v___y_2979_; uint8_t v___y_2980_; 
v___x_2978_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__2___redArg(v_binderName_2970_, v_binderInfo_2973_, v___y_2976_, v___f_2975_, v___x_2978_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_2979_ = _res.v0;
v___y_2980_ = _res.v1;
}
lean_dec_ref(v_a_2872_);
struct lean_results_1 _res = {v___y_2979_, v___y_2980_};
return _res;
}
else
{
lean_dec_ref(v___f_2975_);
lean_dec(v_binderName_2970_);
lean_dec_ref(v_a_2872_);
struct lean_results_1 _res = {v___y_2976_, v___y_2977_};
return _res;
}
}
case 8:
{
lean_object* v_declName_2981_; lean_object* v_type_2982_; lean_object* v_value_2983_; lean_object* v_body_2984_; uint8_t v_nondep_2985_; lean_object* v___f_2986_; lean_object* v___y_2987_; uint8_t v___y_2988_; 
lean_dec(v_a_2955_);
v_declName_2981_ = lean_ctor_get(v_e_2868_, 0);
lean_inc(v_declName_2981_);
v_type_2982_ = lean_ctor_get(v_e_2868_, 1);
lean_inc_ref(v_type_2982_);
v_value_2983_ = lean_ctor_get(v_e_2868_, 2);
lean_inc_ref(v_value_2983_);
v_body_2984_ = lean_ctor_get(v_e_2868_, 3);
lean_inc_ref(v_body_2984_);
v_nondep_2985_ = lean_ctor_get_uint8(v_e_2868_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_2868_, 4);
lean_inc_ref_n(v_below_2867_, 2);
lean_inc_ref_n(v_containsRecFn_2866_, 2);
lean_inc_ref_n(v_recFnNames_2865_, 2);
lean_inc_ref_n(v_positions_2864_, 2);
lean_inc_ref_n(v_recArgInfos_2863_, 2);
v___f_2986_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__3___boxed), 13, 6);
lean_closure_set(v___f_2986_, 0, v_body_2984_);
lean_closure_set(v___f_2986_, 1, v_recArgInfos_2863_);
lean_closure_set(v___f_2986_, 2, v_positions_2864_);
lean_closure_set(v___f_2986_, 3, v_recFnNames_2865_);
lean_closure_set(v___f_2986_, 4, v_containsRecFn_2866_);
lean_closure_set(v___f_2986_, 5, v_below_2867_);
lean_inc_ref(v_a_2872_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v_below_2867_, v_type_2982_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_2987_ = _res.v0;
v___y_2988_ = _res.v1;
}
if (v___y_2988_ == 0)
{
lean_object* v___y_2989_; uint8_t v___y_2990_; 
lean_inc_ref(v_a_2872_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v_below_2867_, v_value_2983_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_2989_ = _res.v0;
v___y_2990_ = _res.v1;
}
if (v___y_2990_ == 0)
{
uint8_t v___x_2991_; lean_object* v___y_2992_; uint8_t v___y_2993_; 
v___x_2991_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3(v_declName_2981_, v___y_2987_, v___y_2989_, v___f_2986_, v_nondep_2985_, v___x_2991_, v___x_2958_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_2992_ = _res.v0;
v___y_2993_ = _res.v1;
}
lean_dec_ref(v_a_2872_);
struct lean_results_1 _res = {v___y_2992_, v___y_2993_};
return _res;
}
else
{
lean_dec(v___y_2987_);
lean_dec_ref(v___f_2986_);
lean_dec(v_declName_2981_);
lean_dec_ref(v_a_2872_);
struct lean_results_1 _res = {v___y_2989_, v___y_2990_};
return _res;
}
}
else
{
lean_dec_ref(v___f_2986_);
lean_dec_ref(v_value_2983_);
lean_dec(v_declName_2981_);
lean_dec_ref(v_a_2872_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
struct lean_results_1 _res = {v___y_2987_, v___y_2988_};
return _res;
}
}
case 10:
{
lean_object* v_data_2994_; lean_object* v_expr_2995_; lean_object* v___x_2996_; 
lean_dec(v_a_2955_);
v_data_2994_ = lean_ctor_get(v_e_2868_, 0);
lean_inc(v_data_2994_);
v_expr_2995_ = lean_ctor_get(v_e_2868_, 1);
lean_inc_ref(v_expr_2995_);
v___x_2996_ = l_Lean_getRecAppSyntax_x3f(v_e_2868_);
lean_dec_ref_known(v_e_2868_, 2);
if (lean_obj_tag(v___x_2996_) == 1)
{
lean_object* v_val_2997_; lean_object* v_toCold_2998_; lean_object* v_currRecDepth_2999_; lean_object* v_ref_3000_; uint16_t v_optionFlags_3001_; uint8_t v_suppressElabErrors_3002_; uint8_t v_checkDeprecated_3003_; uint8_t v_isRecordingDeps_3004_; lean_object* v_ref_3005_; lean_object* v___x_3006_; 
lean_dec(v_data_2994_);
v_val_2997_ = lean_ctor_get(v___x_2996_, 0);
lean_inc(v_val_2997_);
lean_dec_ref_known(v___x_2996_, 1);
v_toCold_2998_ = lean_ctor_get(v_a_2872_, 0);
lean_inc_ref(v_toCold_2998_);
v_currRecDepth_2999_ = lean_ctor_get(v_a_2872_, 1);
lean_inc(v_currRecDepth_2999_);
v_ref_3000_ = lean_ctor_get(v_a_2872_, 2);
lean_inc(v_ref_3000_);
v_optionFlags_3001_ = lean_ctor_get_uint16(v_a_2872_, sizeof(void*)*3);
v_suppressElabErrors_3002_ = lean_ctor_get_uint8(v_a_2872_, sizeof(void*)*3 + 2);
v_checkDeprecated_3003_ = lean_ctor_get_uint8(v_a_2872_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3004_ = lean_ctor_get_uint8(v_a_2872_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_2872_);
v_ref_3005_ = l_Lean_replaceRef(v_val_2997_, v_ref_3000_);
lean_dec(v_ref_3000_);
lean_dec(v_val_2997_);
v___x_3006_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3006_, 0, v_toCold_2998_);
lean_ctor_set(v___x_3006_, 1, v_currRecDepth_2999_);
lean_ctor_set(v___x_3006_, 2, v_ref_3005_);
lean_ctor_set_uint16(v___x_3006_, sizeof(void*)*3, v_optionFlags_3001_);
lean_ctor_set_uint8(v___x_3006_, sizeof(void*)*3 + 2, v_suppressElabErrors_3002_);
lean_ctor_set_uint8(v___x_3006_, sizeof(void*)*3 + 3, v_checkDeprecated_3003_);
lean_ctor_set_uint8(v___x_3006_, sizeof(void*)*3 + 4, v_isRecordingDeps_3004_);
v_e_2868_ = v_expr_2995_;
v_a_2872_ = v___x_3006_;
goto _start;
}
else
{
lean_object* v___y_3009_; uint8_t v___y_3010_; 
lean_dec(v___x_2996_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v_below_2867_, v_expr_2995_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_3009_ = _res.v0;
v___y_3010_ = _res.v1;
}
if (v___y_3010_ == 0)
{
lean_object* v___x_3011_; uint8_t v_tag_3012_; 
v___x_3011_ = l_Lean_mkMData(v_data_2994_, v___y_3009_);
v_tag_3012_ = 0;
struct lean_results_1 _res = {v___x_3011_, v_tag_3012_};
return _res;
}
else
{
lean_dec(v_data_2994_);
struct lean_results_1 _res = {v___y_3009_, v___y_3010_};
return _res;
}
}
}
case 11:
{
lean_object* v_typeName_3013_; lean_object* v_idx_3014_; lean_object* v_struct_3015_; lean_object* v___y_3016_; uint8_t v___y_3017_; 
lean_dec(v_a_2955_);
v_typeName_3013_ = lean_ctor_get(v_e_2868_, 0);
lean_inc(v_typeName_3013_);
v_idx_3014_ = lean_ctor_get(v_e_2868_, 1);
lean_inc(v_idx_3014_);
v_struct_3015_ = lean_ctor_get(v_e_2868_, 2);
lean_inc_ref(v_struct_3015_);
lean_dec_ref_known(v_e_2868_, 3);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v_below_2867_, v_struct_3015_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_3016_ = _res.v0;
v___y_3017_ = _res.v1;
}
if (v___y_3017_ == 0)
{
lean_object* v___x_3018_; uint8_t v_tag_3019_; 
v___x_3018_ = l_Lean_mkProj(v_typeName_3013_, v_idx_3014_, v___y_3016_);
v_tag_3019_ = 0;
struct lean_results_1 _res = {v___x_3018_, v_tag_3019_};
return _res;
}
else
{
lean_dec(v_idx_3014_);
lean_dec(v_typeName_3013_);
struct lean_results_1 _res = {v___y_3016_, v___y_3017_};
return _res;
}
}
case 5:
{
uint8_t v___x_3020_; lean_object* v___y_3021_; uint8_t v___y_3022_; 
v___x_3020_ = lean_unbox(v_a_2955_);
{
struct lean_results_1 _res = l_Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4(v_e_2868_, v___x_3020_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_3021_ = _res.v0;
v___y_3022_ = _res.v1;
}
if (v___y_3022_ == 0)
{
if (!lean_is_scalar(v___y_3021_))
{
lean_object* v_val_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; uint8_t v___x_3026_; 
v_val_3023_ = lean_ctor_get(v___y_3021_, 0);
lean_inc(v_val_3023_);
lean_dec_ref_known(v___y_3021_, 1);
v___x_3024_ = lean_unsigned_to_nat(0u);
v___x_3025_ = lean_array_get_size(v_recArgInfos_2863_);
v___x_3026_ = lean_nat_dec_lt(v___x_3024_, v___x_3025_);
if (v___x_3026_ == 0)
{
lean_dec(v_val_3023_);
lean_dec(v_a_2955_);
v_e_2943_ = v_e_2868_;
v___y_2944_ = v_a_2869_;
v___y_2945_ = v_a_2870_;
v___y_2946_ = v_a_2871_;
v___y_2947_ = v_a_2872_;
v___y_2948_ = v_a_2873_;
goto v___jp_2942_;
}
else
{
if (v___x_3026_ == 0)
{
lean_dec(v_val_3023_);
lean_dec(v_a_2955_);
v_e_2943_ = v_e_2868_;
v___y_2944_ = v_a_2869_;
v___y_2945_ = v_a_2870_;
v___y_2946_ = v_a_2871_;
v___y_2947_ = v_a_2872_;
v___y_2948_ = v_a_2873_;
goto v___jp_2942_;
}
else
{
size_t v___x_3027_; size_t v___x_3028_; uint8_t v___x_3029_; 
v___x_3027_ = ((size_t)0ULL);
v___x_3028_ = lean_usize_of_nat(v___x_3025_);
v___x_3029_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__5(v_e_2868_, v_recArgInfos_2863_, v___x_3027_, v___x_3028_);
if (v___x_3029_ == 0)
{
lean_dec(v_val_3023_);
lean_dec(v_a_2955_);
v_e_2943_ = v_e_2868_;
v___y_2944_ = v_a_2869_;
v___y_2945_ = v_a_2870_;
v___y_2946_ = v_a_2871_;
v___y_2947_ = v_a_2872_;
v___y_2948_ = v_a_2873_;
goto v___jp_2942_;
}
else
{
lean_object* v_toCold_3030_; lean_object* v_inheritedTraceOptions_3031_; lean_object* v___x_3032_; lean_object* v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3074_; uint8_t v___y_3075_; 
v_toCold_3030_ = lean_ctor_get(v_a_2872_, 0);
v_inheritedTraceOptions_3031_ = lean_ctor_get(v_toCold_3030_, 11);
v___x_3032_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___closed__3));
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__4(v___x_3032_, v_inheritedTraceOptions_3031_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_3074_ = _res.v0;
v___y_3075_ = _res.v1;
}
if (v___y_3075_ == 0)
{
uint8_t v___x_3076_; 
v___x_3076_ = lean_unbox(v___y_3074_);
lean_dec(v___y_3074_);
if (v___x_3076_ == 0)
{
v___y_3034_ = v_a_2869_;
v___y_3035_ = v_a_2870_;
v___y_3036_ = v_a_2871_;
v___y_3037_ = v_a_2872_;
v___y_3038_ = v_a_2873_;
goto v___jp_3033_;
}
else
{
lean_object* v___x_3077_; 
lean_inc_ref(v_below_2867_);
v___x_3077_ = lean_infer_type(v_below_2867_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
if (lean_ptr_tag(v___x_3077_) == 0)
{
lean_object* v_a_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___y_3086_; uint8_t v___y_3087_; 
v_a_3078_ = lean_ctor_get(v___x_3077_, 0);
lean_inc(v_a_3078_);
lean_dec_ref_known(v___x_3077_, 1);
v___x_3079_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__7, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__7_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__7);
lean_inc_ref(v_below_2867_);
v___x_3080_ = l_Lean_MessageData_ofExpr(v_below_2867_);
v___x_3081_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3081_, 0, v___x_3079_);
lean_ctor_set(v___x_3081_, 1, v___x_3080_);
v___x_3082_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__9, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__9_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__9);
v___x_3083_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3083_, 0, v___x_3081_);
lean_ctor_set(v___x_3083_, 1, v___x_3082_);
v___x_3084_ = l_Lean_MessageData_ofExpr(v_a_3078_);
v___x_3085_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3085_, 0, v___x_3083_);
lean_ctor_set(v___x_3085_, 1, v___x_3084_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7___redArg(v___x_3032_, v___x_3085_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_3086_ = _res.v0;
v___y_3087_ = _res.v1;
}
if (v___y_3087_ == 0)
{
lean_dec(v___y_3086_);
v___y_3034_ = v_a_2869_;
v___y_3035_ = v_a_2870_;
v___y_3036_ = v_a_2871_;
v___y_3037_ = v_a_2872_;
v___y_3038_ = v_a_2873_;
goto v___jp_3033_;
}
else
{
uint8_t v_tag_3088_; 
lean_dec(v_val_3023_);
lean_dec_ref_known(v_e_2868_, 2);
lean_dec(v_a_2955_);
lean_dec_ref(v_a_2872_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
v_tag_3088_ = 1;
struct lean_results_1 _res = {v___y_3086_, v_tag_3088_};
return _res;
}
}
else
{
lean_dec(v_val_3023_);
lean_dec_ref_known(v_e_2868_, 2);
lean_dec(v_a_2955_);
lean_dec_ref(v_a_2872_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3077_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3077_);
lean_dec_ref(v___x_3077_);
return _res;
}
}
}
else
{
uint8_t v_tag_3089_; 
lean_dec(v_val_3023_);
lean_dec_ref_known(v_e_2868_, 2);
lean_dec(v_a_2955_);
lean_dec_ref(v_a_2872_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
v_tag_3089_ = 1;
struct lean_results_1 _res = {v___y_3074_, v_tag_3089_};
return _res;
}
v___jp_3033_:
{
lean_object* v___y_3039_; uint8_t v___y_3040_; 
lean_inc_ref(v_below_2867_);
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_addArg_x3f(v_val_3023_, v_below_2867_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_);
v___y_3039_ = _res.v0;
v___y_3040_ = _res.v1;
}
if (v___y_3040_ == 0)
{
if (lean_obj_tag(v___y_3039_) == 1)
{
lean_object* v_val_3041_; lean_object* v_toMatcherInfo_3042_; lean_object* v_matcherName_3043_; lean_object* v_matcherLevels_3044_; lean_object* v_params_3045_; lean_object* v_motive_3046_; lean_object* v_discrs_3047_; lean_object* v_alts_3048_; lean_object* v_remaining_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; uint8_t v___x_3052_; lean_object* v___y_3053_; uint8_t v___y_3054_; 
v_val_3041_ = lean_ctor_get(v___y_3039_, 0);
lean_inc(v_val_3041_);
lean_dec_ref_known(v___y_3039_, 1);
v_toMatcherInfo_3042_ = lean_ctor_get(v_val_3041_, 0);
lean_inc_ref(v_toMatcherInfo_3042_);
v_matcherName_3043_ = lean_ctor_get(v_val_3041_, 1);
lean_inc(v_matcherName_3043_);
v_matcherLevels_3044_ = lean_ctor_get(v_val_3041_, 2);
lean_inc_ref(v_matcherLevels_3044_);
v_params_3045_ = lean_ctor_get(v_val_3041_, 3);
lean_inc_ref(v_params_3045_);
v_motive_3046_ = lean_ctor_get(v_val_3041_, 4);
lean_inc_ref(v_motive_3046_);
v_discrs_3047_ = lean_ctor_get(v_val_3041_, 5);
lean_inc_ref(v_discrs_3047_);
v_alts_3048_ = lean_ctor_get(v_val_3041_, 6);
lean_inc_ref(v_alts_3048_);
v_remaining_3049_ = lean_ctor_get(v_val_3041_, 7);
lean_inc_ref(v_remaining_3049_);
v___x_3050_ = l_Lean_Meta_MatcherApp_altNumParams(v_val_3041_);
v___x_3051_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2___closed__0));
v___x_3052_ = lean_unbox(v_a_2955_);
lean_dec(v_a_2955_);
lean_inc_ref(v_containsRecFn_2866_);
lean_inc_ref(v_recFnNames_2865_);
lean_inc_ref(v_positions_2864_);
lean_inc_ref(v_recArgInfos_2863_);
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v___x_3052_, v_e_2868_, v_alts_3048_, v___x_3050_, v___x_3024_, v___x_3051_, v___y_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_);
v___y_3053_ = _res.v0;
v___y_3054_ = _res.v1;
}
lean_dec_ref(v___x_3050_);
lean_dec_ref(v_alts_3048_);
if (v___y_3054_ == 0)
{
size_t v_sz_3055_; lean_object* v___y_3056_; uint8_t v___y_3057_; 
v_sz_3055_ = lean_array_size(v_discrs_3047_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__0(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v_below_2867_, v_sz_3055_, v___x_3027_, v_discrs_3047_, v___y_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_);
v___y_3056_ = _res.v0;
v___y_3057_ = _res.v1;
}
lean_dec_ref(v___y_3037_);
if (v___y_3057_ == 0)
{
lean_object* v___x_3058_; lean_object* v___x_3059_; uint8_t v_tag_3060_; 
v___x_3058_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3058_, 0, v_toMatcherInfo_3042_);
lean_ctor_set(v___x_3058_, 1, v_matcherName_3043_);
lean_ctor_set(v___x_3058_, 2, v_matcherLevels_3044_);
lean_ctor_set(v___x_3058_, 3, v_params_3045_);
lean_ctor_set(v___x_3058_, 4, v_motive_3046_);
lean_ctor_set(v___x_3058_, 5, v___y_3056_);
lean_ctor_set(v___x_3058_, 6, v___y_3053_);
lean_ctor_set(v___x_3058_, 7, v_remaining_3049_);
v___x_3059_ = l_Lean_Meta_MatcherApp_toExpr(v___x_3058_);
v_tag_3060_ = 0;
struct lean_results_1 _res = {v___x_3059_, v_tag_3060_};
return _res;
}
else
{
uint8_t v_tag_3061_; 
lean_dec(v___y_3053_);
lean_dec_ref(v_remaining_3049_);
lean_dec_ref(v_motive_3046_);
lean_dec_ref(v_params_3045_);
lean_dec_ref(v_matcherLevels_3044_);
lean_dec(v_matcherName_3043_);
lean_dec_ref(v_toMatcherInfo_3042_);
v_tag_3061_ = 1;
struct lean_results_1 _res = {v___y_3056_, v_tag_3061_};
return _res;
}
}
else
{
uint8_t v_tag_3062_; 
lean_dec_ref(v_remaining_3049_);
lean_dec_ref(v_discrs_3047_);
lean_dec_ref(v_motive_3046_);
lean_dec_ref(v_params_3045_);
lean_dec_ref(v_matcherLevels_3044_);
lean_dec(v_matcherName_3043_);
lean_dec_ref(v_toMatcherInfo_3042_);
lean_dec_ref(v___y_3037_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
v_tag_3062_ = 1;
struct lean_results_1 _res = {v___y_3053_, v_tag_3062_};
return _res;
}
}
else
{
lean_object* v_toCold_3063_; lean_object* v_inheritedTraceOptions_3064_; lean_object* v___y_3065_; uint8_t v___y_3066_; 
lean_dec(v___y_3039_);
lean_dec(v_a_2955_);
v_toCold_3063_ = lean_ctor_get(v___y_3037_, 0);
v_inheritedTraceOptions_3064_ = lean_ctor_get(v_toCold_3063_, 11);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__4(v___x_3032_, v_inheritedTraceOptions_3064_, v___y_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_);
v___y_3065_ = _res.v0;
v___y_3066_ = _res.v1;
}
if (v___y_3066_ == 0)
{
uint8_t v___x_3067_; 
v___x_3067_ = lean_unbox(v___y_3065_);
lean_dec(v___y_3065_);
if (v___x_3067_ == 0)
{
v_e_2943_ = v_e_2868_;
v___y_2944_ = v___y_3034_;
v___y_2945_ = v___y_3035_;
v___y_2946_ = v___y_3036_;
v___y_2947_ = v___y_3037_;
v___y_2948_ = v___y_3038_;
goto v___jp_2942_;
}
else
{
lean_object* v___x_3068_; lean_object* v___y_3069_; uint8_t v___y_3070_; 
v___x_3068_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__5, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__5);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7___redArg(v___x_3032_, v___x_3068_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_);
v___y_3069_ = _res.v0;
v___y_3070_ = _res.v1;
}
if (v___y_3070_ == 0)
{
lean_dec(v___y_3069_);
v_e_2943_ = v_e_2868_;
v___y_2944_ = v___y_3034_;
v___y_2945_ = v___y_3035_;
v___y_2946_ = v___y_3036_;
v___y_2947_ = v___y_3037_;
v___y_2948_ = v___y_3038_;
goto v___jp_2942_;
}
else
{
uint8_t v_tag_3071_; 
lean_dec_ref(v___y_3037_);
lean_dec_ref_known(v_e_2868_, 2);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
v_tag_3071_ = 1;
struct lean_results_1 _res = {v___y_3069_, v_tag_3071_};
return _res;
}
}
}
else
{
uint8_t v_tag_3072_; 
lean_dec_ref(v___y_3037_);
lean_dec_ref_known(v_e_2868_, 2);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
v_tag_3072_ = 1;
struct lean_results_1 _res = {v___y_3065_, v_tag_3072_};
return _res;
}
}
}
else
{
uint8_t v_tag_3073_; 
lean_dec_ref(v___y_3037_);
lean_dec_ref_known(v_e_2868_, 2);
lean_dec(v_a_2955_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
v_tag_3073_ = 1;
struct lean_results_1 _res = {v___y_3039_, v_tag_3073_};
return _res;
}
}
}
}
}
}
else
{
lean_dec(v_a_2955_);
v_e_2943_ = v_e_2868_;
v___y_2944_ = v_a_2869_;
v___y_2945_ = v_a_2870_;
v___y_2946_ = v_a_2871_;
v___y_2947_ = v_a_2872_;
v___y_2948_ = v_a_2873_;
goto v___jp_2942_;
}
}
else
{
uint8_t v_tag_3090_; 
lean_dec_ref_known(v_e_2868_, 2);
lean_dec(v_a_2955_);
lean_dec_ref(v_a_2872_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
v_tag_3090_ = 1;
struct lean_results_1 _res = {v___y_3021_, v_tag_3090_};
return _res;
}
}
default: 
{
lean_object* v___y_3091_; uint8_t v___y_3092_; 
lean_dec(v_a_2955_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
lean_inc_ref(v_e_2868_);
{
struct lean_results_1 _res = l_Lean_Elab_ensureNoRecFn(v_recFnNames_2865_, v_e_2868_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_3091_ = _res.v0;
v___y_3092_ = _res.v1;
}
lean_dec_ref(v_a_2872_);
if (v___y_3092_ == 0)
{
uint8_t v_tag_3093_; 
lean_dec(v___y_3091_);
v_tag_3093_ = 0;
struct lean_results_1 _res = {v_e_2868_, v_tag_3093_};
return _res;
}
else
{
uint8_t v_tag_3094_; 
lean_dec_ref(v_e_2868_);
v_tag_3094_ = 1;
struct lean_results_1 _res = {v___y_3091_, v_tag_3094_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_3095_; uint8_t v_tag_3096_; 
lean_dec_ref(v_a_2872_);
lean_dec_ref(v_e_2868_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
v_a_3095_ = lean_ctor_get(v___x_2954_, 0);
lean_inc(v_a_3095_);
lean_dec_ref_known(v___x_2954_, 1);
v_tag_3096_ = 1;
struct lean_results_1 _res = {v_a_3095_, v_tag_3096_};
return _res;
}
v___jp_2875_:
{
lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v_snd_2887_; size_t v_sz_2888_; size_t v___x_2889_; lean_object* v___y_2890_; uint8_t v___y_2891_; 
v___x_2885_ = l_Lean_Elab_FixedParamPerm_pickVarying___redArg(v_fixedParamPerm_2882_, v___y_2883_);
lean_dec_ref(v___y_2883_);
lean_dec_ref(v_fixedParamPerm_2882_);
v___x_2886_ = l_Lean_Elab_Structural_RecArgInfo_pickIndicesMajor(v___y_2881_, v___x_2885_);
v_snd_2887_ = lean_ctor_get(v___x_2886_, 1);
lean_inc(v_snd_2887_);
lean_dec_ref(v___x_2886_);
v_sz_2888_ = lean_array_size(v_snd_2887_);
v___x_2889_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__0(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v_below_2867_, v_sz_2888_, v___x_2889_, v_snd_2887_, v___y_2879_, v___y_2877_, v___y_2876_, v___y_2880_, v___y_2878_);
v___y_2890_ = _res.v0;
v___y_2891_ = _res.v1;
}
lean_dec_ref(v___y_2880_);
if (v___y_2891_ == 0)
{
lean_object* v___x_2892_; uint8_t v_tag_2893_; 
v___x_2892_ = l_Lean_mkAppN(v_a_2884_, v___y_2890_);
lean_dec(v___y_2890_);
v_tag_2893_ = 0;
struct lean_results_1 _res = {v___x_2892_, v_tag_2893_};
return _res;
}
else
{
uint8_t v_tag_2894_; 
lean_dec_ref(v_a_2884_);
v_tag_2894_ = 1;
struct lean_results_1 _res = {v___y_2890_, v_tag_2894_};
return _res;
}
}
v___jp_2895_:
{
lean_object* v___f_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; 
lean_inc_ref(v_f_2897_);
v___f_2904_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2904_, 0, v_f_2897_);
v___x_2905_ = lean_unsigned_to_nat(0u);
v___x_2906_ = l___private_Init_Data_Array_Basic_0__Array_findFinIdx_x3f_loop(lean_box(0), v___f_2904_, v_recArgInfos_2863_, v___x_2905_);
if (lean_obj_tag(v___x_2906_) == 1)
{
lean_object* v_val_2907_; lean_object* v___x_2908_; lean_object* v_fixedParamPerm_2909_; lean_object* v_recArgPos_2910_; lean_object* v_indGroupInst_2911_; lean_object* v___x_2912_; uint8_t v___x_2913_; 
lean_dec_ref(v_f_2897_);
v_val_2907_ = lean_ctor_get(v___x_2906_, 0);
lean_inc(v_val_2907_);
lean_dec_ref_known(v___x_2906_, 1);
v___x_2908_ = lean_array_fget_borrowed(v_recArgInfos_2863_, v_val_2907_);
v_fixedParamPerm_2909_ = lean_ctor_get(v___x_2908_, 1);
v_recArgPos_2910_ = lean_ctor_get(v___x_2908_, 2);
v_indGroupInst_2911_ = lean_ctor_get(v___x_2908_, 4);
v___x_2912_ = lean_array_get_size(v_args_2898_);
v___x_2913_ = lean_nat_dec_lt(v_recArgPos_2910_, v___x_2912_);
if (v___x_2913_ == 0)
{
lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___y_2917_; uint8_t v___y_2918_; 
lean_dec(v_val_2907_);
lean_dec_ref(v_args_2898_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
v___x_2914_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__1);
v___x_2915_ = l_Lean_indentExpr(v___y_2896_);
v___x_2916_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2914_);
lean_ctor_set(v___x_2916_, 1, v___x_2915_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___redArg(v___x_2916_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_);
v___y_2917_ = _res.v0;
v___y_2918_ = _res.v1;
}
lean_dec_ref(v___y_2902_);
struct lean_results_1 _res = {v___y_2917_, v___y_2918_};
return _res;
}
else
{
lean_object* v___x_2919_; lean_object* v___y_2920_; uint8_t v___y_2921_; 
v___x_2919_ = lean_array_fget_borrowed(v_args_2898_, v_recArgPos_2910_);
lean_inc_ref(v___y_2902_);
lean_inc(v___x_2919_);
lean_inc_ref(v_below_2867_);
lean_inc_ref(v_containsRecFn_2866_);
lean_inc_ref(v_recFnNames_2865_);
lean_inc_ref(v_positions_2864_);
lean_inc_ref(v_recArgInfos_2863_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v_below_2867_, v___x_2919_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_);
v___y_2920_ = _res.v0;
v___y_2921_ = _res.v1;
}
if (v___y_2921_ == 0)
{
lean_object* v_params_2922_; lean_object* v___x_2923_; lean_object* v___y_2924_; uint8_t v___y_2925_; 
v_params_2922_ = lean_ctor_get(v_indGroupInst_2911_, 2);
v___x_2923_ = lean_array_get_size(v_params_2922_);
lean_inc_ref(v_positions_2864_);
lean_inc_ref(v_below_2867_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_toBelow(v_below_2867_, v___x_2923_, v_positions_2864_, v_val_2907_, v___y_2920_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_);
v___y_2924_ = _res.v0;
v___y_2925_ = _res.v1;
}
if (v___y_2925_ == 0)
{
lean_dec_ref(v___y_2896_);
lean_inc_ref(v_fixedParamPerm_2909_);
lean_inc(v___x_2908_);
v___y_2876_ = v___y_2901_;
v___y_2877_ = v___y_2900_;
v___y_2878_ = v___y_2903_;
v___y_2879_ = v___y_2899_;
v___y_2880_ = v___y_2902_;
v___y_2881_ = v___x_2908_;
v_fixedParamPerm_2882_ = v_fixedParamPerm_2909_;
v___y_2883_ = v_args_2898_;
v_a_2884_ = v___y_2924_;
goto v___jp_2875_;
}
else
{
uint8_t v___x_2926_; 
v___x_2926_ = l_Lean_Exception_isInterrupt(v___y_2924_);
if (v___x_2926_ == 0)
{
uint8_t v___x_2927_; 
lean_inc(v___y_2924_);
v___x_2927_ = l_Lean_Exception_isRuntime(v___y_2924_);
if (v___x_2927_ == 0)
{
lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___y_2931_; uint8_t v___y_2932_; 
lean_dec(v___y_2924_);
v___x_2928_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__3, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___closed__3);
v___x_2929_ = l_Lean_indentExpr(v___y_2896_);
v___x_2930_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2930_, 0, v___x_2928_);
lean_ctor_set(v___x_2930_, 1, v___x_2929_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___redArg(v___x_2930_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_);
v___y_2931_ = _res.v0;
v___y_2932_ = _res.v1;
}
if (v___y_2932_ == 0)
{
lean_inc_ref(v_fixedParamPerm_2909_);
lean_inc(v___x_2908_);
v___y_2876_ = v___y_2901_;
v___y_2877_ = v___y_2900_;
v___y_2878_ = v___y_2903_;
v___y_2879_ = v___y_2899_;
v___y_2880_ = v___y_2902_;
v___y_2881_ = v___x_2908_;
v_fixedParamPerm_2882_ = v_fixedParamPerm_2909_;
v___y_2883_ = v_args_2898_;
v_a_2884_ = v___y_2931_;
goto v___jp_2875_;
}
else
{
lean_dec_ref(v___y_2902_);
lean_dec_ref(v_args_2898_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
struct lean_results_1 _res = {v___y_2931_, v___y_2932_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2902_);
lean_dec_ref(v_args_2898_);
lean_dec_ref(v___y_2896_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
struct lean_results_1 _res = {v___y_2924_, v___y_2925_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2902_);
lean_dec_ref(v_args_2898_);
lean_dec_ref(v___y_2896_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
struct lean_results_1 _res = {v___y_2924_, v___y_2925_};
return _res;
}
}
}
else
{
lean_dec(v_val_2907_);
lean_dec_ref(v___y_2902_);
lean_dec_ref(v_args_2898_);
lean_dec_ref(v___y_2896_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
struct lean_results_1 _res = {v___y_2920_, v___y_2921_};
return _res;
}
}
}
else
{
lean_object* v___y_2933_; uint8_t v___y_2934_; 
lean_dec(v___x_2906_);
lean_dec_ref(v___y_2896_);
lean_inc_ref(v___y_2902_);
lean_inc_ref(v_below_2867_);
lean_inc_ref(v_containsRecFn_2866_);
lean_inc_ref(v_recFnNames_2865_);
lean_inc_ref(v_positions_2864_);
lean_inc_ref(v_recArgInfos_2863_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v_below_2867_, v_f_2897_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_);
v___y_2933_ = _res.v0;
v___y_2934_ = _res.v1;
}
if (v___y_2934_ == 0)
{
size_t v_sz_2935_; size_t v___x_2936_; lean_object* v___y_2937_; uint8_t v___y_2938_; 
v_sz_2935_ = lean_array_size(v_args_2898_);
v___x_2936_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__0(v_recArgInfos_2863_, v_positions_2864_, v_recFnNames_2865_, v_containsRecFn_2866_, v_below_2867_, v_sz_2935_, v___x_2936_, v_args_2898_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_);
v___y_2937_ = _res.v0;
v___y_2938_ = _res.v1;
}
lean_dec_ref(v___y_2902_);
if (v___y_2938_ == 0)
{
lean_object* v___x_2939_; uint8_t v_tag_2940_; 
v___x_2939_ = l_Lean_mkAppN(v___y_2933_, v___y_2937_);
lean_dec(v___y_2937_);
v_tag_2940_ = 0;
struct lean_results_1 _res = {v___x_2939_, v_tag_2940_};
return _res;
}
else
{
uint8_t v_tag_2941_; 
lean_dec(v___y_2933_);
v_tag_2941_ = 1;
struct lean_results_1 _res = {v___y_2937_, v_tag_2941_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2902_);
lean_dec_ref(v_args_2898_);
lean_dec_ref(v_below_2867_);
lean_dec_ref(v_containsRecFn_2866_);
lean_dec_ref(v_recFnNames_2865_);
lean_dec_ref(v_positions_2864_);
lean_dec_ref(v_recArgInfos_2863_);
struct lean_results_1 _res = {v___y_2933_, v___y_2934_};
return _res;
}
}
}
v___jp_2942_:
{
lean_object* v___x_2949_; uint8_t v___x_2950_; 
v___x_2949_ = l_Lean_Expr_getAppFn(v_e_2943_);
v___x_2950_ = l_Lean_Expr_isApp(v_e_2943_);
if (v___x_2950_ == 0)
{
lean_object* v___x_2951_; 
v___x_2951_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux___lam__2___closed__0));
v___y_2896_ = v_e_2943_;
v_f_2897_ = v___x_2949_;
v_args_2898_ = v___x_2951_;
v___y_2899_ = v___y_2944_;
v___y_2900_ = v___y_2945_;
v___y_2901_ = v___y_2946_;
v___y_2902_ = v___y_2947_;
v___y_2903_ = v___y_2948_;
goto v___jp_2895_;
}
else
{
lean_object* v___x_2952_; lean_object* v___x_2953_; 
v___x_2952_ = l_Lean_Expr_getAppNumArgs(v_e_2943_);
v___x_2953_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2952_, v_e_2943_);
lean_dec(v___x_2952_);
v___y_2896_ = v_e_2943_;
v_f_2897_ = v___x_2949_;
v_args_2898_ = v___x_2953_;
v___y_2899_ = v___y_2944_;
v___y_2900_ = v___y_2945_;
v___y_2901_ = v___y_2946_;
v___y_2902_ = v___y_2947_;
v___y_2903_ = v___y_2948_;
goto v___jp_2895_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___lam__3(lean_object* v_body_3097_, lean_object* v_recArgInfos_3098_, lean_object* v_positions_3099_, lean_object* v_recFnNames_3100_, lean_object* v_containsRecFn_3101_, lean_object* v_below_3102_, lean_object* v_x_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_){
_start:
{
lean_object* v___x_3110_; 
v___x_3110_ = lean_expr_instantiate1(v_body_3097_, v_x_3103_);
lean_inc_ref(v___y_3107_);
return l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_3098_, v_positions_3099_, v_recFnNames_3100_, v_containsRecFn_3101_, v_below_3102_, v___x_3110_, v___y_3104_, v___y_3105_, v___y_3106_, v___y_3107_, v___y_3108_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__0___boxed(lean_object* v_recArgInfos_3113_, lean_object* v_positions_3114_, lean_object* v_recFnNames_3115_, lean_object* v_containsRecFn_3116_, lean_object* v_below_3117_, lean_object* v_sz_3118_, lean_object* v_i_3119_, lean_object* v_bs_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_){
_start:
{
size_t v_sz_boxed_3127_; size_t v_i_boxed_3128_; lean_object* v_res_3129_; 
v_sz_boxed_3127_ = lean_unbox_usize(v_sz_3118_);
lean_dec(v_sz_3118_);
v_i_boxed_3128_ = lean_unbox_usize(v_i_3119_);
lean_dec(v_i_3119_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__0(v_recArgInfos_3113_, v_positions_3114_, v_recFnNames_3115_, v_containsRecFn_3116_, v_below_3117_, v_sz_boxed_3127_, v_i_boxed_3128_, v_bs_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_);
v_res_3129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3129_, 0, _res.v0);
}
lean_dec(v___y_3125_);
lean_dec_ref(v___y_3124_);
lean_dec(v___y_3123_);
lean_dec_ref(v___y_3122_);
lean_dec(v___y_3121_);
return v_res_3129_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9___boxed(lean_object* v_recArgInfos_3130_, lean_object* v_positions_3131_, lean_object* v_recFnNames_3132_, lean_object* v_containsRecFn_3133_, lean_object* v_a_3134_, lean_object* v_e_3135_, lean_object* v_as_3136_, lean_object* v_bs_3137_, lean_object* v_i_3138_, lean_object* v_cs_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_){
_start:
{
uint8_t v_a_25449__boxed_3146_; lean_object* v_res_3147_; 
v_a_25449__boxed_3146_ = lean_unbox(v_a_3134_);
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__9(v_recArgInfos_3130_, v_positions_3131_, v_recFnNames_3132_, v_containsRecFn_3133_, v_a_25449__boxed_3146_, v_e_3135_, v_as_3136_, v_bs_3137_, v_i_3138_, v_cs_3139_, v___y_3140_, v___y_3141_, v___y_3142_, v___y_3143_, v___y_3144_);
v_res_3147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3147_, 0, _res.v0);
}
lean_dec(v___y_3144_);
lean_dec_ref(v___y_3143_);
lean_dec(v___y_3142_);
lean_dec_ref(v___y_3141_);
lean_dec(v___y_3140_);
lean_dec_ref(v_bs_3137_);
lean_dec_ref(v_as_3136_);
return v_res_3147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop___boxed(lean_object* v_recArgInfos_3148_, lean_object* v_positions_3149_, lean_object* v_recFnNames_3150_, lean_object* v_containsRecFn_3151_, lean_object* v_below_3152_, lean_object* v_e_3153_, lean_object* v_a_3154_, lean_object* v_a_3155_, lean_object* v_a_3156_, lean_object* v_a_3157_, lean_object* v_a_3158_, lean_object* v_a_3159_){
_start:
{
lean_object* v_res_3160_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_3148_, v_positions_3149_, v_recFnNames_3150_, v_containsRecFn_3151_, v_below_3152_, v_e_3153_, v_a_3154_, v_a_3155_, v_a_3156_, v_a_3157_, v_a_3158_);
v_res_3160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3160_, 0, _res.v0);
}
lean_dec(v_a_3158_);
lean_dec(v_a_3156_);
lean_dec_ref(v_a_3155_);
lean_dec(v_a_3154_);
return v_res_3160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1(lean_object* v_00_u03b1_3161_, lean_object* v_msg_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___redArg(v_msg_3162_, v___y_3164_, v___y_3165_, v___y_3166_, v___y_3167_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1___boxed(lean_object* v_00_u03b1_3171_, lean_object* v_msg_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_){
_start:
{
lean_object* v_res_3179_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__1(v_00_u03b1_3171_, v_msg_3172_, v___y_3173_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_);
v_res_3179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3179_, 0, _res.v0);
}
lean_dec(v___y_3177_);
lean_dec_ref(v___y_3176_);
lean_dec(v___y_3175_);
lean_dec_ref(v___y_3174_);
lean_dec(v___y_3173_);
return v_res_3179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3(lean_object* v_00_u03b1_3180_, lean_object* v_name_3181_, lean_object* v_type_3182_, lean_object* v_val_3183_, lean_object* v_k_3184_, uint8_t v_nondep_3185_, uint8_t v_kind_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3___redArg(v_name_3181_, v_type_3182_, v_val_3183_, v_k_3184_, v_nondep_3185_, v_kind_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3___boxed(lean_object* v_00_u03b1_3195_, lean_object* v_name_3196_, lean_object* v_type_3197_, lean_object* v_val_3198_, lean_object* v_k_3199_, lean_object* v_nondep_3200_, lean_object* v_kind_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_){
_start:
{
uint8_t v_nondep_boxed_3208_; uint8_t v_kind_boxed_3209_; lean_object* v_res_3210_; 
v_nondep_boxed_3208_ = lean_unbox(v_nondep_3200_);
v_kind_boxed_3209_ = lean_unbox(v_kind_3201_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Meta_mapLetDecl___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__3_spec__3(v_00_u03b1_3195_, v_name_3196_, v_type_3197_, v_val_3198_, v_k_3199_, v_nondep_boxed_3208_, v_kind_boxed_3209_, v___y_3202_, v___y_3203_, v___y_3204_, v___y_3205_, v___y_3206_);
v_res_3210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3210_, 0, _res.v0);
}
lean_dec(v___y_3206_);
lean_dec_ref(v___y_3205_);
lean_dec(v___y_3204_);
lean_dec_ref(v___y_3203_);
lean_dec(v___y_3202_);
return v_res_3210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7(lean_object* v_declName_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_){
_start:
{
return l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7___redArg(v_declName_3211_, v___y_3216_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7___boxed(lean_object* v_declName_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_){
_start:
{
lean_object* v_res_3227_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__7(v_declName_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_);
v_res_3227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3227_, 0, _res.v0);
}
lean_dec(v___y_3225_);
lean_dec_ref(v___y_3224_);
lean_dec(v___y_3223_);
lean_dec_ref(v___y_3222_);
lean_dec(v___y_3221_);
return v_res_3227_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7(lean_object* v_cls_3228_, lean_object* v_msg_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7___redArg(v_cls_3228_, v_msg_3229_, v___y_3231_, v___y_3232_, v___y_3233_, v___y_3234_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7___boxed(lean_object* v_cls_3238_, lean_object* v_msg_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_){
_start:
{
lean_object* v_res_3246_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__7(v_cls_3238_, v_msg_3239_, v___y_3240_, v___y_3241_, v___y_3242_, v___y_3243_, v___y_3244_);
v_res_3246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3246_, 0, _res.v0);
}
lean_dec(v___y_3244_);
lean_dec_ref(v___y_3243_);
lean_dec(v___y_3242_);
lean_dec_ref(v___y_3241_);
lean_dec(v___y_3240_);
return v_res_3246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7(lean_object* v_00_u03b1_3247_, lean_object* v_constName_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7___redArg(v_constName_3248_, v___y_3249_, v___y_3250_, v___y_3251_, v___y_3252_, v___y_3253_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7___boxed(lean_object* v_00_u03b1_3257_, lean_object* v_constName_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_){
_start:
{
lean_object* v_res_3265_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7(v_00_u03b1_3257_, v_constName_3258_, v___y_3259_, v___y_3260_, v___y_3261_, v___y_3262_, v___y_3263_);
v_res_3265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3265_, 0, _res.v0);
}
lean_dec(v___y_3263_);
lean_dec_ref(v___y_3262_);
lean_dec(v___y_3261_);
lean_dec_ref(v___y_3260_);
lean_dec(v___y_3259_);
return v_res_3265_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14(lean_object* v_00_u03b1_3266_, lean_object* v_ref_3267_, lean_object* v_constName_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___redArg(v_ref_3267_, v_constName_3268_, v___y_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14___boxed(lean_object* v_00_u03b1_3277_, lean_object* v_ref_3278_, lean_object* v_constName_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_){
_start:
{
lean_object* v_res_3286_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14(v_00_u03b1_3277_, v_ref_3278_, v_constName_3279_, v___y_3280_, v___y_3281_, v___y_3282_, v___y_3283_, v___y_3284_);
v_res_3286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3286_, 0, _res.v0);
}
lean_dec(v___y_3284_);
lean_dec_ref(v___y_3283_);
lean_dec(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec(v_ref_3278_);
return v_res_3286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16(lean_object* v_00_u03b1_3287_, lean_object* v_ref_3288_, lean_object* v_msg_3289_, lean_object* v_declHint_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16___redArg(v_ref_3288_, v_msg_3289_, v_declHint_3290_, v___y_3291_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16___boxed(lean_object* v_00_u03b1_3299_, lean_object* v_ref_3300_, lean_object* v_msg_3301_, lean_object* v_declHint_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_){
_start:
{
lean_object* v_res_3309_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16(v_00_u03b1_3299_, v_ref_3300_, v_msg_3301_, v_declHint_3302_, v___y_3303_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_);
v_res_3309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3309_, 0, _res.v0);
}
lean_dec(v___y_3307_);
lean_dec_ref(v___y_3306_);
lean_dec(v___y_3305_);
lean_dec_ref(v___y_3304_);
lean_dec(v___y_3303_);
lean_dec(v_ref_3300_);
return v_res_3309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18(lean_object* v_msg_3310_, lean_object* v_declHint_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___redArg(v_msg_3310_, v_declHint_3311_, v___y_3316_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18___boxed(lean_object* v_msg_3320_, lean_object* v_declHint_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_){
_start:
{
lean_object* v_res_3328_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__17_spec__18(v_msg_3320_, v_declHint_3321_, v___y_3322_, v___y_3323_, v___y_3324_, v___y_3325_, v___y_3326_);
v_res_3328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3328_, 0, _res.v0);
}
lean_dec(v___y_3326_);
lean_dec_ref(v___y_3325_);
lean_dec(v___y_3324_);
lean_dec_ref(v___y_3323_);
lean_dec(v___y_3322_);
return v_res_3328_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18(lean_object* v_00_u03b1_3329_, lean_object* v_ref_3330_, lean_object* v_msg_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18___redArg(v_ref_3330_, v_msg_3331_, v___y_3332_, v___y_3333_, v___y_3334_, v___y_3335_, v___y_3336_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18___boxed(lean_object* v_00_u03b1_3340_, lean_object* v_ref_3341_, lean_object* v_msg_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_){
_start:
{
lean_object* v_res_3349_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_matchMatcherApp_x3f___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop_spec__4_spec__5_spec__7_spec__14_spec__16_spec__18(v_00_u03b1_3340_, v_ref_3341_, v_msg_3342_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_);
v_res_3349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3349_, 0, _res.v0);
}
lean_dec(v___y_3347_);
lean_dec_ref(v___y_3346_);
lean_dec(v___y_3345_);
lean_dec_ref(v___y_3344_);
lean_dec(v___y_3343_);
lean_dec(v_ref_3341_);
return v_res_3349_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___lam__0(lean_object* v_recFnNames_3350_, lean_object* v_e_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_){
_start:
{
lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v_fst_3360_; lean_object* v_snd_3361_; lean_object* v___x_3362_; uint8_t v_tag_3363_; 
v___x_3358_ = lean_st_ref_take(v___y_3352_);
v___x_3359_ = l_Lean_HasConstCache_containsUnsafe(v_recFnNames_3350_, v_e_3351_, v___x_3358_);
v_fst_3360_ = lean_ctor_get(v___x_3359_, 0);
lean_inc(v_fst_3360_);
v_snd_3361_ = lean_ctor_get(v___x_3359_, 1);
lean_inc(v_snd_3361_);
lean_dec_ref(v___x_3359_);
v___x_3362_ = lean_st_ref_put(v___y_3352_, v_snd_3361_);
v_tag_3363_ = 0;
struct lean_results_1 _res = {v_fst_3360_, v_tag_3363_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___lam__0___boxed(lean_object* v_recFnNames_3364_, lean_object* v_e_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_){
_start:
{
lean_object* v_res_3372_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___lam__0(v_recFnNames_3364_, v_e_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_, v___y_3370_);
v_res_3372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3372_, 0, _res.v0);
}
lean_dec(v___y_3370_);
lean_dec_ref(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec_ref(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec_ref(v_recFnNames_3364_);
return v_res_3372_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_spec__0(size_t v_sz_3373_, size_t v_i_3374_, lean_object* v_bs_3375_){
_start:
{
uint8_t v___x_3376_; 
v___x_3376_ = lean_usize_dec_lt(v_i_3374_, v_sz_3373_);
if (v___x_3376_ == 0)
{
return v_bs_3375_;
}
else
{
lean_object* v_v_3377_; lean_object* v_fnName_3378_; lean_object* v___x_3379_; lean_object* v_bs_x27_3380_; size_t v___x_3381_; size_t v___x_3382_; lean_object* v___x_3383_; 
v_v_3377_ = lean_array_uget_borrowed(v_bs_3375_, v_i_3374_);
v_fnName_3378_ = lean_ctor_get(v_v_3377_, 0);
lean_inc(v_fnName_3378_);
v___x_3379_ = lean_unsigned_to_nat(0u);
v_bs_x27_3380_ = lean_array_uset(v_bs_3375_, v_i_3374_, v___x_3379_);
v___x_3381_ = ((size_t)1ULL);
v___x_3382_ = lean_usize_add(v_i_3374_, v___x_3381_);
v___x_3383_ = lean_array_uset(v_bs_x27_3380_, v_i_3374_, v_fnName_3378_);
v_i_3374_ = v___x_3382_;
v_bs_3375_ = v___x_3383_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_spec__0___boxed(lean_object* v_sz_3385_, lean_object* v_i_3386_, lean_object* v_bs_3387_){
_start:
{
size_t v_sz_boxed_3388_; size_t v_i_boxed_3389_; lean_object* v_res_3390_; 
v_sz_boxed_3388_ = lean_unbox_usize(v_sz_3385_);
lean_dec(v_sz_3385_);
v_i_boxed_3389_ = lean_unbox_usize(v_i_3386_);
lean_dec(v_i_3386_);
v_res_3390_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_spec__0(v_sz_boxed_3388_, v_i_boxed_3389_, v_bs_3387_);
return v_res_3390_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__0(void){
_start:
{
lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; 
v___x_3391_ = lean_box(0);
v___x_3392_ = lean_unsigned_to_nat(16u);
v___x_3393_ = lean_mk_array(v___x_3392_, v___x_3391_);
return v___x_3393_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__1(void){
_start:
{
lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; 
v___x_3394_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__0, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__0);
v___x_3395_ = lean_unsigned_to_nat(0u);
v___x_3396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3396_, 0, v___x_3395_);
lean_ctor_set(v___x_3396_, 1, v___x_3394_);
return v___x_3396_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps(lean_object* v_recArgInfos_3397_, lean_object* v_positions_3398_, lean_object* v_below_3399_, lean_object* v_e_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_){
_start:
{
size_t v_sz_3406_; size_t v___x_3407_; lean_object* v_recFnNames_3408_; lean_object* v_containsRecFn_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___y_3412_; uint8_t v___y_3413_; 
v_sz_3406_ = lean_array_size(v_recArgInfos_3397_);
v___x_3407_ = ((size_t)0ULL);
lean_inc_ref(v_recArgInfos_3397_);
v_recFnNames_3408_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_spec__0(v_sz_3406_, v___x_3407_, v_recArgInfos_3397_);
lean_inc_ref(v_recFnNames_3408_);
v_containsRecFn_3409_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___lam__0___boxed), 8, 1);
lean_closure_set(v_containsRecFn_3409_, 0, v_recFnNames_3408_);
v___x_3410_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___closed__1);
v___x_3411_ = lean_st_mk_ref(v___x_3410_);
lean_inc_ref(v_a_3403_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps_loop(v_recArgInfos_3397_, v_positions_3398_, v_recFnNames_3408_, v_containsRecFn_3409_, v_below_3399_, v_e_3400_, v___x_3411_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_);
v___y_3412_ = _res.v0;
v___y_3413_ = _res.v1;
}
if (v___y_3413_ == 0)
{
lean_object* v___x_3414_; uint8_t v_tag_3415_; 
v___x_3414_ = lean_st_ref_get(v___x_3411_);
lean_dec(v___x_3411_);
lean_dec(v___x_3414_);
v_tag_3415_ = 0;
struct lean_results_1 _res = {v___y_3412_, v_tag_3415_};
return _res;
}
else
{
lean_dec(v___x_3411_);
struct lean_results_1 _res = {v___y_3412_, v___y_3413_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps___boxed(lean_object* v_recArgInfos_3416_, lean_object* v_positions_3417_, lean_object* v_below_3418_, lean_object* v_e_3419_, lean_object* v_a_3420_, lean_object* v_a_3421_, lean_object* v_a_3422_, lean_object* v_a_3423_, lean_object* v_a_3424_){
_start:
{
lean_object* v_res_3425_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps(v_recArgInfos_3416_, v_positions_3417_, v_below_3418_, v_e_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_);
v_res_3425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3425_, 0, _res.v0);
}
lean_dec(v_a_3423_);
lean_dec_ref(v_a_3422_);
lean_dec(v_a_3421_);
lean_dec_ref(v_a_3420_);
return v_res_3425_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___redArg(lean_object* v_e_3426_, lean_object* v_k_3427_, uint8_t v_cleanupAnnotations_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_){
_start:
{
lean_object* v___f_3434_; uint8_t v___x_3435_; uint8_t v___x_3436_; lean_object* v___x_3437_; lean_object* v___y_3438_; uint8_t v___y_3439_; 
v___f_3434_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_3434_, 0, v_k_3427_);
v___x_3435_ = 1;
v___x_3436_ = 0;
v___x_3437_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_3426_, v___x_3435_, v___x_3436_, v___x_3435_, v___x_3436_, v___x_3437_, v___f_3434_, v_cleanupAnnotations_3428_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_);
v___y_3438_ = _res.v0;
v___y_3439_ = _res.v1;
}
if (v___y_3439_ == 0)
{
uint8_t v_tag_3440_; 
v_tag_3440_ = 0;
struct lean_results_1 _res = {v___y_3438_, v_tag_3440_};
return _res;
}
else
{
uint8_t v_tag_3441_; 
v_tag_3441_ = 1;
struct lean_results_1 _res = {v___y_3438_, v_tag_3441_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___redArg___boxed(lean_object* v_e_3442_, lean_object* v_k_3443_, lean_object* v_cleanupAnnotations_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3450_; lean_object* v_res_3451_; 
v_cleanupAnnotations_boxed_3450_ = lean_unbox(v_cleanupAnnotations_3444_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___redArg(v_e_3442_, v_k_3443_, v_cleanupAnnotations_boxed_3450_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_);
v_res_3451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3451_, 0, _res.v0);
}
lean_dec(v___y_3448_);
lean_dec_ref(v___y_3447_);
lean_dec(v___y_3446_);
lean_dec_ref(v___y_3445_);
return v_res_3451_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0(lean_object* v_00_u03b1_3452_, lean_object* v_e_3453_, lean_object* v_k_3454_, uint8_t v_cleanupAnnotations_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___redArg(v_e_3453_, v_k_3454_, v_cleanupAnnotations_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___boxed(lean_object* v_00_u03b1_3463_, lean_object* v_e_3464_, lean_object* v_k_3465_, lean_object* v_cleanupAnnotations_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3472_; lean_object* v_res_3473_; 
v_cleanupAnnotations_boxed_3472_ = lean_unbox(v_cleanupAnnotations_3466_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0(v_00_u03b1_3463_, v_e_3464_, v_k_3465_, v_cleanupAnnotations_boxed_3472_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_);
v_res_3473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3473_, 0, _res.v0);
}
lean_dec(v___y_3470_);
lean_dec_ref(v___y_3469_);
lean_dec(v___y_3468_);
lean_dec_ref(v___y_3467_);
return v_res_3473_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnMotive___lam__0(lean_object* v_type_3474_, lean_object* v_recArgInfo_3475_, lean_object* v_xs_3476_, lean_object* v___value_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_){
_start:
{
lean_object* v___y_3483_; uint8_t v___y_3484_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_type_3474_, v_xs_3476_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_);
v___y_3483_ = _res.v0;
v___y_3484_ = _res.v1;
}
if (v___y_3484_ == 0)
{
lean_object* v___x_3485_; lean_object* v_fst_3486_; lean_object* v_snd_3487_; uint8_t v___x_3488_; uint8_t v___x_3489_; uint8_t v___x_3490_; lean_object* v___y_3491_; uint8_t v___y_3492_; 
v___x_3485_ = l_Lean_Elab_Structural_RecArgInfo_pickIndicesMajor(v_recArgInfo_3475_, v_xs_3476_);
v_fst_3486_ = lean_ctor_get(v___x_3485_, 0);
lean_inc(v_fst_3486_);
v_snd_3487_ = lean_ctor_get(v___x_3485_, 1);
lean_inc(v_snd_3487_);
lean_dec_ref(v___x_3485_);
v___x_3488_ = 0;
v___x_3489_ = 1;
v___x_3490_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_snd_3487_, v___y_3483_, v___x_3488_, v___x_3489_, v___x_3489_, v___x_3490_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_);
v___y_3491_ = _res.v0;
v___y_3492_ = _res.v1;
}
lean_dec(v_snd_3487_);
if (v___y_3492_ == 0)
{
lean_object* v___y_3493_; uint8_t v___y_3494_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fst_3486_, v___y_3491_, v___x_3488_, v___x_3489_, v___x_3488_, v___x_3489_, v___x_3490_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_);
v___y_3493_ = _res.v0;
v___y_3494_ = _res.v1;
}
lean_dec(v_fst_3486_);
struct lean_results_1 _res = {v___y_3493_, v___y_3494_};
return _res;
}
else
{
lean_dec(v_fst_3486_);
struct lean_results_1 _res = {v___y_3491_, v___y_3492_};
return _res;
}
}
else
{
lean_dec_ref(v_xs_3476_);
lean_dec_ref(v_recArgInfo_3475_);
struct lean_results_1 _res = {v___y_3483_, v___y_3484_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnMotive___lam__0___boxed(lean_object* v_type_3495_, lean_object* v_recArgInfo_3496_, lean_object* v_xs_3497_, lean_object* v___value_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_){
_start:
{
lean_object* v_res_3504_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnMotive___lam__0(v_type_3495_, v_recArgInfo_3496_, v_xs_3497_, v___value_3498_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_);
v_res_3504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3504_, 0, _res.v0);
}
lean_dec(v___y_3502_);
lean_dec_ref(v___y_3501_);
lean_dec(v___y_3500_);
lean_dec_ref(v___y_3499_);
lean_dec_ref(v___value_3498_);
return v_res_3504_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnMotive(lean_object* v_recArgInfo_3505_, lean_object* v_value_3506_, lean_object* v_type_3507_, lean_object* v_a_3508_, lean_object* v_a_3509_, lean_object* v_a_3510_, lean_object* v_a_3511_){
_start:
{
lean_object* v___f_3513_; uint8_t v___x_3514_; 
v___f_3513_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_mkBRecOnMotive___lam__0___boxed), 9, 2);
lean_closure_set(v___f_3513_, 0, v_type_3507_);
lean_closure_set(v___f_3513_, 1, v_recArgInfo_3505_);
v___x_3514_ = 0;
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___redArg(v_value_3506_, v___f_3513_, v___x_3514_, v_a_3508_, v_a_3509_, v_a_3510_, v_a_3511_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnMotive___boxed(lean_object* v_recArgInfo_3517_, lean_object* v_value_3518_, lean_object* v_type_3519_, lean_object* v_a_3520_, lean_object* v_a_3521_, lean_object* v_a_3522_, lean_object* v_a_3523_, lean_object* v_a_3524_){
_start:
{
lean_object* v_res_3525_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnMotive(v_recArgInfo_3517_, v_value_3518_, v_type_3519_, v_a_3520_, v_a_3521_, v_a_3522_, v_a_3523_);
v_res_3525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3525_, 0, _res.v0);
}
lean_dec(v_a_3523_);
lean_dec_ref(v_a_3522_);
lean_dec(v_a_3521_);
lean_dec_ref(v_a_3520_);
return v_res_3525_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnF___lam__0(lean_object* v_recArgInfos_3526_, lean_object* v_positions_3527_, lean_object* v_value_3528_, lean_object* v_fst_3529_, lean_object* v_snd_3530_, lean_object* v_below_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_){
_start:
{
lean_object* v___y_3537_; uint8_t v___y_3538_; 
lean_inc_ref(v_below_3531_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_replaceRecApps(v_recArgInfos_3526_, v_positions_3527_, v_below_3531_, v_value_3528_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_);
v___y_3537_ = _res.v0;
v___y_3538_ = _res.v1;
}
if (v___y_3538_ == 0)
{
lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; uint8_t v___x_3544_; uint8_t v___x_3545_; uint8_t v___x_3546_; lean_object* v___y_3547_; uint8_t v___y_3548_; 
v___x_3539_ = lean_unsigned_to_nat(1u);
v___x_3540_ = lean_mk_empty_array_with_capacity(v___x_3539_);
v___x_3541_ = lean_array_push(v___x_3540_, v_below_3531_);
v___x_3542_ = l_Array_append___redArg(v_fst_3529_, v___x_3541_);
lean_dec_ref(v___x_3541_);
v___x_3543_ = l_Array_append___redArg(v___x_3542_, v_snd_3530_);
v___x_3544_ = 0;
v___x_3545_ = 1;
v___x_3546_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3543_, v___y_3537_, v___x_3544_, v___x_3545_, v___x_3544_, v___x_3545_, v___x_3546_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_);
v___y_3547_ = _res.v0;
v___y_3548_ = _res.v1;
}
lean_dec_ref(v___x_3543_);
struct lean_results_1 _res = {v___y_3547_, v___y_3548_};
return _res;
}
else
{
lean_dec_ref(v_below_3531_);
lean_dec_ref(v_fst_3529_);
struct lean_results_1 _res = {v___y_3537_, v___y_3538_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnF___lam__0___boxed(lean_object* v_recArgInfos_3549_, lean_object* v_positions_3550_, lean_object* v_value_3551_, lean_object* v_fst_3552_, lean_object* v_snd_3553_, lean_object* v_below_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_){
_start:
{
lean_object* v_res_3560_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnF___lam__0(v_recArgInfos_3549_, v_positions_3550_, v_value_3551_, v_fst_3552_, v_snd_3553_, v_below_3554_, v___y_3555_, v___y_3556_, v___y_3557_, v___y_3558_);
v_res_3560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3560_, 0, _res.v0);
}
lean_dec(v___y_3558_);
lean_dec_ref(v___y_3557_);
lean_dec(v___y_3556_);
lean_dec_ref(v___y_3555_);
lean_dec_ref(v_snd_3553_);
return v_res_3560_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_mkBRecOnF___lam__1___closed__1(void){
_start:
{
lean_object* v___x_3562_; lean_object* v___x_3563_; 
v___x_3562_ = ((lean_object*)(l_Lean_Elab_Structural_mkBRecOnF___lam__1___closed__0));
v___x_3563_ = l_Lean_stringToMessageData(v___x_3562_);
return v___x_3563_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnF___lam__1(lean_object* v_recArgInfo_3564_, lean_object* v_recArgInfos_3565_, lean_object* v_positions_3566_, lean_object* v_FType_3567_, lean_object* v_xs_3568_, lean_object* v_value_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_){
_start:
{
lean_object* v___x_3575_; lean_object* v_fst_3576_; lean_object* v_snd_3577_; lean_object* v___x_3579_; uint8_t v_isShared_3580_; uint8_t v_isSharedCheck_3598_; 
v___x_3575_ = l_Lean_Elab_Structural_RecArgInfo_pickIndicesMajor(v_recArgInfo_3564_, v_xs_3568_);
v_fst_3576_ = lean_ctor_get(v___x_3575_, 0);
v_snd_3577_ = lean_ctor_get(v___x_3575_, 1);
v_isSharedCheck_3598_ = !lean_is_exclusive(v___x_3575_);
if (v_isSharedCheck_3598_ == 0)
{
v___x_3579_ = v___x_3575_;
v_isShared_3580_ = v_isSharedCheck_3598_;
goto v_resetjp_3578_;
}
else
{
lean_inc(v_snd_3577_);
lean_inc(v_fst_3576_);
lean_dec(v___x_3575_);
v___x_3579_ = lean_box(0);
v_isShared_3580_ = v_isSharedCheck_3598_;
goto v_resetjp_3578_;
}
v_resetjp_3578_:
{
lean_object* v___f_3581_; lean_object* v___y_3582_; uint8_t v___y_3583_; 
lean_inc(v_fst_3576_);
v___f_3581_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_mkBRecOnF___lam__0___boxed), 11, 5);
lean_closure_set(v___f_3581_, 0, v_recArgInfos_3565_);
lean_closure_set(v___f_3581_, 1, v_positions_3566_);
lean_closure_set(v___f_3581_, 2, v_value_3569_);
lean_closure_set(v___f_3581_, 3, v_fst_3576_);
lean_closure_set(v___f_3581_, 4, v_snd_3577_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_FType_3567_, v_fst_3576_, v___y_3570_, v___y_3571_, v___y_3572_, v___y_3573_);
v___y_3582_ = _res.v0;
v___y_3583_ = _res.v1;
}
lean_dec(v_fst_3576_);
if (v___y_3583_ == 0)
{
lean_object* v___y_3584_; uint8_t v___y_3585_; 
lean_inc(v___y_3582_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v___y_3582_, v___y_3570_, v___y_3571_, v___y_3572_, v___y_3573_);
v___y_3584_ = _res.v0;
v___y_3585_ = _res.v1;
}
if (v___y_3585_ == 0)
{
if (lean_obj_tag(v___y_3584_) == 7)
{
lean_object* v_binderName_3586_; lean_object* v_binderType_3587_; uint8_t v_binderInfo_3588_; 
lean_dec(v___y_3582_);
lean_del_object(v___x_3579_);
v_binderName_3586_ = lean_ctor_get(v___y_3584_, 0);
lean_inc(v_binderName_3586_);
v_binderType_3587_ = lean_ctor_get(v___y_3584_, 1);
lean_inc_ref(v_binderType_3587_);
v_binderInfo_3588_ = lean_ctor_get_uint8(v___y_3584_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___y_3584_, 3);
return l_Lean_Meta_withLocalDeclNoLocalInstanceUpdate___redArg(v_binderName_3586_, v_binderInfo_3588_, v_binderType_3587_, v___f_3581_, v___y_3570_, v___y_3571_, v___y_3572_, v___y_3573_);
}
else
{
lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3594_; 
lean_dec(v___y_3584_);
lean_dec_ref(v___f_3581_);
v___x_3591_ = lean_obj_once(&l_Lean_Elab_Structural_mkBRecOnF___lam__1___closed__1, &l_Lean_Elab_Structural_mkBRecOnF___lam__1___closed__1_once, _init_l_Lean_Elab_Structural_mkBRecOnF___lam__1___closed__1);
v___x_3592_ = l_Lean_indentExpr(v___y_3582_);
if (v_isShared_3580_ == 0)
{
lean_ctor_set_tag(v___x_3579_, 8);
lean_ctor_set(v___x_3579_, 1, v___x_3592_);
lean_ctor_set(v___x_3579_, 0, v___x_3591_);
v___x_3594_ = v___x_3579_;
goto v_reusejp_3593_;
}
else
{
lean_object* v_reuseFailAlloc_3597_; 
v_reuseFailAlloc_3597_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3597_, 0, v___x_3591_);
lean_ctor_set(v_reuseFailAlloc_3597_, 1, v___x_3592_);
v___x_3594_ = v_reuseFailAlloc_3597_;
goto v_reusejp_3593_;
}
v_reusejp_3593_:
{
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0___redArg(v___x_3594_, v___y_3570_, v___y_3571_, v___y_3572_, v___y_3573_);
}
}
}
else
{
lean_dec(v___y_3582_);
lean_dec_ref(v___f_3581_);
lean_del_object(v___x_3579_);
struct lean_results_1 _res = {v___y_3584_, v___y_3585_};
return _res;
}
}
else
{
lean_dec_ref(v___f_3581_);
lean_del_object(v___x_3579_);
struct lean_results_1 _res = {v___y_3582_, v___y_3583_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnF___lam__1___boxed(lean_object* v_recArgInfo_3599_, lean_object* v_recArgInfos_3600_, lean_object* v_positions_3601_, lean_object* v_FType_3602_, lean_object* v_xs_3603_, lean_object* v_value_3604_, lean_object* v___y_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_){
_start:
{
lean_object* v_res_3610_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnF___lam__1(v_recArgInfo_3599_, v_recArgInfos_3600_, v_positions_3601_, v_FType_3602_, v_xs_3603_, v_value_3604_, v___y_3605_, v___y_3606_, v___y_3607_, v___y_3608_);
v_res_3610_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3610_, 0, _res.v0);
}
lean_dec(v___y_3608_);
lean_dec_ref(v___y_3607_);
lean_dec(v___y_3606_);
lean_dec_ref(v___y_3605_);
return v_res_3610_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnF(lean_object* v_recArgInfos_3611_, lean_object* v_positions_3612_, lean_object* v_recArgInfo_3613_, lean_object* v_value_3614_, lean_object* v_FType_3615_, lean_object* v_a_3616_, lean_object* v_a_3617_, lean_object* v_a_3618_, lean_object* v_a_3619_){
_start:
{
lean_object* v___f_3621_; uint8_t v___x_3622_; 
v___f_3621_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_mkBRecOnF___lam__1___boxed), 11, 4);
lean_closure_set(v___f_3621_, 0, v_recArgInfo_3613_);
lean_closure_set(v___f_3621_, 1, v_recArgInfos_3611_);
lean_closure_set(v___f_3621_, 2, v_positions_3612_);
lean_closure_set(v___f_3621_, 3, v_FType_3615_);
v___x_3622_ = 0;
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___redArg(v_value_3614_, v___f_3621_, v___x_3622_, v_a_3616_, v_a_3617_, v_a_3618_, v_a_3619_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnF___boxed(lean_object* v_recArgInfos_3625_, lean_object* v_positions_3626_, lean_object* v_recArgInfo_3627_, lean_object* v_value_3628_, lean_object* v_FType_3629_, lean_object* v_a_3630_, lean_object* v_a_3631_, lean_object* v_a_3632_, lean_object* v_a_3633_, lean_object* v_a_3634_){
_start:
{
lean_object* v_res_3635_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnF(v_recArgInfos_3625_, v_positions_3626_, v_recArgInfo_3627_, v_value_3628_, v_FType_3629_, v_a_3630_, v_a_3631_, v_a_3632_, v_a_3633_);
v_res_3635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3635_, 0, _res.v0);
}
lean_dec(v_a_3633_);
lean_dec_ref(v_a_3632_);
lean_dec(v_a_3631_);
lean_dec_ref(v_a_3630_);
return v_res_3635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___lam__0(lean_object* v_toIndGroupInfo_3636_, lean_object* v_params_3637_, uint8_t v_isIndPred_3638_, lean_object* v_brecOnUniv_3639_, lean_object* v_levels_3640_, lean_object* v_idx_3641_){
_start:
{
lean_object* v_n_3642_; lean_object* v___y_3644_; 
v_n_3642_ = l_Lean_Elab_Structural_IndGroupInfo_brecOnName(v_toIndGroupInfo_3636_, v_idx_3641_);
if (v_isIndPred_3638_ == 0)
{
lean_object* v___x_3647_; 
v___x_3647_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3647_, 0, v_brecOnUniv_3639_);
lean_ctor_set(v___x_3647_, 1, v_levels_3640_);
v___y_3644_ = v___x_3647_;
goto v___jp_3643_;
}
else
{
lean_dec(v_brecOnUniv_3639_);
v___y_3644_ = v_levels_3640_;
goto v___jp_3643_;
}
v___jp_3643_:
{
lean_object* v___x_3645_; lean_object* v___x_3646_; 
v___x_3645_ = l_Lean_Expr_const___override(v_n_3642_, v___y_3644_);
v___x_3646_ = l_Lean_mkAppN(v___x_3645_, v_params_3637_);
return v___x_3646_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___lam__0___boxed(lean_object* v_toIndGroupInfo_3648_, lean_object* v_params_3649_, lean_object* v_isIndPred_3650_, lean_object* v_brecOnUniv_3651_, lean_object* v_levels_3652_, lean_object* v_idx_3653_){
_start:
{
uint8_t v_isIndPred_boxed_3654_; lean_object* v_res_3655_; 
v_isIndPred_boxed_3654_ = lean_unbox(v_isIndPred_3650_);
v_res_3655_ = l_Lean_Elab_Structural_mkBRecOnConst___lam__0(v_toIndGroupInfo_3648_, v_params_3649_, v_isIndPred_boxed_3654_, v_brecOnUniv_3651_, v_levels_3652_, v_idx_3653_);
lean_dec(v_idx_3653_);
lean_dec_ref(v_params_3649_);
lean_dec_ref(v_toIndGroupInfo_3648_);
return v_res_3655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___lam__1(lean_object* v_brecOnCons_3656_, lean_object* v_a_3657_, lean_object* v_n_3658_){
_start:
{
lean_object* v___x_3659_; lean_object* v___x_3660_; 
v___x_3659_ = lean_apply_1(v_brecOnCons_3656_, v_n_3658_);
v___x_3660_ = l_Lean_mkAppN(v___x_3659_, v_a_3657_);
return v___x_3660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___lam__1___boxed(lean_object* v_brecOnCons_3661_, lean_object* v_a_3662_, lean_object* v_n_3663_){
_start:
{
lean_object* v_res_3664_; 
v_res_3664_ = l_Lean_Elab_Structural_mkBRecOnConst___lam__1(v_brecOnCons_3661_, v_a_3662_, v_n_3663_);
lean_dec_ref(v_a_3662_);
return v_res_3664_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnConst___lam__2(lean_object* v_x_3665_, lean_object* v_type_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_){
_start:
{
return l_Lean_Meta_getLevel(v_type_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___lam__2___boxed(lean_object* v_x_3674_, lean_object* v_type_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_){
_start:
{
lean_object* v_res_3681_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnConst___lam__2(v_x_3674_, v_type_3675_, v___y_3676_, v___y_3677_, v___y_3678_, v___y_3679_);
v_res_3681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3681_, 0, _res.v0);
}
lean_dec(v___y_3679_);
lean_dec_ref(v___y_3678_);
lean_dec(v___y_3677_);
lean_dec_ref(v___y_3676_);
lean_dec_ref(v_x_3674_);
return v_res_3681_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__0(lean_object* v_xs_3682_, size_t v_sz_3683_, size_t v_i_3684_, lean_object* v_bs_3685_){
_start:
{
uint8_t v___x_3686_; 
v___x_3686_ = lean_usize_dec_lt(v_i_3684_, v_sz_3683_);
if (v___x_3686_ == 0)
{
return v_bs_3685_;
}
else
{
lean_object* v___x_3687_; lean_object* v_v_3688_; lean_object* v___x_3689_; lean_object* v_bs_x27_3690_; lean_object* v___x_3691_; size_t v___x_3692_; size_t v___x_3693_; lean_object* v___x_3694_; 
v___x_3687_ = l_Lean_instInhabitedExpr;
v_v_3688_ = lean_array_uget(v_bs_3685_, v_i_3684_);
v___x_3689_ = lean_unsigned_to_nat(0u);
v_bs_x27_3690_ = lean_array_uset(v_bs_3685_, v_i_3684_, v___x_3689_);
v___x_3691_ = lean_array_get_borrowed(v___x_3687_, v_xs_3682_, v_v_3688_);
lean_dec(v_v_3688_);
v___x_3692_ = ((size_t)1ULL);
v___x_3693_ = lean_usize_add(v_i_3684_, v___x_3692_);
lean_inc(v___x_3691_);
v___x_3694_ = lean_array_uset(v_bs_x27_3690_, v_i_3684_, v___x_3691_);
v_i_3684_ = v___x_3693_;
v_bs_3685_ = v___x_3694_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__0___boxed(lean_object* v_xs_3696_, lean_object* v_sz_3697_, lean_object* v_i_3698_, lean_object* v_bs_3699_){
_start:
{
size_t v_sz_boxed_3700_; size_t v_i_boxed_3701_; lean_object* v_res_3702_; 
v_sz_boxed_3700_ = lean_unbox_usize(v_sz_3697_);
lean_dec(v_sz_3697_);
v_i_boxed_3701_ = lean_unbox_usize(v_i_3698_);
lean_dec(v_i_3698_);
v_res_3702_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__0(v_xs_3696_, v_sz_boxed_3700_, v_i_boxed_3701_, v_bs_3699_);
lean_dec_ref(v_xs_3696_);
return v_res_3702_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2___redArg(lean_object* v_xs_3703_, lean_object* v_f_3704_, lean_object* v_as_3705_, lean_object* v_bs_3706_, lean_object* v_i_3707_, lean_object* v_cs_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_){
_start:
{
lean_object* v___x_3714_; uint8_t v___x_3715_; 
v___x_3714_ = lean_array_get_size(v_as_3705_);
v___x_3715_ = lean_nat_dec_lt(v_i_3707_, v___x_3714_);
if (v___x_3715_ == 0)
{
uint8_t v_tag_3716_; 
lean_dec(v_i_3707_);
lean_dec_ref(v_f_3704_);
v_tag_3716_ = 0;
struct lean_results_1 _res = {v_cs_3708_, v_tag_3716_};
return _res;
}
else
{
lean_object* v___x_3717_; uint8_t v___x_3718_; 
v___x_3717_ = lean_array_get_size(v_bs_3706_);
v___x_3718_ = lean_nat_dec_lt(v_i_3707_, v___x_3717_);
if (v___x_3718_ == 0)
{
uint8_t v_tag_3719_; 
lean_dec(v_i_3707_);
lean_dec_ref(v_f_3704_);
v_tag_3719_ = 0;
struct lean_results_1 _res = {v_cs_3708_, v_tag_3719_};
return _res;
}
else
{
lean_object* v_a_3720_; lean_object* v_b_3721_; size_t v_sz_3722_; size_t v___x_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; 
v_a_3720_ = lean_array_fget_borrowed(v_as_3705_, v_i_3707_);
v_b_3721_ = lean_array_fget_borrowed(v_bs_3706_, v_i_3707_);
v_sz_3722_ = lean_array_size(v_b_3721_);
v___x_3723_ = ((size_t)0ULL);
lean_inc(v_b_3721_);
v___x_3724_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__0(v_xs_3703_, v_sz_3722_, v___x_3723_, v_b_3721_);
lean_inc_ref(v_f_3704_);
lean_inc(v___y_3712_);
lean_inc_ref(v___y_3711_);
lean_inc(v___y_3710_);
lean_inc_ref(v___y_3709_);
lean_inc(v_a_3720_);
v___x_3725_ = lean_apply_7(v_f_3704_, v_a_3720_, v___x_3724_, v___y_3709_, v___y_3710_, v___y_3711_, v___y_3712_, lean_box(0));
if (lean_ptr_tag(v___x_3725_) == 0)
{
lean_object* v_a_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; 
v_a_3726_ = lean_ctor_get(v___x_3725_, 0);
lean_inc(v_a_3726_);
lean_dec_ref_known(v___x_3725_, 1);
v___x_3727_ = lean_unsigned_to_nat(1u);
v___x_3728_ = lean_nat_add(v_i_3707_, v___x_3727_);
lean_dec(v_i_3707_);
v___x_3729_ = lean_array_push(v_cs_3708_, v_a_3726_);
v_i_3707_ = v___x_3728_;
v_cs_3708_ = v___x_3729_;
goto _start;
}
else
{
lean_object* v_a_3732_; uint8_t v_tag_3733_; 
lean_dec_ref(v_cs_3708_);
lean_dec(v_i_3707_);
lean_dec_ref(v_f_3704_);
v_a_3732_ = lean_ctor_get(v___x_3725_, 0);
lean_inc(v_a_3732_);
lean_dec_ref_known(v___x_3725_, 1);
v_tag_3733_ = 1;
struct lean_results_1 _res = {v_a_3732_, v_tag_3733_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2___redArg___boxed(lean_object* v_xs_3734_, lean_object* v_f_3735_, lean_object* v_as_3736_, lean_object* v_bs_3737_, lean_object* v_i_3738_, lean_object* v_cs_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_){
_start:
{
lean_object* v_res_3745_; 
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2___redArg(v_xs_3734_, v_f_3735_, v_as_3736_, v_bs_3737_, v_i_3738_, v_cs_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_);
v_res_3745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3745_, 0, _res.v0);
}
lean_dec(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec(v___y_3741_);
lean_dec_ref(v___y_3740_);
lean_dec_ref(v_bs_3737_);
lean_dec_ref(v_as_3736_);
lean_dec_ref(v_xs_3734_);
return v_res_3745_;
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_3746_; 
v___x_3746_ = l_Array_instInhabited___redArg();
return v___x_3746_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg(lean_object* v_msg_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_){
_start:
{
lean_object* v___x_3753_; lean_object* v_toApplicative_3754_; lean_object* v_toFunctor_3755_; lean_object* v_toSeq_3756_; lean_object* v_toSeqLeft_3757_; lean_object* v_toSeqRight_3758_; lean_object* v___f_3759_; lean_object* v___f_3760_; lean_object* v___f_3761_; lean_object* v___f_3762_; lean_object* v___x_3763_; lean_object* v___f_3764_; lean_object* v___f_3765_; lean_object* v___f_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v_toApplicative_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3801_; 
v___x_3753_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1, &l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__1);
v_toApplicative_3754_ = lean_ctor_get(v___x_3753_, 0);
v_toFunctor_3755_ = lean_ctor_get(v_toApplicative_3754_, 0);
v_toSeq_3756_ = lean_ctor_get(v_toApplicative_3754_, 2);
v_toSeqLeft_3757_ = lean_ctor_get(v_toApplicative_3754_, 3);
v_toSeqRight_3758_ = lean_ctor_get(v_toApplicative_3754_, 4);
v___f_3759_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__2));
v___f_3760_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3755_, 2);
v___f_3761_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3761_, 0, v_toFunctor_3755_);
v___f_3762_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3762_, 0, v_toFunctor_3755_);
v___x_3763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3763_, 0, v___f_3761_);
lean_ctor_set(v___x_3763_, 1, v___f_3762_);
lean_inc(v_toSeqRight_3758_);
v___f_3764_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3764_, 0, v_toSeqRight_3758_);
lean_inc(v_toSeqLeft_3757_);
v___f_3765_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3765_, 0, v_toSeqLeft_3757_);
lean_inc(v_toSeq_3756_);
v___f_3766_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3766_, 0, v_toSeq_3756_);
v___x_3767_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3767_, 0, v___x_3763_);
lean_ctor_set(v___x_3767_, 1, v___f_3759_);
lean_ctor_set(v___x_3767_, 2, v___f_3766_);
lean_ctor_set(v___x_3767_, 3, v___f_3765_);
lean_ctor_set(v___x_3767_, 4, v___f_3764_);
v___x_3768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3768_, 0, v___x_3767_);
lean_ctor_set(v___x_3768_, 1, v___f_3760_);
v___x_3769_ = l_StateRefT_x27_instMonad___redArg(v___x_3768_);
v_toApplicative_3770_ = lean_ctor_get(v___x_3769_, 0);
v_isSharedCheck_3801_ = !lean_is_exclusive(v___x_3769_);
if (v_isSharedCheck_3801_ == 0)
{
lean_object* v_unused_3802_; 
v_unused_3802_ = lean_ctor_get(v___x_3769_, 1);
lean_dec(v_unused_3802_);
v___x_3772_ = v___x_3769_;
v_isShared_3773_ = v_isSharedCheck_3801_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_toApplicative_3770_);
lean_dec(v___x_3769_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3801_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
lean_object* v_toFunctor_3774_; lean_object* v_toSeq_3775_; lean_object* v_toSeqLeft_3776_; lean_object* v_toSeqRight_3777_; lean_object* v___x_3779_; uint8_t v_isShared_3780_; uint8_t v_isSharedCheck_3799_; 
v_toFunctor_3774_ = lean_ctor_get(v_toApplicative_3770_, 0);
v_toSeq_3775_ = lean_ctor_get(v_toApplicative_3770_, 2);
v_toSeqLeft_3776_ = lean_ctor_get(v_toApplicative_3770_, 3);
v_toSeqRight_3777_ = lean_ctor_get(v_toApplicative_3770_, 4);
v_isSharedCheck_3799_ = !lean_is_exclusive(v_toApplicative_3770_);
if (v_isSharedCheck_3799_ == 0)
{
lean_object* v_unused_3800_; 
v_unused_3800_ = lean_ctor_get(v_toApplicative_3770_, 1);
lean_dec(v_unused_3800_);
v___x_3779_ = v_toApplicative_3770_;
v_isShared_3780_ = v_isSharedCheck_3799_;
goto v_resetjp_3778_;
}
else
{
lean_inc(v_toSeqRight_3777_);
lean_inc(v_toSeqLeft_3776_);
lean_inc(v_toSeq_3775_);
lean_inc(v_toFunctor_3774_);
lean_dec(v_toApplicative_3770_);
v___x_3779_ = lean_box(0);
v_isShared_3780_ = v_isSharedCheck_3799_;
goto v_resetjp_3778_;
}
v_resetjp_3778_:
{
lean_object* v___f_3781_; lean_object* v___f_3782_; lean_object* v___f_3783_; lean_object* v___f_3784_; lean_object* v___x_3785_; lean_object* v___f_3786_; lean_object* v___f_3787_; lean_object* v___f_3788_; lean_object* v___x_3790_; 
v___f_3781_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__4));
v___f_3782_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___closed__5));
lean_inc_ref(v_toFunctor_3774_);
v___f_3783_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3783_, 0, v_toFunctor_3774_);
v___f_3784_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3784_, 0, v_toFunctor_3774_);
v___x_3785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3785_, 0, v___f_3783_);
lean_ctor_set(v___x_3785_, 1, v___f_3784_);
v___f_3786_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3786_, 0, v_toSeqRight_3777_);
v___f_3787_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3787_, 0, v_toSeqLeft_3776_);
v___f_3788_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3788_, 0, v_toSeq_3775_);
if (v_isShared_3780_ == 0)
{
lean_ctor_set(v___x_3779_, 4, v___f_3786_);
lean_ctor_set(v___x_3779_, 3, v___f_3787_);
lean_ctor_set(v___x_3779_, 2, v___f_3788_);
lean_ctor_set(v___x_3779_, 1, v___f_3781_);
lean_ctor_set(v___x_3779_, 0, v___x_3785_);
v___x_3790_ = v___x_3779_;
goto v_reusejp_3789_;
}
else
{
lean_object* v_reuseFailAlloc_3798_; 
v_reuseFailAlloc_3798_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3798_, 0, v___x_3785_);
lean_ctor_set(v_reuseFailAlloc_3798_, 1, v___f_3781_);
lean_ctor_set(v_reuseFailAlloc_3798_, 2, v___f_3788_);
lean_ctor_set(v_reuseFailAlloc_3798_, 3, v___f_3787_);
lean_ctor_set(v_reuseFailAlloc_3798_, 4, v___f_3786_);
v___x_3790_ = v_reuseFailAlloc_3798_;
goto v_reusejp_3789_;
}
v_reusejp_3789_:
{
lean_object* v___x_3792_; 
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 1, v___f_3782_);
lean_ctor_set(v___x_3772_, 0, v___x_3790_);
v___x_3792_ = v___x_3772_;
goto v_reusejp_3791_;
}
else
{
lean_object* v_reuseFailAlloc_3797_; 
v_reuseFailAlloc_3797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3797_, 0, v___x_3790_);
lean_ctor_set(v_reuseFailAlloc_3797_, 1, v___f_3782_);
v___x_3792_ = v_reuseFailAlloc_3797_;
goto v_reusejp_3791_;
}
v_reusejp_3791_:
{
lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_578__overap_3795_; lean_object* v___x_3796_; 
v___x_3793_ = lean_obj_once(&l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg___closed__0, &l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg___closed__0_once, _init_l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg___closed__0);
v___x_3794_ = l_instInhabitedOfMonad___redArg(v___x_3792_, v___x_3793_);
v___x_578__overap_3795_ = lean_panic_fn_borrowed(v___x_3794_, v_msg_3747_);
lean_dec(v___x_3794_);
lean_inc(v___y_3751_);
lean_inc_ref(v___y_3750_);
lean_inc(v___y_3749_);
lean_inc_ref(v___y_3748_);
v___x_3796_ = lean_apply_5(v___x_578__overap_3795_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3796_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3796_);
lean_dec_ref(v___x_3796_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg___boxed(lean_object* v_msg_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_, lean_object* v___y_3808_){
_start:
{
lean_object* v_res_3809_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg(v_msg_3803_, v___y_3804_, v___y_3805_, v___y_3806_, v___y_3807_);
v_res_3809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3809_, 0, _res.v0);
}
lean_dec(v___y_3807_);
lean_dec_ref(v___y_3806_);
lean_dec(v___y_3805_);
lean_dec_ref(v___y_3804_);
return v_res_3809_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; 
v___x_3813_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__2));
v___x_3814_ = lean_unsigned_to_nat(2u);
v___x_3815_ = lean_unsigned_to_nat(73u);
v___x_3816_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__1));
v___x_3817_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__0));
v___x_3818_ = l_mkPanicMessageWithDecl(v___x_3817_, v___x_3816_, v___x_3815_, v___x_3814_, v___x_3813_);
return v___x_3818_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; 
v___x_3820_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__4));
v___x_3821_ = lean_unsigned_to_nat(2u);
v___x_3822_ = lean_unsigned_to_nat(74u);
v___x_3823_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__1));
v___x_3824_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__0));
v___x_3825_ = l_mkPanicMessageWithDecl(v___x_3824_, v___x_3823_, v___x_3822_, v___x_3821_, v___x_3820_);
return v___x_3825_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg(lean_object* v_f_3828_, lean_object* v_positions_3829_, lean_object* v_ys_3830_, lean_object* v_xs_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_){
_start:
{
lean_object* v___x_3837_; lean_object* v___x_3838_; uint8_t v___x_3839_; 
v___x_3837_ = lean_array_get_size(v_positions_3829_);
v___x_3838_ = lean_array_get_size(v_ys_3830_);
v___x_3839_ = lean_nat_dec_eq(v___x_3837_, v___x_3838_);
if (v___x_3839_ == 0)
{
lean_object* v___x_3840_; 
lean_dec_ref(v_f_3828_);
v___x_3840_ = lean_obj_once(&l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__3, &l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__3_once, _init_l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__3);
return l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg(v___x_3840_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
}
else
{
lean_object* v___x_3843_; lean_object* v___x_3844_; uint8_t v___x_3845_; 
v___x_3843_ = l_Lean_Elab_Structural_Positions_numIndices(v_positions_3829_);
v___x_3844_ = lean_array_get_size(v_xs_3831_);
v___x_3845_ = lean_nat_dec_eq(v___x_3843_, v___x_3844_);
lean_dec(v___x_3843_);
if (v___x_3845_ == 0)
{
lean_object* v___x_3846_; 
lean_dec_ref(v_f_3828_);
v___x_3846_ = lean_obj_once(&l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__5, &l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__5_once, _init_l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__5);
return l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg(v___x_3846_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
}
else
{
lean_object* v___x_3849_; lean_object* v___x_3850_; 
v___x_3849_ = lean_unsigned_to_nat(0u);
v___x_3850_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___closed__6));
return l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2___redArg(v_xs_3831_, v_f_3828_, v_ys_3830_, v_positions_3829_, v___x_3849_, v___x_3850_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg___boxed(lean_object* v_f_3853_, lean_object* v_positions_3854_, lean_object* v_ys_3855_, lean_object* v_xs_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_){
_start:
{
lean_object* v_res_3862_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg(v_f_3853_, v_positions_3854_, v_ys_3855_, v_xs_3856_, v___y_3857_, v___y_3858_, v___y_3859_, v___y_3860_);
v_res_3862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3862_, 0, _res.v0);
}
lean_dec(v___y_3860_);
lean_dec_ref(v___y_3859_);
lean_dec(v___y_3858_);
lean_dec_ref(v___y_3857_);
lean_dec_ref(v_xs_3856_);
lean_dec_ref(v_ys_3855_);
lean_dec_ref(v_positions_3854_);
return v_res_3862_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_mkBRecOnConst___closed__1(void){
_start:
{
lean_object* v___x_3864_; lean_object* v___x_3865_; 
v___x_3864_ = lean_unsigned_to_nat(0u);
v___x_3865_ = l_Lean_Level_ofNat(v___x_3864_);
return v___x_3865_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnConst(lean_object* v_recArgInfos_3866_, lean_object* v_positions_3867_, lean_object* v_motives_3868_, uint8_t v_isIndPred_3869_, lean_object* v_a_3870_, lean_object* v_a_3871_, lean_object* v_a_3872_, lean_object* v_a_3873_){
_start:
{
lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v_indGroupInst_3878_; lean_object* v_brecOnUniv_3880_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v___y_3883_; lean_object* v___y_3884_; 
v___x_3875_ = l_Lean_Elab_Structural_instInhabitedRecArgInfo_default;
v___x_3876_ = lean_unsigned_to_nat(0u);
v___x_3877_ = lean_array_get_borrowed(v___x_3875_, v_recArgInfos_3866_, v___x_3876_);
v_indGroupInst_3878_ = lean_ctor_get(v___x_3877_, 4);
if (v_isIndPred_3869_ == 0)
{
lean_object* v___f_3901_; lean_object* v___x_3902_; lean_object* v_motive_3903_; lean_object* v___y_3904_; uint8_t v___y_3905_; 
v___f_3901_ = ((lean_object*)(l_Lean_Elab_Structural_mkBRecOnConst___closed__0));
v___x_3902_ = l_Lean_instInhabitedExpr;
v_motive_3903_ = lean_array_get_borrowed(v___x_3902_, v_motives_3868_, v___x_3876_);
lean_inc(v_motive_3903_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___redArg(v_motive_3903_, v___f_3901_, v_isIndPred_3869_, v_a_3870_, v_a_3871_, v_a_3872_, v_a_3873_);
v___y_3904_ = _res.v0;
v___y_3905_ = _res.v1;
}
if (v___y_3905_ == 0)
{
v_brecOnUniv_3880_ = v___y_3904_;
v___y_3881_ = v_a_3870_;
v___y_3882_ = v_a_3871_;
v___y_3883_ = v_a_3872_;
v___y_3884_ = v_a_3873_;
goto v___jp_3879_;
}
else
{
uint8_t v_tag_3906_; 
v_tag_3906_ = 1;
struct lean_results_1 _res = {v___y_3904_, v_tag_3906_};
return _res;
}
}
else
{
lean_object* v___x_3907_; 
v___x_3907_ = lean_obj_once(&l_Lean_Elab_Structural_mkBRecOnConst___closed__1, &l_Lean_Elab_Structural_mkBRecOnConst___closed__1_once, _init_l_Lean_Elab_Structural_mkBRecOnConst___closed__1);
v_brecOnUniv_3880_ = v___x_3907_;
v___y_3881_ = v_a_3870_;
v___y_3882_ = v_a_3871_;
v___y_3883_ = v_a_3872_;
v___y_3884_ = v_a_3873_;
goto v___jp_3879_;
}
v___jp_3879_:
{
lean_object* v_toIndGroupInfo_3885_; lean_object* v_levels_3886_; lean_object* v_params_3887_; lean_object* v___x_3888_; lean_object* v_brecOnCons_3889_; lean_object* v_brecOnAux_3890_; lean_object* v___x_3891_; lean_object* v___y_3892_; uint8_t v___y_3893_; 
v_toIndGroupInfo_3885_ = lean_ctor_get(v_indGroupInst_3878_, 0);
v_levels_3886_ = lean_ctor_get(v_indGroupInst_3878_, 1);
v_params_3887_ = lean_ctor_get(v_indGroupInst_3878_, 2);
v___x_3888_ = lean_box(v_isIndPred_3869_);
lean_inc_n(v_levels_3886_, 2);
lean_inc(v_brecOnUniv_3880_);
lean_inc_ref(v_params_3887_);
lean_inc_ref(v_toIndGroupInfo_3885_);
v_brecOnCons_3889_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_mkBRecOnConst___lam__0___boxed), 6, 5);
lean_closure_set(v_brecOnCons_3889_, 0, v_toIndGroupInfo_3885_);
lean_closure_set(v_brecOnCons_3889_, 1, v_params_3887_);
lean_closure_set(v_brecOnCons_3889_, 2, v___x_3888_);
lean_closure_set(v_brecOnCons_3889_, 3, v_brecOnUniv_3880_);
lean_closure_set(v_brecOnCons_3889_, 4, v_levels_3886_);
v_brecOnAux_3890_ = l_Lean_Elab_Structural_mkBRecOnConst___lam__0(v_toIndGroupInfo_3885_, v_params_3887_, v_isIndPred_3869_, v_brecOnUniv_3880_, v_levels_3886_, v___x_3876_);
v___x_3891_ = l_Lean_Elab_Structural_IndGroupInfo_numMotives(v_toIndGroupInfo_3885_);
{
struct lean_results_1 _res = l_Lean_Meta_inferArgumentTypesN(v___x_3891_, v_brecOnAux_3890_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_);
v___y_3892_ = _res.v0;
v___y_3893_ = _res.v1;
}
if (v___y_3893_ == 0)
{
lean_object* v___x_3894_; lean_object* v___y_3895_; uint8_t v___y_3896_; 
v___x_3894_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_withBelowDict___redArg___lam__5___closed__0));
{
struct lean_results_1 _res = l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg(v___x_3894_, v_positions_3867_, v___y_3892_, v_motives_3868_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_);
v___y_3895_ = _res.v0;
v___y_3896_ = _res.v1;
}
lean_dec(v___y_3892_);
if (v___y_3896_ == 0)
{
lean_object* v___f_3897_; uint8_t v_tag_3898_; 
v___f_3897_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_mkBRecOnConst___lam__1___boxed), 3, 2);
lean_closure_set(v___f_3897_, 0, v_brecOnCons_3889_);
lean_closure_set(v___f_3897_, 1, v___y_3895_);
v_tag_3898_ = 0;
struct lean_results_1 _res = {v___f_3897_, v_tag_3898_};
return _res;
}
else
{
uint8_t v_tag_3899_; 
lean_dec_ref(v_brecOnCons_3889_);
v_tag_3899_ = 1;
struct lean_results_1 _res = {v___y_3895_, v_tag_3899_};
return _res;
}
}
else
{
uint8_t v_tag_3900_; 
lean_dec_ref(v_brecOnCons_3889_);
v_tag_3900_ = 1;
struct lean_results_1 _res = {v___y_3892_, v_tag_3900_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnConst___boxed(lean_object* v_recArgInfos_3908_, lean_object* v_positions_3909_, lean_object* v_motives_3910_, lean_object* v_isIndPred_3911_, lean_object* v_a_3912_, lean_object* v_a_3913_, lean_object* v_a_3914_, lean_object* v_a_3915_, lean_object* v_a_3916_){
_start:
{
uint8_t v_isIndPred_boxed_3917_; lean_object* v_res_3918_; 
v_isIndPred_boxed_3917_ = lean_unbox(v_isIndPred_3911_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnConst(v_recArgInfos_3908_, v_positions_3909_, v_motives_3910_, v_isIndPred_boxed_3917_, v_a_3912_, v_a_3913_, v_a_3914_, v_a_3915_);
v_res_3918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3918_, 0, _res.v0);
}
lean_dec(v_a_3915_);
lean_dec_ref(v_a_3914_);
lean_dec(v_a_3913_);
lean_dec_ref(v_a_3912_);
lean_dec_ref(v_motives_3910_);
lean_dec_ref(v_positions_3909_);
lean_dec_ref(v_recArgInfos_3908_);
return v_res_3918_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1(lean_object* v_00_u03b3_3919_, lean_object* v_msg_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_, lean_object* v___y_3923_, lean_object* v___y_3924_){
_start:
{
return l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___redArg(v_msg_3920_, v___y_3921_, v___y_3922_, v___y_3923_, v___y_3924_);
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1___boxed(lean_object* v_00_u03b3_3928_, lean_object* v_msg_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_){
_start:
{
lean_object* v_res_3935_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__1(v_00_u03b3_3928_, v_msg_3929_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_);
v_res_3935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3935_, 0, _res.v0);
}
lean_dec(v___y_3933_);
lean_dec_ref(v___y_3932_);
lean_dec(v___y_3931_);
lean_dec_ref(v___y_3930_);
return v_res_3935_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0(lean_object* v_00_u03b3_3936_, lean_object* v_00_u03b1_3937_, lean_object* v_f_3938_, lean_object* v_positions_3939_, lean_object* v_ys_3940_, lean_object* v_xs_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_){
_start:
{
return l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___redArg(v_f_3938_, v_positions_3939_, v_ys_3940_, v_xs_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0___boxed(lean_object* v_00_u03b3_3949_, lean_object* v_00_u03b1_3950_, lean_object* v_f_3951_, lean_object* v_positions_3952_, lean_object* v_ys_3953_, lean_object* v_xs_3954_, lean_object* v___y_3955_, lean_object* v___y_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_){
_start:
{
lean_object* v_res_3960_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0(v_00_u03b3_3949_, v_00_u03b1_3950_, v_f_3951_, v_positions_3952_, v_ys_3953_, v_xs_3954_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v_res_3960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3960_, 0, _res.v0);
}
lean_dec(v___y_3958_);
lean_dec_ref(v___y_3957_);
lean_dec(v___y_3956_);
lean_dec_ref(v___y_3955_);
lean_dec_ref(v_xs_3954_);
lean_dec_ref(v_ys_3953_);
lean_dec_ref(v_positions_3952_);
return v_res_3960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2(lean_object* v_00_u03b1_3961_, lean_object* v_00_u03b3_3962_, lean_object* v_xs_3963_, lean_object* v_f_3964_, lean_object* v_as_3965_, lean_object* v_bs_3966_, lean_object* v_i_3967_, lean_object* v_cs_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_){
_start:
{
return l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2___redArg(v_xs_3963_, v_f_3964_, v_as_3965_, v_bs_3966_, v_i_3967_, v_cs_3968_, v___y_3969_, v___y_3970_, v___y_3971_, v___y_3972_);
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3976_, lean_object* v_00_u03b3_3977_, lean_object* v_xs_3978_, lean_object* v_f_3979_, lean_object* v_as_3980_, lean_object* v_bs_3981_, lean_object* v_i_3982_, lean_object* v_cs_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_){
_start:
{
lean_object* v_res_3989_; 
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00Lean_Elab_Structural_mkBRecOnConst_spec__0_spec__2(v_00_u03b1_3976_, v_00_u03b3_3977_, v_xs_3978_, v_f_3979_, v_as_3980_, v_bs_3981_, v_i_3982_, v_cs_3983_, v___y_3984_, v___y_3985_, v___y_3986_, v___y_3987_);
v_res_3989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3989_, 0, _res.v0);
}
lean_dec(v___y_3987_);
lean_dec_ref(v___y_3986_);
lean_dec(v___y_3985_);
lean_dec_ref(v___y_3984_);
lean_dec_ref(v_bs_3981_);
lean_dec_ref(v_as_3980_);
lean_dec_ref(v_xs_3978_);
return v_res_3989_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1___redArg(lean_object* v_type_3990_, lean_object* v_maxFVars_x3f_3991_, lean_object* v_k_3992_, uint8_t v_cleanupAnnotations_3993_, uint8_t v_whnfType_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_){
_start:
{
lean_object* v___f_4000_; lean_object* v___y_4001_; uint8_t v___y_4002_; 
v___f_4000_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_toBelowAux_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_4000_, 0, v_k_3992_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_3990_, v_maxFVars_x3f_3991_, v___f_4000_, v_cleanupAnnotations_3993_, v_whnfType_3994_, v___y_3995_, v___y_3996_, v___y_3997_, v___y_3998_);
v___y_4001_ = _res.v0;
v___y_4002_ = _res.v1;
}
if (v___y_4002_ == 0)
{
uint8_t v_tag_4003_; 
v_tag_4003_ = 0;
struct lean_results_1 _res = {v___y_4001_, v_tag_4003_};
return _res;
}
else
{
uint8_t v_tag_4004_; 
v_tag_4004_ = 1;
struct lean_results_1 _res = {v___y_4001_, v_tag_4004_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1___redArg___boxed(lean_object* v_type_4005_, lean_object* v_maxFVars_x3f_4006_, lean_object* v_k_4007_, lean_object* v_cleanupAnnotations_4008_, lean_object* v_whnfType_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4015_; uint8_t v_whnfType_boxed_4016_; lean_object* v_res_4017_; 
v_cleanupAnnotations_boxed_4015_ = lean_unbox(v_cleanupAnnotations_4008_);
v_whnfType_boxed_4016_ = lean_unbox(v_whnfType_4009_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1___redArg(v_type_4005_, v_maxFVars_x3f_4006_, v_k_4007_, v_cleanupAnnotations_boxed_4015_, v_whnfType_boxed_4016_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_);
v_res_4017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4017_, 0, _res.v0);
}
lean_dec(v___y_4013_);
lean_dec_ref(v___y_4012_);
lean_dec(v___y_4011_);
lean_dec_ref(v___y_4010_);
return v_res_4017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1(lean_object* v_00_u03b1_4018_, lean_object* v_type_4019_, lean_object* v_maxFVars_x3f_4020_, lean_object* v_k_4021_, uint8_t v_cleanupAnnotations_4022_, uint8_t v_whnfType_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1___redArg(v_type_4019_, v_maxFVars_x3f_4020_, v_k_4021_, v_cleanupAnnotations_4022_, v_whnfType_4023_, v___y_4024_, v___y_4025_, v___y_4026_, v___y_4027_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1___boxed(lean_object* v_00_u03b1_4031_, lean_object* v_type_4032_, lean_object* v_maxFVars_x3f_4033_, lean_object* v_k_4034_, lean_object* v_cleanupAnnotations_4035_, lean_object* v_whnfType_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4042_; uint8_t v_whnfType_boxed_4043_; lean_object* v_res_4044_; 
v_cleanupAnnotations_boxed_4042_ = lean_unbox(v_cleanupAnnotations_4035_);
v_whnfType_boxed_4043_ = lean_unbox(v_whnfType_4036_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1(v_00_u03b1_4031_, v_type_4032_, v_maxFVars_x3f_4033_, v_k_4034_, v_cleanupAnnotations_boxed_4042_, v_whnfType_boxed_4043_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_);
v_res_4044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4044_, 0, _res.v0);
}
lean_dec(v___y_4040_);
lean_dec_ref(v___y_4039_);
lean_dec(v___y_4038_);
lean_dec_ref(v___y_4037_);
return v_res_4044_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_inferBRecOnFTypes___lam__0(lean_object* v_numTypeFormers_4045_, lean_object* v_x_4046_, lean_object* v_brecOnType_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_){
_start:
{
return l_Lean_Meta_arrowDomainsN(v_numTypeFormers_4045_, v_brecOnType_4047_, v___y_4048_, v___y_4049_, v___y_4050_, v___y_4051_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_inferBRecOnFTypes___lam__0___boxed(lean_object* v_numTypeFormers_4055_, lean_object* v_x_4056_, lean_object* v_brecOnType_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_){
_start:
{
lean_object* v_res_4063_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_inferBRecOnFTypes___lam__0(v_numTypeFormers_4055_, v_x_4056_, v_brecOnType_4057_, v___y_4058_, v___y_4059_, v___y_4060_, v___y_4061_);
v_res_4063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4063_, 0, _res.v0);
}
lean_dec(v___y_4061_);
lean_dec_ref(v___y_4060_);
lean_dec(v___y_4059_);
lean_dec_ref(v___y_4058_);
lean_dec_ref(v_x_4056_);
return v_res_4063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_inferBRecOnFTypes___lam__1(lean_object* v___x_4064_, lean_object* v_e_4065_){
_start:
{
lean_object* v___x_4066_; lean_object* v___x_4067_; 
v___x_4066_ = l_Lean_indentD(v_e_4065_);
v___x_4067_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4067_, 0, v___x_4064_);
lean_ctor_set(v___x_4067_, 1, v___x_4066_);
return v___x_4067_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0___redArg(lean_object* v_a_4068_, lean_object* v_as_4069_, size_t v_sz_4070_, size_t v_i_4071_, lean_object* v_b_4072_){
_start:
{
uint8_t v___x_4074_; 
v___x_4074_ = lean_usize_dec_lt(v_i_4071_, v_sz_4070_);
if (v___x_4074_ == 0)
{
uint8_t v_tag_4075_; 
lean_dec_ref(v_a_4068_);
v_tag_4075_ = 0;
struct lean_results_1 _res = {v_b_4072_, v_tag_4075_};
return _res;
}
else
{
lean_object* v_a_4076_; lean_object* v___x_4077_; size_t v___x_4078_; size_t v___x_4079_; 
v_a_4076_ = lean_array_uget_borrowed(v_as_4069_, v_i_4071_);
lean_inc_ref(v_a_4068_);
v___x_4077_ = lean_array_set(v_b_4072_, v_a_4076_, v_a_4068_);
v___x_4078_ = ((size_t)1ULL);
v___x_4079_ = lean_usize_add(v_i_4071_, v___x_4078_);
v_i_4071_ = v___x_4079_;
v_b_4072_ = v___x_4077_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0___redArg___boxed(lean_object* v_a_4082_, lean_object* v_as_4083_, lean_object* v_sz_4084_, lean_object* v_i_4085_, lean_object* v_b_4086_, lean_object* v___y_4087_){
_start:
{
size_t v_sz_boxed_4088_; size_t v_i_boxed_4089_; lean_object* v_res_4090_; 
v_sz_boxed_4088_ = lean_unbox_usize(v_sz_4084_);
lean_dec(v_sz_4084_);
v_i_boxed_4089_ = lean_unbox_usize(v_i_4085_);
lean_dec(v_i_4085_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0___redArg(v_a_4082_, v_as_4083_, v_sz_boxed_4088_, v_i_boxed_4089_, v_b_4086_);
v_res_4090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4090_, 0, _res.v0);
}
lean_dec_ref(v_as_4083_);
return v_res_4090_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__2(lean_object* v_as_4091_, size_t v_sz_4092_, size_t v_i_4093_, lean_object* v_b_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_){
_start:
{
uint8_t v___x_4100_; 
v___x_4100_ = lean_usize_dec_lt(v_i_4093_, v_sz_4092_);
if (v___x_4100_ == 0)
{
uint8_t v_tag_4101_; 
v_tag_4101_ = 0;
struct lean_results_1 _res = {v_b_4094_, v_tag_4101_};
return _res;
}
else
{
lean_object* v_snd_4102_; lean_object* v_fst_4103_; lean_object* v___x_4105_; uint8_t v_isShared_4106_; uint8_t v_isSharedCheck_4141_; 
v_snd_4102_ = lean_ctor_get(v_b_4094_, 1);
v_fst_4103_ = lean_ctor_get(v_b_4094_, 0);
v_isSharedCheck_4141_ = !lean_is_exclusive(v_b_4094_);
if (v_isSharedCheck_4141_ == 0)
{
v___x_4105_ = v_b_4094_;
v_isShared_4106_ = v_isSharedCheck_4141_;
goto v_resetjp_4104_;
}
else
{
lean_inc(v_snd_4102_);
lean_inc(v_fst_4103_);
lean_dec(v_b_4094_);
v___x_4105_ = lean_box(0);
v_isShared_4106_ = v_isSharedCheck_4141_;
goto v_resetjp_4104_;
}
v_resetjp_4104_:
{
lean_object* v_array_4107_; lean_object* v_start_4108_; lean_object* v_stop_4109_; uint8_t v___x_4110_; 
v_array_4107_ = lean_ctor_get(v_snd_4102_, 0);
v_start_4108_ = lean_ctor_get(v_snd_4102_, 1);
v_stop_4109_ = lean_ctor_get(v_snd_4102_, 2);
v___x_4110_ = lean_nat_dec_lt(v_start_4108_, v_stop_4109_);
if (v___x_4110_ == 0)
{
lean_object* v___x_4112_; 
if (v_isShared_4106_ == 0)
{
v___x_4112_ = v___x_4105_;
goto v_reusejp_4111_;
}
else
{
lean_object* v_reuseFailAlloc_4114_; 
v_reuseFailAlloc_4114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4114_, 0, v_fst_4103_);
lean_ctor_set(v_reuseFailAlloc_4114_, 1, v_snd_4102_);
v___x_4112_ = v_reuseFailAlloc_4114_;
goto v_reusejp_4111_;
}
v_reusejp_4111_:
{
uint8_t v_tag_4113_; 
v_tag_4113_ = 0;
struct lean_results_1 _res = {v___x_4112_, v_tag_4113_};
return _res;
}
}
else
{
lean_object* v___x_4116_; uint8_t v_isShared_4117_; uint8_t v_isSharedCheck_4137_; 
lean_inc(v_stop_4109_);
lean_inc(v_start_4108_);
lean_inc_ref(v_array_4107_);
v_isSharedCheck_4137_ = !lean_is_exclusive(v_snd_4102_);
if (v_isSharedCheck_4137_ == 0)
{
lean_object* v_unused_4138_; lean_object* v_unused_4139_; lean_object* v_unused_4140_; 
v_unused_4138_ = lean_ctor_get(v_snd_4102_, 2);
lean_dec(v_unused_4138_);
v_unused_4139_ = lean_ctor_get(v_snd_4102_, 1);
lean_dec(v_unused_4139_);
v_unused_4140_ = lean_ctor_get(v_snd_4102_, 0);
lean_dec(v_unused_4140_);
v___x_4116_ = v_snd_4102_;
v_isShared_4117_ = v_isSharedCheck_4137_;
goto v_resetjp_4115_;
}
else
{
lean_dec(v_snd_4102_);
v___x_4116_ = lean_box(0);
v_isShared_4117_ = v_isSharedCheck_4137_;
goto v_resetjp_4115_;
}
v_resetjp_4115_:
{
lean_object* v_a_4118_; lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___x_4123_; 
v_a_4118_ = lean_array_uget_borrowed(v_as_4091_, v_i_4093_);
v___x_4119_ = lean_array_fget(v_array_4107_, v_start_4108_);
v___x_4120_ = lean_unsigned_to_nat(1u);
v___x_4121_ = lean_nat_add(v_start_4108_, v___x_4120_);
lean_dec(v_start_4108_);
if (v_isShared_4117_ == 0)
{
lean_ctor_set(v___x_4116_, 1, v___x_4121_);
v___x_4123_ = v___x_4116_;
goto v_reusejp_4122_;
}
else
{
lean_object* v_reuseFailAlloc_4136_; 
v_reuseFailAlloc_4136_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4136_, 0, v_array_4107_);
lean_ctor_set(v_reuseFailAlloc_4136_, 1, v___x_4121_);
lean_ctor_set(v_reuseFailAlloc_4136_, 2, v_stop_4109_);
v___x_4123_ = v_reuseFailAlloc_4136_;
goto v_reusejp_4122_;
}
v_reusejp_4122_:
{
size_t v_sz_4124_; size_t v___x_4125_; lean_object* v___y_4126_; uint8_t v___y_4127_; 
v_sz_4124_ = lean_array_size(v___x_4119_);
v___x_4125_ = ((size_t)0ULL);
lean_inc(v_a_4118_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0___redArg(v_a_4118_, v___x_4119_, v_sz_4124_, v___x_4125_, v_fst_4103_);
v___y_4126_ = _res.v0;
v___y_4127_ = _res.v1;
}
lean_dec(v___x_4119_);
if (v___y_4127_ == 0)
{
lean_object* v___x_4129_; 
if (v_isShared_4106_ == 0)
{
lean_ctor_set(v___x_4105_, 1, v___x_4123_);
lean_ctor_set(v___x_4105_, 0, v___y_4126_);
v___x_4129_ = v___x_4105_;
goto v_reusejp_4128_;
}
else
{
lean_object* v_reuseFailAlloc_4134_; 
v_reuseFailAlloc_4134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4134_, 0, v___y_4126_);
lean_ctor_set(v_reuseFailAlloc_4134_, 1, v___x_4123_);
v___x_4129_ = v_reuseFailAlloc_4134_;
goto v_reusejp_4128_;
}
v_reusejp_4128_:
{
size_t v___x_4130_; size_t v___x_4131_; 
v___x_4130_ = ((size_t)1ULL);
v___x_4131_ = lean_usize_add(v_i_4093_, v___x_4130_);
v_i_4093_ = v___x_4131_;
v_b_4094_ = v___x_4129_;
goto _start;
}
}
else
{
uint8_t v_tag_4135_; 
lean_dec_ref(v___x_4123_);
lean_del_object(v___x_4105_);
v_tag_4135_ = 1;
struct lean_results_1 _res = {v___y_4126_, v_tag_4135_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__2___boxed(lean_object* v_as_4142_, lean_object* v_sz_4143_, lean_object* v_i_4144_, lean_object* v_b_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_){
_start:
{
size_t v_sz_boxed_4151_; size_t v_i_boxed_4152_; lean_object* v_res_4153_; 
v_sz_boxed_4151_ = lean_unbox_usize(v_sz_4143_);
lean_dec(v_sz_4143_);
v_i_boxed_4152_ = lean_unbox_usize(v_i_4144_);
lean_dec(v_i_4144_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__2(v_as_4142_, v_sz_boxed_4151_, v_i_boxed_4152_, v_b_4145_, v___y_4146_, v___y_4147_, v___y_4148_, v___y_4149_);
v_res_4153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4153_, 0, _res.v0);
}
lean_dec(v___y_4149_);
lean_dec_ref(v___y_4148_);
lean_dec(v___y_4147_);
lean_dec_ref(v___y_4146_);
lean_dec_ref(v_as_4142_);
return v_res_4153_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_inferBRecOnFTypes___closed__1(void){
_start:
{
lean_object* v___x_4155_; lean_object* v___x_4156_; 
v___x_4155_ = ((lean_object*)(l_Lean_Elab_Structural_inferBRecOnFTypes___closed__0));
v___x_4156_ = l_Lean_stringToMessageData(v___x_4155_);
return v___x_4156_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_inferBRecOnFTypes___closed__2(void){
_start:
{
lean_object* v___x_4157_; lean_object* v___f_4158_; 
v___x_4157_ = lean_obj_once(&l_Lean_Elab_Structural_inferBRecOnFTypes___closed__1, &l_Lean_Elab_Structural_inferBRecOnFTypes___closed__1_once, _init_l_Lean_Elab_Structural_inferBRecOnFTypes___closed__1);
v___f_4158_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_inferBRecOnFTypes___lam__1), 2, 1);
lean_closure_set(v___f_4158_, 0, v___x_4157_);
return v___f_4158_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_inferBRecOnFTypes___closed__3(void){
_start:
{
lean_object* v___x_4159_; lean_object* v___x_4160_; 
v___x_4159_ = lean_obj_once(&l_Lean_Elab_Structural_mkBRecOnConst___closed__1, &l_Lean_Elab_Structural_mkBRecOnConst___closed__1_once, _init_l_Lean_Elab_Structural_mkBRecOnConst___closed__1);
v___x_4160_ = l_Lean_Expr_sort___override(v___x_4159_);
return v___x_4160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_inferBRecOnFTypes(lean_object* v_recArgInfos_4161_, lean_object* v_positions_4162_, lean_object* v_brecOnConst_4163_, lean_object* v_a_4164_, lean_object* v_a_4165_, lean_object* v_a_4166_, lean_object* v_a_4167_){
_start:
{
lean_object* v___x_4169_; lean_object* v___x_4170_; lean_object* v_recArgInfo_4171_; lean_object* v_indicesPos_4172_; lean_object* v_indIdx_4173_; lean_object* v_numTypeFormers_4174_; lean_object* v___f_4175_; lean_object* v_brecOn_4176_; lean_object* v___f_4177_; uint8_t v___x_4178_; lean_object* v___x_4179_; lean_object* v___x_4180_; lean_object* v___y_4181_; uint8_t v___y_4182_; 
v___x_4169_ = l_Lean_Elab_Structural_instInhabitedRecArgInfo_default;
v___x_4170_ = lean_unsigned_to_nat(0u);
v_recArgInfo_4171_ = lean_array_get_borrowed(v___x_4169_, v_recArgInfos_4161_, v___x_4170_);
v_indicesPos_4172_ = lean_ctor_get(v_recArgInfo_4171_, 3);
v_indIdx_4173_ = lean_ctor_get(v_recArgInfo_4171_, 5);
v_numTypeFormers_4174_ = lean_array_get_size(v_positions_4162_);
v___f_4175_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_inferBRecOnFTypes___lam__0___boxed), 8, 1);
lean_closure_set(v___f_4175_, 0, v_numTypeFormers_4174_);
lean_inc(v_indIdx_4173_);
v_brecOn_4176_ = lean_apply_1(v_brecOnConst_4163_, v_indIdx_4173_);
v___f_4177_ = lean_obj_once(&l_Lean_Elab_Structural_inferBRecOnFTypes___closed__2, &l_Lean_Elab_Structural_inferBRecOnFTypes___closed__2_once, _init_l_Lean_Elab_Structural_inferBRecOnFTypes___closed__2);
v___x_4178_ = 0;
v___x_4179_ = lean_box(v___x_4178_);
lean_inc_ref(v_brecOn_4176_);
v___x_4180_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_4180_, 0, v_brecOn_4176_);
lean_closure_set(v___x_4180_, 1, v___x_4179_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___x_4180_, v___f_4177_, v_a_4164_, v_a_4165_, v_a_4166_, v_a_4167_);
v___y_4181_ = _res.v0;
v___y_4182_ = _res.v1;
}
if (v___y_4182_ == 0)
{
lean_object* v___x_4183_; 
lean_dec(v___y_4181_);
v___x_4183_ = lean_infer_type(v_brecOn_4176_, v_a_4164_, v_a_4165_, v_a_4166_, v_a_4167_);
if (lean_ptr_tag(v___x_4183_) == 0)
{
lean_object* v_a_4184_; lean_object* v___x_4186_; uint8_t v_isShared_4187_; uint8_t v_isSharedCheck_4209_; 
v_a_4184_ = lean_ctor_get(v___x_4183_, 0);
v_isSharedCheck_4209_ = !lean_is_exclusive(v___x_4183_);
if (v_isSharedCheck_4209_ == 0)
{
v___x_4186_ = v___x_4183_;
v_isShared_4187_ = v_isSharedCheck_4209_;
goto v_resetjp_4185_;
}
else
{
lean_inc(v_a_4184_);
lean_dec(v___x_4183_);
v___x_4186_ = lean_box(0);
v_isShared_4187_ = v_isSharedCheck_4209_;
goto v_resetjp_4185_;
}
v_resetjp_4185_:
{
lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4192_; 
v___x_4188_ = lean_array_get_size(v_indicesPos_4172_);
v___x_4189_ = lean_unsigned_to_nat(1u);
v___x_4190_ = lean_nat_add(v___x_4188_, v___x_4189_);
if (v_isShared_4187_ == 0)
{
lean_ctor_set_tag(v___x_4186_, 1);
lean_ctor_set(v___x_4186_, 0, v___x_4190_);
v___x_4192_ = v___x_4186_;
goto v_reusejp_4191_;
}
else
{
lean_object* v_reuseFailAlloc_4208_; 
v_reuseFailAlloc_4208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4208_, 0, v___x_4190_);
v___x_4192_ = v_reuseFailAlloc_4208_;
goto v_reusejp_4191_;
}
v_reusejp_4191_:
{
uint8_t v___x_4193_; lean_object* v___y_4194_; uint8_t v___y_4195_; 
v___x_4193_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__1___redArg(v_a_4184_, v___x_4192_, v___f_4175_, v___x_4193_, v___x_4193_, v_a_4164_, v_a_4165_, v_a_4166_, v_a_4167_);
v___y_4194_ = _res.v0;
v___y_4195_ = _res.v1;
}
if (v___y_4195_ == 0)
{
lean_object* v___x_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; size_t v_sz_4201_; size_t v___x_4202_; lean_object* v___y_4203_; uint8_t v___y_4204_; 
v___x_4196_ = l_Lean_Elab_Structural_Positions_numIndices(v_positions_4162_);
v___x_4197_ = lean_obj_once(&l_Lean_Elab_Structural_inferBRecOnFTypes___closed__3, &l_Lean_Elab_Structural_inferBRecOnFTypes___closed__3_once, _init_l_Lean_Elab_Structural_inferBRecOnFTypes___closed__3);
v___x_4198_ = lean_mk_array(v___x_4196_, v___x_4197_);
v___x_4199_ = l_Array_toSubarray___redArg(v_positions_4162_, v___x_4170_, v_numTypeFormers_4174_);
v___x_4200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4200_, 0, v___x_4198_);
lean_ctor_set(v___x_4200_, 1, v___x_4199_);
v_sz_4201_ = lean_array_size(v___y_4194_);
v___x_4202_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__2(v___y_4194_, v_sz_4201_, v___x_4202_, v___x_4200_, v_a_4164_, v_a_4165_, v_a_4166_, v_a_4167_);
v___y_4203_ = _res.v0;
v___y_4204_ = _res.v1;
}
lean_dec(v___y_4194_);
if (v___y_4204_ == 0)
{
lean_object* v_fst_4205_; uint8_t v_tag_4206_; 
v_fst_4205_ = lean_ctor_get(v___y_4203_, 0);
lean_inc(v_fst_4205_);
lean_dec(v___y_4203_);
v_tag_4206_ = 0;
struct lean_results_1 _res = {v_fst_4205_, v_tag_4206_};
return _res;
}
else
{
uint8_t v_tag_4207_; 
v_tag_4207_ = 1;
struct lean_results_1 _res = {v___y_4203_, v_tag_4207_};
return _res;
}
}
else
{
lean_dec_ref(v_positions_4162_);
struct lean_results_1 _res = {v___y_4194_, v___y_4195_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4210_; uint8_t v_tag_4211_; 
lean_dec_ref(v___f_4175_);
lean_dec_ref(v_positions_4162_);
v_a_4210_ = lean_ctor_get(v___x_4183_, 0);
lean_inc(v_a_4210_);
lean_dec_ref_known(v___x_4183_, 1);
v_tag_4211_ = 1;
struct lean_results_1 _res = {v_a_4210_, v_tag_4211_};
return _res;
}
}
else
{
uint8_t v_tag_4212_; 
lean_dec_ref(v_brecOn_4176_);
lean_dec_ref(v___f_4175_);
lean_dec_ref(v_positions_4162_);
v_tag_4212_ = 1;
struct lean_results_1 _res = {v___y_4181_, v_tag_4212_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_inferBRecOnFTypes___boxed(lean_object* v_recArgInfos_4213_, lean_object* v_positions_4214_, lean_object* v_brecOnConst_4215_, lean_object* v_a_4216_, lean_object* v_a_4217_, lean_object* v_a_4218_, lean_object* v_a_4219_, lean_object* v_a_4220_){
_start:
{
lean_object* v_res_4221_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_inferBRecOnFTypes(v_recArgInfos_4213_, v_positions_4214_, v_brecOnConst_4215_, v_a_4216_, v_a_4217_, v_a_4218_, v_a_4219_);
v_res_4221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4221_, 0, _res.v0);
}
lean_dec(v_a_4219_);
lean_dec_ref(v_a_4218_);
lean_dec(v_a_4217_);
lean_dec_ref(v_a_4216_);
lean_dec_ref(v_recArgInfos_4213_);
return v_res_4221_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0(lean_object* v_a_4222_, lean_object* v_as_4223_, size_t v_sz_4224_, size_t v_i_4225_, lean_object* v_b_4226_, lean_object* v___y_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0___redArg(v_a_4222_, v_as_4223_, v_sz_4224_, v_i_4225_, v_b_4226_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0___boxed(lean_object* v_a_4234_, lean_object* v_as_4235_, lean_object* v_sz_4236_, lean_object* v_i_4237_, lean_object* v_b_4238_, lean_object* v___y_4239_, lean_object* v___y_4240_, lean_object* v___y_4241_, lean_object* v___y_4242_, lean_object* v___y_4243_){
_start:
{
size_t v_sz_boxed_4244_; size_t v_i_boxed_4245_; lean_object* v_res_4246_; 
v_sz_boxed_4244_ = lean_unbox_usize(v_sz_4236_);
lean_dec(v_sz_4236_);
v_i_boxed_4245_ = lean_unbox_usize(v_i_4237_);
lean_dec(v_i_4237_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_inferBRecOnFTypes_spec__0(v_a_4234_, v_as_4235_, v_sz_boxed_4244_, v_i_boxed_4245_, v_b_4238_, v___y_4239_, v___y_4240_, v___y_4241_, v___y_4242_);
v_res_4246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4246_, 0, _res.v0);
}
lean_dec(v___y_4242_);
lean_dec_ref(v___y_4241_);
lean_dec(v___y_4240_);
lean_dec_ref(v___y_4239_);
lean_dec_ref(v_as_4235_);
return v_res_4246_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__0(lean_object* v_a_4247_, lean_object* v_a_4248_){
_start:
{
if (!lean_is_scalar(v_a_4247_))
{
lean_object* v_head_4250_; lean_object* v_tail_4251_; lean_object* v___x_4253_; uint8_t v_isShared_4254_; uint8_t v_isSharedCheck_4262_; 
v_head_4250_ = lean_ctor_get(v_a_4247_, 0);
v_tail_4251_ = lean_ctor_get(v_a_4247_, 1);
v_isSharedCheck_4262_ = !lean_is_exclusive(v_a_4247_);
if (v_isSharedCheck_4262_ == 0)
{
v___x_4253_ = v_a_4247_;
v_isShared_4254_ = v_isSharedCheck_4262_;
goto v_resetjp_4252_;
}
else
{
lean_inc(v_tail_4251_);
lean_inc(v_head_4250_);
lean_dec(v_a_4247_);
v___x_4253_ = lean_box(0);
v_isShared_4254_ = v_isSharedCheck_4262_;
goto v_resetjp_4252_;
}
v_resetjp_4252_:
{
lean_object* v___x_4255_; lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4259_; 
v___x_4255_ = l_Nat_reprFast(v_head_4250_);
lean_dec(v_head_4250_);
v___x_4256_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4256_, 0, v___x_4255_);
v___x_4257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4257_, 0, v___x_4256_);
if (v_isShared_4254_ == 0)
{
lean_ctor_set(v___x_4253_, 1, v_a_4248_);
lean_ctor_set(v___x_4253_, 0, v___x_4257_);
v___x_4259_ = v___x_4253_;
goto v_reusejp_4258_;
}
else
{
lean_object* v_reuseFailAlloc_4261_; 
v_reuseFailAlloc_4261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4261_, 0, v___x_4257_);
lean_ctor_set(v_reuseFailAlloc_4261_, 1, v_a_4248_);
v___x_4259_ = v_reuseFailAlloc_4261_;
goto v_reusejp_4258_;
}
v_reusejp_4258_:
{
v_a_4247_ = v_tail_4251_;
v_a_4248_ = v___x_4259_;
goto _start;
}
}
}
else
{
lean_object* v___x_4249_; 
v___x_4249_ = l_List_reverse___redArg(v_a_4248_);
return v___x_4249_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__1(lean_object* v_a_4263_, lean_object* v_a_4264_){
_start:
{
if (!lean_is_scalar(v_a_4263_))
{
lean_object* v_head_4266_; lean_object* v_tail_4267_; lean_object* v___x_4269_; uint8_t v_isShared_4270_; uint8_t v_isSharedCheck_4279_; 
v_head_4266_ = lean_ctor_get(v_a_4263_, 0);
v_tail_4267_ = lean_ctor_get(v_a_4263_, 1);
v_isSharedCheck_4279_ = !lean_is_exclusive(v_a_4263_);
if (v_isSharedCheck_4279_ == 0)
{
v___x_4269_ = v_a_4263_;
v_isShared_4270_ = v_isSharedCheck_4279_;
goto v_resetjp_4268_;
}
else
{
lean_inc(v_tail_4267_);
lean_inc(v_head_4266_);
lean_dec(v_a_4263_);
v___x_4269_ = lean_box(0);
v_isShared_4270_ = v_isSharedCheck_4279_;
goto v_resetjp_4268_;
}
v_resetjp_4268_:
{
lean_object* v___x_4271_; lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; lean_object* v___x_4276_; 
v___x_4271_ = lean_array_to_list(v_head_4266_);
v___x_4272_ = lean_box(0);
v___x_4273_ = l_List_mapTR_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__0(v___x_4271_, v___x_4272_);
v___x_4274_ = l_Lean_MessageData_ofList(v___x_4273_);
if (v_isShared_4270_ == 0)
{
lean_ctor_set(v___x_4269_, 1, v_a_4264_);
lean_ctor_set(v___x_4269_, 0, v___x_4274_);
v___x_4276_ = v___x_4269_;
goto v_reusejp_4275_;
}
else
{
lean_object* v_reuseFailAlloc_4278_; 
v_reuseFailAlloc_4278_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4278_, 0, v___x_4274_);
lean_ctor_set(v_reuseFailAlloc_4278_, 1, v_a_4264_);
v___x_4276_ = v_reuseFailAlloc_4278_;
goto v_reusejp_4275_;
}
v_reusejp_4275_:
{
v_a_4263_ = v_tail_4267_;
v_a_4264_ = v___x_4276_;
goto _start;
}
}
}
else
{
lean_object* v___x_4265_; 
v___x_4265_ = l_List_reverse___redArg(v_a_4264_);
return v___x_4265_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2_spec__2(lean_object* v_xs_4280_, lean_object* v_v_4281_, lean_object* v_i_4282_){
_start:
{
lean_object* v___x_4283_; uint8_t v___x_4284_; 
v___x_4283_ = lean_array_get_size(v_xs_4280_);
v___x_4284_ = lean_nat_dec_lt(v_i_4282_, v___x_4283_);
if (v___x_4284_ == 0)
{
lean_object* v___x_4285_; 
lean_dec(v_i_4282_);
v___x_4285_ = lean_box(0);
return v___x_4285_;
}
else
{
lean_object* v___x_4286_; uint8_t v___x_4287_; 
v___x_4286_ = lean_array_fget_borrowed(v_xs_4280_, v_i_4282_);
v___x_4287_ = lean_nat_dec_eq(v___x_4286_, v_v_4281_);
if (v___x_4287_ == 0)
{
lean_object* v___x_4288_; lean_object* v___x_4289_; 
v___x_4288_ = lean_unsigned_to_nat(1u);
v___x_4289_ = lean_nat_add(v_i_4282_, v___x_4288_);
lean_dec(v_i_4282_);
v_i_4282_ = v___x_4289_;
goto _start;
}
else
{
lean_object* v___x_4291_; 
v___x_4291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4291_, 0, v_i_4282_);
return v___x_4291_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2_spec__2___boxed(lean_object* v_xs_4292_, lean_object* v_v_4293_, lean_object* v_i_4294_){
_start:
{
lean_object* v_res_4295_; 
v_res_4295_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2_spec__2(v_xs_4292_, v_v_4293_, v_i_4294_);
lean_dec(v_v_4293_);
lean_dec_ref(v_xs_4292_);
return v_res_4295_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2(lean_object* v_xs_4296_, lean_object* v_v_4297_){
_start:
{
lean_object* v___x_4298_; lean_object* v___x_4299_; 
v___x_4298_ = lean_unsigned_to_nat(0u);
v___x_4299_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2_spec__2(v_xs_4296_, v_v_4297_, v___x_4298_);
return v___x_4299_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2___boxed(lean_object* v_xs_4300_, lean_object* v_v_4301_){
_start:
{
lean_object* v_res_4302_; 
v_res_4302_ = l_Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2(v_xs_4300_, v_v_4301_);
lean_dec(v_v_4301_);
lean_dec_ref(v_xs_4300_);
return v_res_4302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__3(lean_object* v_fnIdx_4306_, lean_object* v_as_4307_, size_t v_sz_4308_, size_t v_i_4309_, lean_object* v_b_4310_){
_start:
{
uint8_t v___x_4311_; 
v___x_4311_ = lean_usize_dec_lt(v_i_4309_, v_sz_4308_);
if (v___x_4311_ == 0)
{
lean_inc_ref(v_b_4310_);
return v_b_4310_;
}
else
{
lean_object* v___x_4312_; lean_object* v_a_4313_; lean_object* v___x_4314_; 
v___x_4312_ = lean_box(0);
v_a_4313_ = lean_array_uget_borrowed(v_as_4307_, v_i_4309_);
v___x_4314_ = l_Array_finIdxOf_x3f___at___00Lean_Elab_Structural_mkBRecOnApp_spec__2(v_a_4313_, v_fnIdx_4306_);
if (!lean_is_scalar(v___x_4314_))
{
lean_object* v_val_4319_; lean_object* v___x_4321_; uint8_t v_isShared_4322_; uint8_t v_isSharedCheck_4330_; 
v_val_4319_ = lean_ctor_get(v___x_4314_, 0);
v_isSharedCheck_4330_ = !lean_is_exclusive(v___x_4314_);
if (v_isSharedCheck_4330_ == 0)
{
v___x_4321_ = v___x_4314_;
v_isShared_4322_ = v_isSharedCheck_4330_;
goto v_resetjp_4320_;
}
else
{
lean_inc(v_val_4319_);
lean_dec(v___x_4314_);
v___x_4321_ = lean_box(0);
v_isShared_4322_ = v_isSharedCheck_4330_;
goto v_resetjp_4320_;
}
v_resetjp_4320_:
{
lean_object* v___x_4323_; lean_object* v___x_4324_; lean_object* v___x_4326_; 
v___x_4323_ = lean_array_get_size(v_a_4313_);
v___x_4324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4324_, 0, v___x_4323_);
lean_ctor_set(v___x_4324_, 1, v_val_4319_);
if (v_isShared_4322_ == 0)
{
lean_ctor_set(v___x_4321_, 0, v___x_4324_);
v___x_4326_ = v___x_4321_;
goto v_reusejp_4325_;
}
else
{
lean_object* v_reuseFailAlloc_4329_; 
v_reuseFailAlloc_4329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4329_, 0, v___x_4324_);
v___x_4326_ = v_reuseFailAlloc_4329_;
goto v_reusejp_4325_;
}
v_reusejp_4325_:
{
lean_object* v___x_4327_; lean_object* v___x_4328_; 
v___x_4327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4327_, 0, v___x_4326_);
v___x_4328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4328_, 0, v___x_4327_);
lean_ctor_set(v___x_4328_, 1, v___x_4312_);
return v___x_4328_;
}
}
}
else
{
lean_object* v___x_4315_; size_t v___x_4316_; size_t v___x_4317_; 
v___x_4315_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__3___closed__0));
v___x_4316_ = ((size_t)1ULL);
v___x_4317_ = lean_usize_add(v_i_4309_, v___x_4316_);
v_i_4309_ = v___x_4317_;
v_b_4310_ = v___x_4315_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__3___boxed(lean_object* v_fnIdx_4331_, lean_object* v_as_4332_, lean_object* v_sz_4333_, lean_object* v_i_4334_, lean_object* v_b_4335_){
_start:
{
size_t v_sz_boxed_4336_; size_t v_i_boxed_4337_; lean_object* v_res_4338_; 
v_sz_boxed_4336_ = lean_unbox_usize(v_sz_4333_);
lean_dec(v_sz_4333_);
v_i_boxed_4337_ = lean_unbox_usize(v_i_4334_);
lean_dec(v_i_4334_);
v_res_4338_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__3(v_fnIdx_4331_, v_as_4332_, v_sz_boxed_4336_, v_i_boxed_4337_, v_b_4335_);
lean_dec_ref(v_b_4335_);
lean_dec_ref(v_as_4332_);
lean_dec(v_fnIdx_4331_);
return v_res_4338_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_mkBRecOnApp___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4340_; lean_object* v___x_4341_; 
v___x_4340_ = ((lean_object*)(l_Lean_Elab_Structural_mkBRecOnApp___lam__0___closed__0));
v___x_4341_ = l_Lean_stringToMessageData(v___x_4340_);
return v___x_4341_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnApp___lam__0(lean_object* v_recArgInfo_4342_, lean_object* v_positions_4343_, lean_object* v_fnIdx_4344_, lean_object* v_brecOnConst_4345_, lean_object* v_packedFArgs_4346_, lean_object* v_funTypes_4347_, lean_object* v_ys_4348_, lean_object* v___value_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_){
_start:
{
lean_object* v___x_4370_; lean_object* v_fst_4371_; lean_object* v_snd_4372_; lean_object* v___x_4373_; size_t v_sz_4374_; size_t v___x_4375_; lean_object* v___x_4376_; lean_object* v_fst_4377_; 
lean_inc_ref(v_ys_4348_);
lean_inc_ref(v_recArgInfo_4342_);
v___x_4370_ = l_Lean_Elab_Structural_RecArgInfo_pickIndicesMajor(v_recArgInfo_4342_, v_ys_4348_);
v_fst_4371_ = lean_ctor_get(v___x_4370_, 0);
lean_inc(v_fst_4371_);
v_snd_4372_ = lean_ctor_get(v___x_4370_, 1);
lean_inc(v_snd_4372_);
lean_dec_ref(v___x_4370_);
v___x_4373_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__3___closed__0));
v_sz_4374_ = lean_array_size(v_positions_4343_);
v___x_4375_ = ((size_t)0ULL);
v___x_4376_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__3(v_fnIdx_4344_, v_positions_4343_, v_sz_4374_, v___x_4375_, v___x_4373_);
v_fst_4377_ = lean_ctor_get(v___x_4376_, 0);
lean_inc(v_fst_4377_);
lean_dec_ref(v___x_4376_);
if (!lean_is_scalar(v_fst_4377_))
{
lean_object* v_val_4378_; 
v_val_4378_ = lean_ctor_get(v_fst_4377_, 0);
lean_inc(v_val_4378_);
lean_dec_ref_known(v_fst_4377_, 1);
if (lean_obj_tag(v_val_4378_) == 1)
{
lean_object* v_val_4379_; lean_object* v_fst_4380_; lean_object* v_snd_4381_; lean_object* v_indIdx_4382_; lean_object* v_brecOn_4383_; lean_object* v_brecOn_4384_; lean_object* v_brecOn_4385_; lean_object* v___y_4386_; uint8_t v___y_4387_; 
lean_dec_ref(v_positions_4343_);
v_val_4379_ = lean_ctor_get(v_val_4378_, 0);
lean_inc(v_val_4379_);
lean_dec_ref_known(v_val_4378_, 1);
v_fst_4380_ = lean_ctor_get(v_val_4379_, 0);
lean_inc(v_fst_4380_);
v_snd_4381_ = lean_ctor_get(v_val_4379_, 1);
lean_inc(v_snd_4381_);
lean_dec(v_val_4379_);
v_indIdx_4382_ = lean_ctor_get(v_recArgInfo_4342_, 5);
lean_inc(v_indIdx_4382_);
lean_dec_ref(v_recArgInfo_4342_);
v_brecOn_4383_ = lean_apply_1(v_brecOnConst_4345_, v_indIdx_4382_);
v_brecOn_4384_ = l_Lean_mkAppN(v_brecOn_4383_, v_fst_4371_);
lean_dec(v_fst_4371_);
v_brecOn_4385_ = l_Lean_mkAppN(v_brecOn_4384_, v_packedFArgs_4346_);
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_projM(v_fst_4380_, v_snd_4381_, v_brecOn_4385_, v___y_4350_, v___y_4351_, v___y_4352_, v___y_4353_);
v___y_4386_ = _res.v0;
v___y_4387_ = _res.v1;
}
lean_dec(v_snd_4381_);
lean_dec(v_fst_4380_);
if (v___y_4387_ == 0)
{
lean_object* v___x_4388_; uint8_t v___x_4389_; uint8_t v___x_4390_; lean_object* v___y_4391_; uint8_t v___y_4392_; 
v___x_4388_ = l_Lean_mkAppN(v___y_4386_, v_snd_4372_);
lean_dec(v_snd_4372_);
v___x_4389_ = 1;
v___x_4390_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_funTypes_4347_, v___x_4388_, v___x_4389_, v___x_4389_, v___x_4390_, v___y_4350_, v___y_4351_, v___y_4352_, v___y_4353_);
v___y_4391_ = _res.v0;
v___y_4392_ = _res.v1;
}
if (v___y_4392_ == 0)
{
uint8_t v___x_4393_; lean_object* v___y_4394_; uint8_t v___y_4395_; 
v___x_4393_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_ys_4348_, v___y_4391_, v___x_4393_, v___x_4389_, v___x_4393_, v___x_4389_, v___x_4390_, v___y_4350_, v___y_4351_, v___y_4352_, v___y_4353_);
v___y_4394_ = _res.v0;
v___y_4395_ = _res.v1;
}
lean_dec_ref(v_ys_4348_);
struct lean_results_1 _res = {v___y_4394_, v___y_4395_};
return _res;
}
else
{
lean_dec_ref(v_ys_4348_);
struct lean_results_1 _res = {v___y_4391_, v___y_4392_};
return _res;
}
}
else
{
lean_dec(v_snd_4372_);
lean_dec_ref(v_ys_4348_);
struct lean_results_1 _res = {v___y_4386_, v___y_4387_};
return _res;
}
}
else
{
lean_dec(v_val_4378_);
lean_dec(v_snd_4372_);
lean_dec(v_fst_4371_);
lean_dec_ref(v_ys_4348_);
lean_dec_ref(v_brecOnConst_4345_);
lean_dec_ref(v_recArgInfo_4342_);
goto v___jp_4355_;
}
}
else
{
lean_dec(v_snd_4372_);
lean_dec(v_fst_4371_);
lean_dec_ref(v_ys_4348_);
lean_dec_ref(v_brecOnConst_4345_);
lean_dec_ref(v_recArgInfo_4342_);
goto v___jp_4355_;
}
v___jp_4355_:
{
lean_object* v___x_4356_; lean_object* v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; 
v___x_4356_ = lean_obj_once(&l_Lean_Elab_Structural_mkBRecOnApp___lam__0___closed__1, &l_Lean_Elab_Structural_mkBRecOnApp___lam__0___closed__1_once, _init_l_Lean_Elab_Structural_mkBRecOnApp___lam__0___closed__1);
v___x_4357_ = l_Nat_reprFast(v_fnIdx_4344_);
v___x_4358_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4358_, 0, v___x_4357_);
v___x_4359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4359_, 0, v___x_4358_);
v___x_4360_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4360_, 0, v___x_4356_);
lean_ctor_set(v___x_4360_, 1, v___x_4359_);
v___x_4361_ = lean_obj_once(&l_Lean_Elab_Structural_toBelow___lam__1___closed__3, &l_Lean_Elab_Structural_toBelow___lam__1___closed__3_once, _init_l_Lean_Elab_Structural_toBelow___lam__1___closed__3);
v___x_4362_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4362_, 0, v___x_4360_);
lean_ctor_set(v___x_4362_, 1, v___x_4361_);
v___x_4363_ = lean_array_to_list(v_positions_4343_);
v___x_4364_ = lean_box(0);
v___x_4365_ = l_List_mapTR_loop___at___00Lean_Elab_Structural_mkBRecOnApp_spec__1(v___x_4363_, v___x_4364_);
v___x_4366_ = l_Lean_MessageData_ofList(v___x_4365_);
v___x_4367_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4367_, 0, v___x_4362_);
lean_ctor_set(v___x_4367_, 1, v___x_4366_);
return l_Lean_throwError___at___00__private_Lean_Elab_PreDefinition_Structural_BRecOn_0__Lean_Elab_Structural_throwToBelowFailed_spec__0___redArg(v___x_4367_, v___y_4350_, v___y_4351_, v___y_4352_, v___y_4353_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnApp___lam__0___boxed(lean_object* v_recArgInfo_4396_, lean_object* v_positions_4397_, lean_object* v_fnIdx_4398_, lean_object* v_brecOnConst_4399_, lean_object* v_packedFArgs_4400_, lean_object* v_funTypes_4401_, lean_object* v_ys_4402_, lean_object* v___value_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_){
_start:
{
lean_object* v_res_4409_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnApp___lam__0(v_recArgInfo_4396_, v_positions_4397_, v_fnIdx_4398_, v_brecOnConst_4399_, v_packedFArgs_4400_, v_funTypes_4401_, v_ys_4402_, v___value_4403_, v___y_4404_, v___y_4405_, v___y_4406_, v___y_4407_);
v_res_4409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4409_, 0, _res.v0);
}
lean_dec(v___y_4407_);
lean_dec_ref(v___y_4406_);
lean_dec(v___y_4405_);
lean_dec_ref(v___y_4404_);
lean_dec_ref(v___value_4403_);
lean_dec_ref(v_funTypes_4401_);
lean_dec_ref(v_packedFArgs_4400_);
lean_dec(v_fnIdx_4398_);
return v_res_4409_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnApp(lean_object* v_positions_4410_, lean_object* v_fnIdx_4411_, lean_object* v_brecOnConst_4412_, lean_object* v_packedFArgs_4413_, lean_object* v_funTypes_4414_, lean_object* v_recArgInfo_4415_, lean_object* v_value_4416_, lean_object* v_a_4417_, lean_object* v_a_4418_, lean_object* v_a_4419_, lean_object* v_a_4420_){
_start:
{
lean_object* v___f_4422_; uint8_t v___x_4423_; 
v___f_4422_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_mkBRecOnApp___lam__0___boxed), 13, 6);
lean_closure_set(v___f_4422_, 0, v_recArgInfo_4415_);
lean_closure_set(v___f_4422_, 1, v_positions_4410_);
lean_closure_set(v___f_4422_, 2, v_fnIdx_4411_);
lean_closure_set(v___f_4422_, 3, v_brecOnConst_4412_);
lean_closure_set(v___f_4422_, 4, v_packedFArgs_4413_);
lean_closure_set(v___f_4422_, 5, v_funTypes_4414_);
v___x_4423_ = 0;
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_Structural_mkBRecOnMotive_spec__0___redArg(v_value_4416_, v___f_4422_, v___x_4423_, v_a_4417_, v_a_4418_, v_a_4419_, v_a_4420_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_mkBRecOnApp___boxed(lean_object* v_positions_4426_, lean_object* v_fnIdx_4427_, lean_object* v_brecOnConst_4428_, lean_object* v_packedFArgs_4429_, lean_object* v_funTypes_4430_, lean_object* v_recArgInfo_4431_, lean_object* v_value_4432_, lean_object* v_a_4433_, lean_object* v_a_4434_, lean_object* v_a_4435_, lean_object* v_a_4436_, lean_object* v_a_4437_){
_start:
{
lean_object* v_res_4438_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnApp(v_positions_4426_, v_fnIdx_4427_, v_brecOnConst_4428_, v_packedFArgs_4429_, v_funTypes_4430_, v_recArgInfo_4431_, v_value_4432_, v_a_4433_, v_a_4434_, v_a_4435_, v_a_4436_);
v_res_4438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4438_, 0, _res.v0);
}
lean_dec(v_a_4436_);
lean_dec_ref(v_a_4435_);
lean_dec(v_a_4434_);
lean_dec_ref(v_a_4433_);
return v_res_4438_;
}
}
lean_object* runtime_initialize_Lean_Util_HasConstCache(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_PProdN(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_MatcherApp_Transform(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_RecArgInfo(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Order_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_BRecOn(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Util_HasConstCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_PProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatcherApp_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_RecArgInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Order_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_Structural_BRecOn(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Util_HasConstCache(uint8_t builtin);
lean_object* initialize_Lean_Meta_PProdN(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_MatcherApp_Transform(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Structural_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Structural_RecArgInfo(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Order(uint8_t builtin);
lean_object* initialize_Init_Data_Order_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_Structural_BRecOn(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Util_HasConstCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_PProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_MatcherApp_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Structural_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Structural_RecArgInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Order_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_BRecOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_Structural_BRecOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_Structural_BRecOn(builtin);
}
#ifdef __cplusplus
}
#endif
