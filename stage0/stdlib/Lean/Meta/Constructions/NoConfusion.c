// Lean compiler output
// Module: Lean.Meta.Constructions.NoConfusion
// Imports: public import Lean.Meta.Basic import Lean.AddDecl import Lean.Meta.CompletionName import Lean.Meta.Constructions.CtorIdx import Lean.Meta.Constructions.CtorElim import Lean.Meta.Tactic.Subst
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_arrowDomainsN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConstructorElimName(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkCtorIdxName(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
struct lean_results_1 l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_inlineExpr(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
uint8_t l_Lean_Expr_isEq(lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqOfEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkExpectedTypeHint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getNumHeadForalls(lean_object*);
lean_object* l_Lean_markNoConfusion(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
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
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_name_append_after(lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withPrimedNamesImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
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
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Meta_FVarSubst_get(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_substEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_apply(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqNDRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_addProtected(lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(uint64_t, uint64_t, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
lean_object* l_Lean_InductiveVal_numTypeFormers(lean_object*);
struct lean_results_1 l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRecName(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_mkCtorElimName(lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Meta_addToCompletionBlackList(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "_eq"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__1___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__1___boxed__const__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__1___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__0;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__2 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__3 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__4 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__1;
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__2 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__3;
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__4 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__4_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__5 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__5_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__6 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__6_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "backward"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "linearNoConfusionType"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(99, 138, 66, 117, 159, 86, 236, 197)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 169, .m_capacity = 169, .m_length = 168, .m_data = "use the linear-size construction for the `noConfusionType` declaration of an inductive type. Set to false to use the previous, simpler but quadratic-size construction. "};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Constructions"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(224, 107, 212, 234, 74, 49, 105, 87)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "NoConfusion"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(242, 226, 189, 184, 34, 9, 145, 77)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(243, 97, 90, 160, 238, 101, 199, 199)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(222, 208, 180, 151, 219, 122, 10, 90)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(108, 188, 28, 28, 216, 178, 98, 147)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(110, 139, 60, 224, 105, 18, 245, 237)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_backward_linearNoConfusionType;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionTypeName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "noConfusionType"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionTypeName___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionTypeName___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionTypeName(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "propIntro"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__1_value),LEAN_SCALAR_PTR_LITERAL(189, 136, 38, 165, 207, 169, 133, 34)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__3;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__4 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__4_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__5 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__6;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__7 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__7_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__8 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decEq"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__9 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__4_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__9_value),LEAN_SCALAR_PTR_LITERAL(13, 188, 70, 193, 211, 173, 121, 176)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__10 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__11;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__12 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__12_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__13 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__13_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7(lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__5___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__6___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__7___boxed(lean_object**);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__24;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__25 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__25_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__26;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__3;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__4;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__5;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__1(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "P"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(160, 230, 119, 31, 245, 11, 149, 236)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Constructions.NoConfusion"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionType"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__3 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "unexpected universe levels on `casesOn`"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__4 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "eq"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(186, 128, 88, 209, 81, 126, 91, 90)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "assigning "};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__1;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__3;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " to\n"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "substituting "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "mkNoConfusion"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 254, 12, 114, 22, 254, 114, 81)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__6(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1_value)} };
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkEqNDRecTelescope"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "assertion violation: xs.size == ys.size\n  "};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__3;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "mkEqNDRecTelescope: "};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__4 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__5;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ", xs = "};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__6 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__7;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ", ys = "};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__8 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "unexpected equation "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = " in `mkNoConfusionCtorArg` for "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "k"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 52, 149, 243, 146, 99, 67, 163)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__3___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "noConfusion"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__2;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "mkNoConfusionCoreImp for "};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__3 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__4;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 73, .m_capacity = 73, .m_length = 72, .m_data = "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionCoreImp"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__5 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__2___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "mkNoConfusion: unexpected equality `"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__1;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "` as next argument to"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__1___boxed(lean_object**);
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__0;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.getAppArgsN"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__2_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "too few arguments at"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__3_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__4;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__5___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__6___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "unexpected number of level parameters in "};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "noConfusionTypeEnum"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 165, 206, 44, 96, 147, 97, 117)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "y"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 55, 55, 9, 143, 73, 230, 150)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "v"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 108, 188, 174, 117, 112, 110, 72)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 88, .m_capacity = 88, .m_length = 87, .m_data = "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionEnum.mkNoConfusionType"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__0(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__0_value;
static const lean_string_object l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "noConfusionEnum"};
static const lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__1_value;
static const lean_ctor_object l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(244, 62, 217, 237, 101, 163, 189, 62)}};
static const lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__3;
static const lean_string_object l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "p"};
static const lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__4_value;
static const lean_ctor_object l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(34, 153, 146, 175, 179, 220, 230, 134)}};
static const lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__5 = (const lean_object*)&l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionEnum.mkNoConfusion"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkNoConfusion___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNoConfusion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_allM___at___00Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_allM___at___00Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__5___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkNoConfusion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNoConfusion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(147, 135, 245, 143, 96, 156, 221, 53)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 118, 170, 17, 166, 182, 54, 17)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(47, 129, 60, 177, 70, 185, 44, 157)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(79, 194, 75, 29, 5, 123, 160, 126)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(133, 95, 32, 181, 252, 235, 53, 227)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(123, 1, 25, 118, 32, 179, 240, 245)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1240126624) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(165, 56, 170, 248, 230, 143, 121, 39)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(118, 109, 207, 243, 117, 140, 36, 75)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(202, 97, 60, 203, 218, 46, 246, 159)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(115, 154, 179, 238, 63, 118, 250, 103)}};
static const lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___redArg(lean_object* v_xs_1_, lean_object* v_k_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___y_8_; uint8_t v___y_9_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withPrimedNamesImp(lean_box(0), v_xs_1_, v_k_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_);
v___y_8_ = _res.v0;
v___y_9_ = _res.v1;
}
if (v___y_9_ == 0)
{
uint8_t v_tag_10_; 
v_tag_10_ = 0;
struct lean_results_1 _res = {v___y_8_, v_tag_10_};
return _res;
}
else
{
uint8_t v_tag_11_; 
v_tag_11_ = 1;
struct lean_results_1 _res = {v___y_8_, v_tag_11_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___redArg___boxed(lean_object* v_xs_12_, lean_object* v_k_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___redArg(v_xs_12_, v_k_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
return v_res_19_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2(lean_object* v_00_u03b1_20_, lean_object* v_xs_21_, lean_object* v_k_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
return l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___redArg(v_xs_21_, v_k_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___boxed(lean_object* v_00_u03b1_30_, lean_object* v_xs_31_, lean_object* v_k_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2(v_00_u03b1_30_, v_xs_31_, v_k_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
return v_res_38_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg___lam__0(lean_object* v_k_39_, lean_object* v_b_40_, lean_object* v_c_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
lean_object* v___x_47_; 
lean_inc(v___y_45_);
lean_inc_ref(v___y_44_);
lean_inc(v___y_43_);
lean_inc_ref(v___y_42_);
v___x_47_ = lean_apply_7(v_k_39_, v_b_40_, v_c_41_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_47_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_47_);
lean_dec_ref(v___x_47_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg___lam__0___boxed(lean_object* v_k_48_, lean_object* v_b_49_, lean_object* v_c_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg___lam__0(v_k_48_, v_b_49_, v_c_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
return v_res_56_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg(lean_object* v_type_57_, lean_object* v_k_58_, uint8_t v_cleanupAnnotations_59_, uint8_t v_whnfType_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v___f_66_; lean_object* v___y_67_; uint8_t v___y_68_; 
v___f_66_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_66_, 0, v_k_58_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_57_, v___f_66_, v_cleanupAnnotations_59_, v_whnfType_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_);
v___y_67_ = _res.v0;
v___y_68_ = _res.v1;
}
if (v___y_68_ == 0)
{
uint8_t v_tag_69_; 
v_tag_69_ = 0;
struct lean_results_1 _res = {v___y_67_, v_tag_69_};
return _res;
}
else
{
uint8_t v_tag_70_; 
v_tag_70_ = 1;
struct lean_results_1 _res = {v___y_67_, v_tag_70_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg___boxed(lean_object* v_type_71_, lean_object* v_k_72_, lean_object* v_cleanupAnnotations_73_, lean_object* v_whnfType_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_80_; uint8_t v_whnfType_boxed_81_; lean_object* v_res_82_; 
v_cleanupAnnotations_boxed_80_ = lean_unbox(v_cleanupAnnotations_73_);
v_whnfType_boxed_81_ = lean_unbox(v_whnfType_74_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg(v_type_71_, v_k_72_, v_cleanupAnnotations_boxed_80_, v_whnfType_boxed_81_, v___y_75_, v___y_76_, v___y_77_, v___y_78_);
v_res_82_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_82_, 0, _res.v0);
}
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
lean_dec(v___y_76_);
lean_dec_ref(v___y_75_);
return v_res_82_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3(lean_object* v_00_u03b1_83_, lean_object* v_type_84_, lean_object* v_k_85_, uint8_t v_cleanupAnnotations_86_, uint8_t v_whnfType_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg(v_type_84_, v_k_85_, v_cleanupAnnotations_86_, v_whnfType_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___boxed(lean_object* v_00_u03b1_95_, lean_object* v_type_96_, lean_object* v_k_97_, lean_object* v_cleanupAnnotations_98_, lean_object* v_whnfType_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_105_; uint8_t v_whnfType_boxed_106_; lean_object* v_res_107_; 
v_cleanupAnnotations_boxed_105_ = lean_unbox(v_cleanupAnnotations_98_);
v_whnfType_boxed_106_ = lean_unbox(v_whnfType_99_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3(v_00_u03b1_95_, v_type_96_, v_k_97_, v_cleanupAnnotations_boxed_105_, v_whnfType_boxed_106_, v___y_100_, v___y_101_, v___y_102_, v___y_103_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v___y_103_);
lean_dec_ref(v___y_102_);
lean_dec(v___y_101_);
lean_dec_ref(v___y_100_);
return v_res_107_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(lean_object* v_type_108_, lean_object* v_maxFVars_x3f_109_, lean_object* v_k_110_, uint8_t v_cleanupAnnotations_111_, uint8_t v_whnfType_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_){
_start:
{
lean_object* v___f_118_; lean_object* v___y_119_; uint8_t v___y_120_; 
v___f_118_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_118_, 0, v_k_110_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_108_, v_maxFVars_x3f_109_, v___f_118_, v_cleanupAnnotations_111_, v_whnfType_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_);
v___y_119_ = _res.v0;
v___y_120_ = _res.v1;
}
if (v___y_120_ == 0)
{
uint8_t v_tag_121_; 
v_tag_121_ = 0;
struct lean_results_1 _res = {v___y_119_, v_tag_121_};
return _res;
}
else
{
uint8_t v_tag_122_; 
v_tag_122_ = 1;
struct lean_results_1 _res = {v___y_119_, v_tag_122_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg___boxed(lean_object* v_type_123_, lean_object* v_maxFVars_x3f_124_, lean_object* v_k_125_, lean_object* v_cleanupAnnotations_126_, lean_object* v_whnfType_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_133_; uint8_t v_whnfType_boxed_134_; lean_object* v_res_135_; 
v_cleanupAnnotations_boxed_133_ = lean_unbox(v_cleanupAnnotations_126_);
v_whnfType_boxed_134_ = lean_unbox(v_whnfType_127_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_type_123_, v_maxFVars_x3f_124_, v_k_125_, v_cleanupAnnotations_boxed_133_, v_whnfType_boxed_134_, v___y_128_, v___y_129_, v___y_130_, v___y_131_);
v_res_135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_135_, 0, _res.v0);
}
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
return v_res_135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4(lean_object* v_00_u03b1_136_, lean_object* v_type_137_, lean_object* v_maxFVars_x3f_138_, lean_object* v_k_139_, uint8_t v_cleanupAnnotations_140_, uint8_t v_whnfType_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_type_137_, v_maxFVars_x3f_138_, v_k_139_, v_cleanupAnnotations_140_, v_whnfType_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___boxed(lean_object* v_00_u03b1_149_, lean_object* v_type_150_, lean_object* v_maxFVars_x3f_151_, lean_object* v_k_152_, lean_object* v_cleanupAnnotations_153_, lean_object* v_whnfType_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_160_; uint8_t v_whnfType_boxed_161_; lean_object* v_res_162_; 
v_cleanupAnnotations_boxed_160_ = lean_unbox(v_cleanupAnnotations_153_);
v_whnfType_boxed_161_ = lean_unbox(v_whnfType_154_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4(v_00_u03b1_149_, v_type_150_, v_maxFVars_x3f_151_, v_k_152_, v_cleanupAnnotations_boxed_160_, v_whnfType_boxed_161_, v___y_155_, v___y_156_, v___y_157_, v___y_158_);
v_res_162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_162_, 0, _res.v0);
}
lean_dec(v___y_158_);
lean_dec_ref(v___y_157_);
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
return v_res_162_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__1(lean_object* v_as_164_, size_t v_sz_165_, size_t v_i_166_, lean_object* v_b_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_){
_start:
{
lean_object* v_a_174_; uint8_t v___x_179_; 
v___x_179_ = lean_usize_dec_lt(v_i_166_, v_sz_165_);
if (v___x_179_ == 0)
{
uint8_t v_tag_180_; 
v_tag_180_ = 0;
struct lean_results_1 _res = {v_b_167_, v_tag_180_};
return _res;
}
else
{
lean_object* v_snd_181_; lean_object* v_fst_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_229_; 
v_snd_181_ = lean_ctor_get(v_b_167_, 1);
v_fst_182_ = lean_ctor_get(v_b_167_, 0);
v_isSharedCheck_229_ = !lean_is_exclusive(v_b_167_);
if (v_isSharedCheck_229_ == 0)
{
v___x_184_ = v_b_167_;
v_isShared_185_ = v_isSharedCheck_229_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_snd_181_);
lean_inc(v_fst_182_);
lean_dec(v_b_167_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_229_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v_array_186_; lean_object* v_start_187_; lean_object* v_stop_188_; uint8_t v___x_189_; 
v_array_186_ = lean_ctor_get(v_snd_181_, 0);
v_start_187_ = lean_ctor_get(v_snd_181_, 1);
v_stop_188_ = lean_ctor_get(v_snd_181_, 2);
v___x_189_ = lean_nat_dec_lt(v_start_187_, v_stop_188_);
if (v___x_189_ == 0)
{
lean_object* v___x_191_; 
if (v_isShared_185_ == 0)
{
v___x_191_ = v___x_184_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_fst_182_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_snd_181_);
v___x_191_ = v_reuseFailAlloc_193_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
uint8_t v_tag_192_; 
v_tag_192_ = 0;
struct lean_results_1 _res = {v___x_191_, v_tag_192_};
return _res;
}
}
else
{
lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_225_; 
lean_inc(v_stop_188_);
lean_inc(v_start_187_);
lean_inc_ref(v_array_186_);
v_isSharedCheck_225_ = !lean_is_exclusive(v_snd_181_);
if (v_isSharedCheck_225_ == 0)
{
lean_object* v_unused_226_; lean_object* v_unused_227_; lean_object* v_unused_228_; 
v_unused_226_ = lean_ctor_get(v_snd_181_, 2);
lean_dec(v_unused_226_);
v_unused_227_ = lean_ctor_get(v_snd_181_, 1);
lean_dec(v_unused_227_);
v_unused_228_ = lean_ctor_get(v_snd_181_, 0);
lean_dec(v_unused_228_);
v___x_195_ = v_snd_181_;
v_isShared_196_ = v_isSharedCheck_225_;
goto v_resetjp_194_;
}
else
{
lean_dec(v_snd_181_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_225_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v_a_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_202_; 
v_a_197_ = lean_array_uget_borrowed(v_as_164_, v_i_166_);
v___x_198_ = lean_array_fget(v_array_186_, v_start_187_);
v___x_199_ = lean_unsigned_to_nat(1u);
v___x_200_ = lean_nat_add(v_start_187_, v___x_199_);
lean_dec(v_start_187_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 1, v___x_200_);
v___x_202_ = v___x_195_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v_array_186_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v___x_200_);
lean_ctor_set(v_reuseFailAlloc_224_, 2, v_stop_188_);
v___x_202_ = v_reuseFailAlloc_224_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
lean_object* v___y_203_; uint8_t v___y_204_; 
lean_inc(v_a_197_);
{
struct lean_results_1 _res = l_Lean_Meta_isProof(v_a_197_, v___y_168_, v___y_169_, v___y_170_, v___y_171_);
v___y_203_ = _res.v0;
v___y_204_ = _res.v1;
}
if (v___y_204_ == 0)
{
uint8_t v___x_205_; 
v___x_205_ = lean_unbox(v___y_203_);
lean_dec(v___y_203_);
if (v___x_205_ == 0)
{
lean_object* v___x_206_; lean_object* v___y_207_; uint8_t v___y_208_; 
v___x_206_ = l_Lean_Expr_fvarId_x21(v_a_197_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_206_, v___y_168_, v___y_170_, v___y_171_);
v___y_207_ = _res.v0;
v___y_208_ = _res.v1;
}
if (v___y_208_ == 0)
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___y_211_; uint8_t v___y_212_; 
v___x_209_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__1___closed__0));
v___x_210_ = lean_name_append_after(v___y_207_, v___x_209_);
lean_inc(v_a_197_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqHEq(v_a_197_, v___x_198_, v___y_168_, v___y_169_, v___y_170_, v___y_171_);
v___y_211_ = _res.v0;
v___y_212_ = _res.v1;
}
if (v___y_212_ == 0)
{
uint8_t v___x_213_; lean_object* v___x_214_; lean_object* v___x_216_; 
v___x_213_ = 0;
v___x_214_ = l_Lean_mkForall(v___x_210_, v___x_213_, v___y_211_, v_fst_182_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 1, v___x_202_);
lean_ctor_set(v___x_184_, 0, v___x_214_);
v___x_216_ = v___x_184_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_214_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v___x_202_);
v___x_216_ = v_reuseFailAlloc_217_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
v_a_174_ = v___x_216_;
goto v___jp_173_;
}
}
else
{
uint8_t v_tag_218_; 
lean_dec(v___x_210_);
lean_dec_ref(v___x_202_);
lean_del_object(v___x_184_);
lean_dec(v_fst_182_);
v_tag_218_ = 1;
struct lean_results_1 _res = {v___y_211_, v_tag_218_};
return _res;
}
}
else
{
uint8_t v_tag_219_; 
lean_dec_ref(v___x_202_);
lean_dec(v___x_198_);
lean_del_object(v___x_184_);
lean_dec(v_fst_182_);
v_tag_219_ = 1;
struct lean_results_1 _res = {v___y_207_, v_tag_219_};
return _res;
}
}
else
{
lean_object* v___x_221_; 
lean_dec(v___x_198_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 1, v___x_202_);
v___x_221_ = v___x_184_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v_fst_182_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v___x_202_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
v_a_174_ = v___x_221_;
goto v___jp_173_;
}
}
}
else
{
uint8_t v_tag_223_; 
lean_dec_ref(v___x_202_);
lean_dec(v___x_198_);
lean_del_object(v___x_184_);
lean_dec(v_fst_182_);
v_tag_223_ = 1;
struct lean_results_1 _res = {v___y_203_, v_tag_223_};
return _res;
}
}
}
}
}
}
v___jp_173_:
{
size_t v___x_175_; size_t v___x_176_; 
v___x_175_ = ((size_t)1ULL);
v___x_176_ = lean_usize_add(v_i_166_, v___x_175_);
v_i_166_ = v___x_176_;
v_b_167_ = v_a_174_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__1___boxed(lean_object* v_as_230_, lean_object* v_sz_231_, lean_object* v_i_232_, lean_object* v_b_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_){
_start:
{
size_t v_sz_boxed_239_; size_t v_i_boxed_240_; lean_object* v_res_241_; 
v_sz_boxed_239_ = lean_unbox_usize(v_sz_231_);
lean_dec(v_sz_231_);
v_i_boxed_240_ = lean_unbox_usize(v_i_232_);
lean_dec(v_i_232_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__1(v_as_230_, v_sz_boxed_239_, v_i_boxed_240_, v_b_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_);
v_res_241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_241_, 0, _res.v0);
}
lean_dec(v___y_237_);
lean_dec_ref(v___y_236_);
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
lean_dec_ref(v_as_230_);
return v_res_241_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__0(lean_object* v___x_242_, size_t v_sz_243_, size_t v___x_244_, lean_object* v___x_245_, lean_object* v_P_246_, lean_object* v_xs1_247_, lean_object* v_fields1_248_, lean_object* v_xs2_249_, lean_object* v_fields2_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_){
_start:
{
lean_object* v___y_256_; uint8_t v___y_257_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__1(v___x_242_, v_sz_243_, v___x_244_, v___x_245_, v___y_251_, v___y_252_, v___y_253_, v___y_254_);
v___y_256_ = _res.v0;
v___y_257_ = _res.v1;
}
if (v___y_257_ == 0)
{
lean_object* v_fst_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; uint8_t v___x_267_; uint8_t v___x_268_; lean_object* v___y_269_; uint8_t v___y_270_; 
v_fst_258_ = lean_ctor_get(v___y_256_, 0);
lean_inc(v_fst_258_);
lean_dec(v___y_256_);
v___x_259_ = lean_unsigned_to_nat(1u);
v___x_260_ = lean_mk_empty_array_with_capacity(v___x_259_);
v___x_261_ = lean_array_push(v___x_260_, v_P_246_);
v___x_262_ = l_Array_append___redArg(v___x_261_, v_xs1_247_);
v___x_263_ = l_Array_append___redArg(v___x_262_, v_fields1_248_);
v___x_264_ = l_Array_append___redArg(v___x_263_, v_xs2_249_);
v___x_265_ = l_Array_append___redArg(v___x_264_, v_fields2_250_);
v___x_266_ = 0;
v___x_267_ = 1;
v___x_268_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_265_, v_fst_258_, v___x_266_, v___x_267_, v___x_266_, v___x_267_, v___x_268_, v___y_251_, v___y_252_, v___y_253_, v___y_254_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
lean_dec_ref(v___x_265_);
struct lean_results_1 _res = {v___y_269_, v___y_270_};
return _res;
}
else
{
uint8_t v_tag_271_; 
lean_dec_ref(v_P_246_);
v_tag_271_ = 1;
struct lean_results_1 _res = {v___y_256_, v_tag_271_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__0___boxed(lean_object* v___x_272_, lean_object* v_sz_273_, lean_object* v___x_274_, lean_object* v___x_275_, lean_object* v_P_276_, lean_object* v_xs1_277_, lean_object* v_fields1_278_, lean_object* v_xs2_279_, lean_object* v_fields2_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_){
_start:
{
size_t v_sz_boxed_286_; size_t v___x_3528__boxed_287_; lean_object* v_res_288_; 
v_sz_boxed_286_ = lean_unbox_usize(v_sz_273_);
lean_dec(v_sz_273_);
v___x_3528__boxed_287_ = lean_unbox_usize(v___x_274_);
lean_dec(v___x_274_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__0(v___x_272_, v_sz_boxed_286_, v___x_3528__boxed_287_, v___x_275_, v_P_276_, v_xs1_277_, v_fields1_278_, v_xs2_279_, v_fields2_280_, v___y_281_, v___y_282_, v___y_283_, v___y_284_);
v_res_288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_288_, 0, _res.v0);
}
lean_dec(v___y_284_);
lean_dec_ref(v___y_283_);
lean_dec(v___y_282_);
lean_dec_ref(v___y_281_);
lean_dec_ref(v_fields2_280_);
lean_dec_ref(v_xs2_279_);
lean_dec_ref(v_fields1_278_);
lean_dec_ref(v_xs1_277_);
lean_dec_ref(v___x_272_);
return v_res_288_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__1(lean_object* v_fields1_291_, lean_object* v_P_292_, lean_object* v_xs1_293_, lean_object* v_xs2_294_, lean_object* v_fields2_295_, lean_object* v_x_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; size_t v_sz_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___f_311_; 
lean_inc_ref_n(v_fields2_295_, 2);
v___x_302_ = l_Array_reverse___redArg(v_fields2_295_);
v___x_303_ = lean_unsigned_to_nat(0u);
v___x_304_ = lean_array_get_size(v___x_302_);
v___x_305_ = l_Array_toSubarray___redArg(v___x_302_, v___x_303_, v___x_304_);
lean_inc_ref(v_fields1_291_);
v___x_306_ = l_Array_reverse___redArg(v_fields1_291_);
lean_inc_ref(v_P_292_);
v___x_307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_307_, 0, v_P_292_);
lean_ctor_set(v___x_307_, 1, v___x_305_);
v_sz_308_ = lean_array_size(v___x_306_);
v___x_309_ = lean_box_usize(v_sz_308_);
v___x_310_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__1___boxed__const__1));
v___f_311_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_311_, 0, v___x_306_);
lean_closure_set(v___f_311_, 1, v___x_309_);
lean_closure_set(v___f_311_, 2, v___x_310_);
lean_closure_set(v___f_311_, 3, v___x_307_);
lean_closure_set(v___f_311_, 4, v_P_292_);
lean_closure_set(v___f_311_, 5, v_xs1_293_);
lean_closure_set(v___f_311_, 6, v_fields1_291_);
lean_closure_set(v___f_311_, 7, v_xs2_294_);
lean_closure_set(v___f_311_, 8, v_fields2_295_);
return l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___redArg(v_fields2_295_, v___f_311_, v___y_297_, v___y_298_, v___y_299_, v___y_300_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__1___boxed(lean_object* v_fields1_314_, lean_object* v_P_315_, lean_object* v_xs1_316_, lean_object* v_xs2_317_, lean_object* v_fields2_318_, lean_object* v_x_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
lean_object* v_res_325_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__1(v_fields1_314_, v_P_315_, v_xs1_316_, v_xs2_317_, v_fields2_318_, v_x_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec(v___y_321_);
lean_dec_ref(v___y_320_);
lean_dec_ref(v_x_319_);
return v_res_325_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__2(lean_object* v_fields1_326_, lean_object* v_P_327_, lean_object* v_xs1_328_, lean_object* v_xs2_329_, lean_object* v_t2_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v___f_336_; uint8_t v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
lean_inc_ref(v_xs2_329_);
v___f_336_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__1___boxed), 11, 4);
lean_closure_set(v___f_336_, 0, v_fields1_326_);
lean_closure_set(v___f_336_, 1, v_P_327_);
lean_closure_set(v___f_336_, 2, v_xs1_328_);
lean_closure_set(v___f_336_, 3, v_xs2_329_);
v___x_337_ = 0;
v___x_338_ = lean_box(v___x_337_);
v___x_339_ = lean_box(v___x_337_);
v___x_340_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___boxed), 10, 5);
lean_closure_set(v___x_340_, 0, lean_box(0));
lean_closure_set(v___x_340_, 1, v_t2_330_);
lean_closure_set(v___x_340_, 2, v___f_336_);
lean_closure_set(v___x_340_, 3, v___x_338_);
lean_closure_set(v___x_340_, 4, v___x_339_);
return l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___redArg(v_xs2_329_, v___x_340_, v___y_331_, v___y_332_, v___y_333_, v___y_334_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__2___boxed(lean_object* v_fields1_343_, lean_object* v_P_344_, lean_object* v_xs1_345_, lean_object* v_xs2_346_, lean_object* v_t2_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_){
_start:
{
lean_object* v_res_353_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__2(v_fields1_343_, v_P_344_, v_xs1_345_, v_xs2_346_, v_t2_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_);
v_res_353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_353_, 0, _res.v0);
}
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
lean_dec(v___y_349_);
lean_dec_ref(v___y_348_);
return v_res_353_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__3(lean_object* v_P_354_, lean_object* v_xs1_355_, lean_object* v_type_356_, lean_object* v___x_357_, lean_object* v_fields1_358_, lean_object* v_x_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
lean_object* v___f_365_; uint8_t v___x_366_; 
v___f_365_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__2___boxed), 10, 3);
lean_closure_set(v___f_365_, 0, v_fields1_358_);
lean_closure_set(v___f_365_, 1, v_P_354_);
lean_closure_set(v___f_365_, 2, v_xs1_355_);
v___x_366_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_type_356_, v___x_357_, v___f_365_, v___x_366_, v___x_366_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__3___boxed(lean_object* v_P_369_, lean_object* v_xs1_370_, lean_object* v_type_371_, lean_object* v___x_372_, lean_object* v_fields1_373_, lean_object* v_x_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_){
_start:
{
lean_object* v_res_380_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__3(v_P_369_, v_xs1_370_, v_type_371_, v___x_372_, v_fields1_373_, v_x_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_);
v_res_380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_380_, 0, _res.v0);
}
lean_dec(v___y_378_);
lean_dec_ref(v___y_377_);
lean_dec(v___y_376_);
lean_dec_ref(v___y_375_);
lean_dec_ref(v_x_374_);
return v_res_380_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__4(lean_object* v_P_381_, lean_object* v_type_382_, lean_object* v___x_383_, lean_object* v_xs1_384_, lean_object* v_t1_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
lean_object* v___f_391_; uint8_t v___x_392_; 
v___f_391_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__3___boxed), 11, 4);
lean_closure_set(v___f_391_, 0, v_P_381_);
lean_closure_set(v___f_391_, 1, v_xs1_384_);
lean_closure_set(v___f_391_, 2, v_type_382_);
lean_closure_set(v___f_391_, 3, v___x_383_);
v___x_392_ = 0;
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg(v_t1_385_, v___f_391_, v___x_392_, v___x_392_, v___y_386_, v___y_387_, v___y_388_, v___y_389_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__4___boxed(lean_object* v_P_395_, lean_object* v_type_396_, lean_object* v___x_397_, lean_object* v_xs1_398_, lean_object* v_t1_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_){
_start:
{
lean_object* v_res_405_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__4(v_P_395_, v_type_396_, v___x_397_, v_xs1_398_, v_t1_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_);
v_res_405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_405_, 0, _res.v0);
}
lean_dec(v___y_403_);
lean_dec_ref(v___y_402_);
lean_dec(v___y_401_);
lean_dec_ref(v___y_400_);
return v_res_405_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_406_; 
v___x_406_ = l_instMonadEIO___redArg();
return v___x_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1(lean_object* v_msg_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v_toApplicative_419_; lean_object* v___x_421_; uint8_t v_isShared_422_; uint8_t v_isSharedCheck_480_; 
v___x_417_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__0);
v___x_418_ = l_StateRefT_x27_instMonad___redArg(v___x_417_);
v_toApplicative_419_ = lean_ctor_get(v___x_418_, 0);
v_isSharedCheck_480_ = !lean_is_exclusive(v___x_418_);
if (v_isSharedCheck_480_ == 0)
{
lean_object* v_unused_481_; 
v_unused_481_ = lean_ctor_get(v___x_418_, 1);
lean_dec(v_unused_481_);
v___x_421_ = v___x_418_;
v_isShared_422_ = v_isSharedCheck_480_;
goto v_resetjp_420_;
}
else
{
lean_inc(v_toApplicative_419_);
lean_dec(v___x_418_);
v___x_421_ = lean_box(0);
v_isShared_422_ = v_isSharedCheck_480_;
goto v_resetjp_420_;
}
v_resetjp_420_:
{
lean_object* v_toFunctor_423_; lean_object* v_toSeq_424_; lean_object* v_toSeqLeft_425_; lean_object* v_toSeqRight_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_478_; 
v_toFunctor_423_ = lean_ctor_get(v_toApplicative_419_, 0);
v_toSeq_424_ = lean_ctor_get(v_toApplicative_419_, 2);
v_toSeqLeft_425_ = lean_ctor_get(v_toApplicative_419_, 3);
v_toSeqRight_426_ = lean_ctor_get(v_toApplicative_419_, 4);
v_isSharedCheck_478_ = !lean_is_exclusive(v_toApplicative_419_);
if (v_isSharedCheck_478_ == 0)
{
lean_object* v_unused_479_; 
v_unused_479_ = lean_ctor_get(v_toApplicative_419_, 1);
lean_dec(v_unused_479_);
v___x_428_ = v_toApplicative_419_;
v_isShared_429_ = v_isSharedCheck_478_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_toSeqRight_426_);
lean_inc(v_toSeqLeft_425_);
lean_inc(v_toSeq_424_);
lean_inc(v_toFunctor_423_);
lean_dec(v_toApplicative_419_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_478_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___f_430_; lean_object* v___f_431_; lean_object* v___f_432_; lean_object* v___f_433_; lean_object* v___x_434_; lean_object* v___f_435_; lean_object* v___f_436_; lean_object* v___f_437_; lean_object* v___x_439_; 
v___f_430_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__1));
v___f_431_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__2));
lean_inc_ref(v_toFunctor_423_);
v___f_432_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_432_, 0, v_toFunctor_423_);
v___f_433_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_433_, 0, v_toFunctor_423_);
v___x_434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_434_, 0, v___f_432_);
lean_ctor_set(v___x_434_, 1, v___f_433_);
v___f_435_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_435_, 0, v_toSeqRight_426_);
v___f_436_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_436_, 0, v_toSeqLeft_425_);
v___f_437_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_437_, 0, v_toSeq_424_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 4, v___f_435_);
lean_ctor_set(v___x_428_, 3, v___f_436_);
lean_ctor_set(v___x_428_, 2, v___f_437_);
lean_ctor_set(v___x_428_, 1, v___f_430_);
lean_ctor_set(v___x_428_, 0, v___x_434_);
v___x_439_ = v___x_428_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___x_434_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v___f_430_);
lean_ctor_set(v_reuseFailAlloc_477_, 2, v___f_437_);
lean_ctor_set(v_reuseFailAlloc_477_, 3, v___f_436_);
lean_ctor_set(v_reuseFailAlloc_477_, 4, v___f_435_);
v___x_439_ = v_reuseFailAlloc_477_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
lean_object* v___x_441_; 
if (v_isShared_422_ == 0)
{
lean_ctor_set(v___x_421_, 1, v___f_431_);
lean_ctor_set(v___x_421_, 0, v___x_439_);
v___x_441_ = v___x_421_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v___x_439_);
lean_ctor_set(v_reuseFailAlloc_476_, 1, v___f_431_);
v___x_441_ = v_reuseFailAlloc_476_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
lean_object* v___x_442_; lean_object* v_toApplicative_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_474_; 
v___x_442_ = l_StateRefT_x27_instMonad___redArg(v___x_441_);
v_toApplicative_443_ = lean_ctor_get(v___x_442_, 0);
v_isSharedCheck_474_ = !lean_is_exclusive(v___x_442_);
if (v_isSharedCheck_474_ == 0)
{
lean_object* v_unused_475_; 
v_unused_475_ = lean_ctor_get(v___x_442_, 1);
lean_dec(v_unused_475_);
v___x_445_ = v___x_442_;
v_isShared_446_ = v_isSharedCheck_474_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_toApplicative_443_);
lean_dec(v___x_442_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_474_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v_toFunctor_447_; lean_object* v_toSeq_448_; lean_object* v_toSeqLeft_449_; lean_object* v_toSeqRight_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_472_; 
v_toFunctor_447_ = lean_ctor_get(v_toApplicative_443_, 0);
v_toSeq_448_ = lean_ctor_get(v_toApplicative_443_, 2);
v_toSeqLeft_449_ = lean_ctor_get(v_toApplicative_443_, 3);
v_toSeqRight_450_ = lean_ctor_get(v_toApplicative_443_, 4);
v_isSharedCheck_472_ = !lean_is_exclusive(v_toApplicative_443_);
if (v_isSharedCheck_472_ == 0)
{
lean_object* v_unused_473_; 
v_unused_473_ = lean_ctor_get(v_toApplicative_443_, 1);
lean_dec(v_unused_473_);
v___x_452_ = v_toApplicative_443_;
v_isShared_453_ = v_isSharedCheck_472_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_toSeqRight_450_);
lean_inc(v_toSeqLeft_449_);
lean_inc(v_toSeq_448_);
lean_inc(v_toFunctor_447_);
lean_dec(v_toApplicative_443_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_472_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___f_454_; lean_object* v___f_455_; lean_object* v___f_456_; lean_object* v___f_457_; lean_object* v___x_458_; lean_object* v___f_459_; lean_object* v___f_460_; lean_object* v___f_461_; lean_object* v___x_463_; 
v___f_454_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__3));
v___f_455_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___closed__4));
lean_inc_ref(v_toFunctor_447_);
v___f_456_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_456_, 0, v_toFunctor_447_);
v___f_457_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_457_, 0, v_toFunctor_447_);
v___x_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_458_, 0, v___f_456_);
lean_ctor_set(v___x_458_, 1, v___f_457_);
v___f_459_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_459_, 0, v_toSeqRight_450_);
v___f_460_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_460_, 0, v_toSeqLeft_449_);
v___f_461_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_461_, 0, v_toSeq_448_);
if (v_isShared_453_ == 0)
{
lean_ctor_set(v___x_452_, 4, v___f_459_);
lean_ctor_set(v___x_452_, 3, v___f_460_);
lean_ctor_set(v___x_452_, 2, v___f_461_);
lean_ctor_set(v___x_452_, 1, v___f_454_);
lean_ctor_set(v___x_452_, 0, v___x_458_);
v___x_463_ = v___x_452_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v___x_458_);
lean_ctor_set(v_reuseFailAlloc_471_, 1, v___f_454_);
lean_ctor_set(v_reuseFailAlloc_471_, 2, v___f_461_);
lean_ctor_set(v_reuseFailAlloc_471_, 3, v___f_460_);
lean_ctor_set(v_reuseFailAlloc_471_, 4, v___f_459_);
v___x_463_ = v_reuseFailAlloc_471_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
lean_object* v___x_465_; 
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 1, v___f_455_);
lean_ctor_set(v___x_445_, 0, v___x_463_);
v___x_465_ = v___x_445_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v___x_463_);
lean_ctor_set(v_reuseFailAlloc_470_, 1, v___f_455_);
v___x_465_ = v_reuseFailAlloc_470_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_2626__overap_468_; lean_object* v___x_469_; 
v___x_466_ = lean_box(0);
v___x_467_ = l_instInhabitedOfMonad___redArg(v___x_465_, v___x_466_);
v___x_2626__overap_468_ = lean_panic_fn_borrowed(v___x_467_, v_msg_411_);
lean_dec(v___x_467_);
lean_inc(v___y_415_);
lean_inc_ref(v___y_414_);
lean_inc(v___y_413_);
lean_inc_ref(v___y_412_);
v___x_469_ = lean_apply_5(v___x_2626__overap_468_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_469_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_469_);
lean_dec_ref(v___x_469_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1___boxed(lean_object* v_msg_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
lean_object* v_res_488_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1(v_msg_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_);
v_res_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_488_, 0, _res.v0);
}
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
return v_res_488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0_spec__4(lean_object* v_msgData_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_){
_start:
{
lean_object* v___x_495_; lean_object* v_env_496_; uint8_t v___x_497_; lean_object* v_env_498_; lean_object* v___x_499_; lean_object* v_toCold_500_; lean_object* v_mctx_501_; lean_object* v_lctx_502_; lean_object* v_options_503_; lean_object* v___x_504_; lean_object* v___x_505_; uint8_t v_tag_506_; 
v___x_495_ = lean_st_ref_get(v___y_493_);
v_env_496_ = lean_ctor_get(v___x_495_, 0);
lean_inc_ref(v_env_496_);
lean_dec(v___x_495_);
v___x_497_ = 0;
v_env_498_ = l_Lean_Environment_setRecordingDeps(v_env_496_, v___x_497_);
v___x_499_ = lean_st_ref_get(v___y_491_);
v_toCold_500_ = lean_ctor_get(v___y_492_, 0);
v_mctx_501_ = lean_ctor_get(v___x_499_, 0);
lean_inc_ref(v_mctx_501_);
lean_dec(v___x_499_);
v_lctx_502_ = lean_ctor_get(v___y_490_, 2);
v_options_503_ = lean_ctor_get(v_toCold_500_, 2);
lean_inc_ref(v_options_503_);
lean_inc_ref(v_lctx_502_);
v___x_504_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_504_, 0, v_env_498_);
lean_ctor_set(v___x_504_, 1, v_mctx_501_);
lean_ctor_set(v___x_504_, 2, v_lctx_502_);
lean_ctor_set(v___x_504_, 3, v_options_503_);
v___x_505_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_505_, 0, v___x_504_);
lean_ctor_set(v___x_505_, 1, v_msgData_489_);
v_tag_506_ = 0;
struct lean_results_1 _res = {v___x_505_, v_tag_506_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0_spec__4___boxed(lean_object* v_msgData_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_){
_start:
{
lean_object* v_res_513_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0_spec__4(v_msgData_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
v_res_513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_513_, 0, _res.v0);
}
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec(v___y_509_);
lean_dec_ref(v___y_508_);
return v_res_513_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg(lean_object* v_msg_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_){
_start:
{
lean_object* v_ref_520_; lean_object* v___y_521_; uint8_t v___y_522_; lean_object* v___x_523_; uint8_t v_tag_524_; 
v_ref_520_ = lean_ctor_get(v___y_517_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0_spec__4(v_msg_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_);
v___y_521_ = _res.v0;
v___y_522_ = _res.v1;
}
lean_inc(v_ref_520_);
v___x_523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_523_, 0, v_ref_520_);
lean_ctor_set(v___x_523_, 1, v___y_521_);
v_tag_524_ = 1;
struct lean_results_1 _res = {v___x_523_, v_tag_524_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg___boxed(lean_object* v_msg_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_){
_start:
{
lean_object* v_res_531_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg(v_msg_525_, v___y_526_, v___y_527_, v___y_528_, v___y_529_);
v_res_531_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_531_, 0, _res.v0);
}
lean_dec(v___y_529_);
lean_dec_ref(v___y_528_);
lean_dec(v___y_527_);
lean_dec_ref(v___y_526_);
return v_res_531_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__1(void){
_start:
{
lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_533_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__0));
v___x_534_ = l_Lean_stringToMessageData(v___x_533_);
return v___x_534_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__3(void){
_start:
{
lean_object* v___x_536_; lean_object* v___x_537_; 
v___x_536_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__2));
v___x_537_ = l_Lean_stringToMessageData(v___x_536_);
return v___x_537_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__7(void){
_start:
{
lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_541_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__6));
v___x_542_ = lean_unsigned_to_nat(11u);
v___x_543_ = lean_unsigned_to_nat(122u);
v___x_544_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__5));
v___x_545_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__4));
v___x_546_ = l_mkPanicMessageWithDecl(v___x_545_, v___x_544_, v___x_543_, v___x_542_, v___x_541_);
return v___x_546_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0(lean_object* v_constName_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_){
_start:
{
lean_object* v___x_562_; lean_object* v_env_563_; uint8_t v___x_564_; lean_object* v___x_565_; 
v___x_562_ = lean_st_ref_get(v___y_551_);
v_env_563_ = lean_ctor_get(v___x_562_, 0);
lean_inc_ref(v_env_563_);
lean_dec(v___x_562_);
v___x_564_ = 0;
v___x_565_ = l_Lean_Environment_findAsync_x3f(v_env_563_, v_constName_547_, v___x_564_);
lean_dec_ref(v_env_563_);
if (lean_obj_tag(v___x_565_) == 1)
{
lean_object* v_val_566_; uint8_t v_kind_567_; 
v_val_566_ = lean_ctor_get(v___x_565_, 0);
lean_inc(v_val_566_);
lean_dec_ref_known(v___x_565_, 1);
v_kind_567_ = lean_ctor_get_uint8(v_val_566_, sizeof(void*)*3);
if (v_kind_567_ == 6)
{
lean_object* v___x_568_; 
v___x_568_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_566_);
if (lean_ptr_tag(v___x_568_) == 6)
{
lean_object* v_val_569_; uint8_t v_tag_570_; 
lean_dec(v_constName_547_);
v_val_569_ = lean_ctor_get(v___x_568_, 0);
lean_inc_ref(v_val_569_);
lean_dec_ref_known(v___x_568_, 1);
v_tag_570_ = 0;
struct lean_results_1 _res = {v_val_569_, v_tag_570_};
return _res;
}
else
{
lean_object* v___x_571_; lean_object* v___y_572_; uint8_t v___y_573_; 
lean_dec_ref(v___x_568_);
v___x_571_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__7, &l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__7_once, _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__7);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__1(v___x_571_, v___y_548_, v___y_549_, v___y_550_, v___y_551_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
if (v___y_573_ == 0)
{
if (!lean_is_scalar(v___y_572_))
{
lean_object* v_val_574_; uint8_t v_tag_575_; 
lean_dec(v_constName_547_);
v_val_574_ = lean_ctor_get(v___y_572_, 0);
lean_inc(v_val_574_);
lean_dec_ref_known(v___y_572_, 1);
v_tag_575_ = 0;
struct lean_results_1 _res = {v_val_574_, v_tag_575_};
return _res;
}
else
{
goto v___jp_553_;
}
}
else
{
uint8_t v_tag_576_; 
lean_dec(v_constName_547_);
v_tag_576_ = 1;
struct lean_results_1 _res = {v___y_572_, v_tag_576_};
return _res;
}
}
}
else
{
lean_dec(v_val_566_);
goto v___jp_553_;
}
}
else
{
lean_dec(v___x_565_);
goto v___jp_553_;
}
v___jp_553_:
{
lean_object* v___x_554_; uint8_t v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_554_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__1);
v___x_555_ = 0;
v___x_556_ = l_Lean_MessageData_ofConstName(v_constName_547_, v___x_555_);
v___x_557_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_557_, 0, v___x_554_);
lean_ctor_set(v___x_557_, 1, v___x_556_);
v___x_558_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__3, &l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__3);
v___x_559_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_559_, 0, v___x_557_);
lean_ctor_set(v___x_559_, 1, v___x_558_);
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg(v___x_559_, v___y_548_, v___y_549_, v___y_550_, v___y_551_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___boxed(lean_object* v_constName_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_){
_start:
{
lean_object* v_res_583_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0(v_constName_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg(lean_object* v_P_584_, lean_object* v_ctorName_585_, lean_object* v_a_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_){
_start:
{
lean_object* v___y_591_; uint8_t v___y_592_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0(v_ctorName_585_, v_a_586_, v_a_587_, v_a_588_, v_a_589_);
v___y_591_ = _res.v0;
v___y_592_ = _res.v1;
}
if (v___y_592_ == 0)
{
lean_object* v_toConstantVal_593_; lean_object* v_numParams_594_; lean_object* v_type_595_; lean_object* v___x_596_; lean_object* v___f_597_; uint8_t v___x_598_; 
v_toConstantVal_593_ = lean_ctor_get(v___y_591_, 0);
lean_inc_ref(v_toConstantVal_593_);
v_numParams_594_ = lean_ctor_get(v___y_591_, 3);
lean_inc(v_numParams_594_);
lean_dec(v___y_591_);
v_type_595_ = lean_ctor_get(v_toConstantVal_593_, 2);
lean_inc_ref_n(v_type_595_, 2);
lean_dec_ref(v_toConstantVal_593_);
v___x_596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_596_, 0, v_numParams_594_);
lean_inc_ref(v___x_596_);
v___f_597_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___lam__4___boxed), 10, 3);
lean_closure_set(v___f_597_, 0, v_P_584_);
lean_closure_set(v___f_597_, 1, v_type_595_);
lean_closure_set(v___f_597_, 2, v___x_596_);
v___x_598_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_type_595_, v___x_596_, v___f_597_, v___x_598_, v___x_598_, v_a_586_, v_a_587_, v_a_588_, v_a_589_);
}
else
{
uint8_t v_tag_601_; 
lean_dec_ref(v_P_584_);
v_tag_601_ = 1;
struct lean_results_1 _res = {v___y_591_, v_tag_601_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg___boxed(lean_object* v_P_602_, lean_object* v_ctorName_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_){
_start:
{
lean_object* v_res_609_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg(v_P_602_, v_ctorName_603_, v_a_604_, v_a_605_, v_a_606_, v_a_607_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec(v_a_607_);
lean_dec_ref(v_a_606_);
lean_dec(v_a_605_);
lean_dec_ref(v_a_604_);
return v_res_609_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0(lean_object* v_00_u03b1_610_, lean_object* v_msg_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_){
_start:
{
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg(v_msg_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___boxed(lean_object* v_00_u03b1_619_, lean_object* v_msg_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v_res_626_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0(v_00_u03b1_619_, v_msg_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_);
v_res_626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_626_, 0, _res.v0);
}
lean_dec(v___y_624_);
lean_dec_ref(v___y_623_);
lean_dec(v___y_622_);
lean_dec_ref(v___y_621_);
return v_res_626_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__spec__0(lean_object* v_name_627_, lean_object* v_decl_628_, lean_object* v_ref_629_){
_start:
{
lean_object* v_defValue_631_; lean_object* v_descr_632_; lean_object* v_deprecation_x3f_633_; lean_object* v___x_634_; uint8_t v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; 
v_defValue_631_ = lean_ctor_get(v_decl_628_, 0);
v_descr_632_ = lean_ctor_get(v_decl_628_, 1);
v_deprecation_x3f_633_ = lean_ctor_get(v_decl_628_, 2);
v___x_634_ = lean_alloc_ctor(1, 0, 1);
v___x_635_ = lean_unbox(v_defValue_631_);
lean_ctor_set_uint8(v___x_634_, 0, v___x_635_);
lean_inc(v_deprecation_x3f_633_);
lean_inc_ref(v_descr_632_);
lean_inc_n(v_name_627_, 2);
v___x_636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_636_, 0, v_name_627_);
lean_ctor_set(v___x_636_, 1, v_ref_629_);
lean_ctor_set(v___x_636_, 2, v___x_634_);
lean_ctor_set(v___x_636_, 3, v_descr_632_);
lean_ctor_set(v___x_636_, 4, v_deprecation_x3f_633_);
v___x_637_ = lean_register_option(v_name_627_, v___x_636_);
if (lean_ptr_tag(v___x_637_) == 0)
{
lean_object* v___x_638_; uint8_t v_tag_639_; 
lean_dec_ref_known(v___x_637_, 1);
lean_inc(v_defValue_631_);
v___x_638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_638_, 0, v_name_627_);
lean_ctor_set(v___x_638_, 1, v_defValue_631_);
v_tag_639_ = 0;
struct lean_results_1 _res = {v___x_638_, v_tag_639_};
return _res;
}
else
{
lean_object* v_a_640_; uint8_t v_tag_641_; 
lean_dec(v_name_627_);
v_a_640_ = lean_ctor_get(v___x_637_, 0);
lean_inc(v_a_640_);
lean_dec_ref_known(v___x_637_, 1);
v_tag_641_ = 1;
struct lean_results_1 _res = {v_a_640_, v_tag_641_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_642_, lean_object* v_decl_643_, lean_object* v_ref_644_, lean_object* v_a_645_){
_start:
{
lean_object* v_res_646_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__spec__0(v_name_642_, v_decl_643_, v_ref_644_);
v_res_646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_646_, 0, _res.v0);
}
lean_dec_ref(v_decl_643_);
return v_res_646_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; 
v___x_691_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_));
v___x_692_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_));
v___x_693_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4__spec__0(v___x_691_, v___x_692_, v___x_693_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4____boxed(lean_object* v_a_696_){
_start:
{
lean_object* v_res_697_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4_();
v_res_697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_697_, 0, _res.v0);
}
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionTypeName(lean_object* v_indName_699_){
_start:
{
lean_object* v___x_700_; lean_object* v___x_701_; 
v___x_700_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionTypeName___closed__0));
v___x_701_ = l_Lean_Name_str___override(v_indName_699_, v___x_700_);
return v___x_701_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__0(lean_object* v_opts_702_, lean_object* v_opt_703_){
_start:
{
lean_object* v_name_704_; lean_object* v_defValue_705_; lean_object* v_map_706_; lean_object* v___x_707_; 
v_name_704_ = lean_ctor_get(v_opt_703_, 0);
v_defValue_705_ = lean_ctor_get(v_opt_703_, 1);
v_map_706_ = lean_ctor_get(v_opts_702_, 0);
v___x_707_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_706_, v_name_704_);
if (!lean_is_scalar(v___x_707_))
{
lean_object* v_val_709_; 
v_val_709_ = lean_ctor_get(v___x_707_, 0);
lean_inc(v_val_709_);
lean_dec_ref_known(v___x_707_, 1);
if (lean_obj_tag(v_val_709_) == 1)
{
uint8_t v_v_710_; 
v_v_710_ = lean_ctor_get_uint8(v_val_709_, 0);
lean_dec_ref_known(v_val_709_, 0);
return v_v_710_;
}
else
{
uint8_t v___x_711_; 
lean_dec(v_val_709_);
v___x_711_ = lean_unbox(v_defValue_705_);
return v___x_711_;
}
}
else
{
uint8_t v___x_708_; 
v___x_708_ = lean_unbox(v_defValue_705_);
return v___x_708_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__0___boxed(lean_object* v_opts_712_, lean_object* v_opt_713_){
_start:
{
uint8_t v_res_714_; lean_object* v_r_715_; 
v_res_714_ = l_Lean_Option_get___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__0(v_opts_712_, v_opt_713_);
lean_dec_ref(v_opt_713_);
lean_dec_ref(v_opts_712_);
v_r_715_ = lean_box(v_res_714_);
return v_r_715_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1___redArg(lean_object* v_constName_716_, uint8_t v_skipRealize_717_, lean_object* v___y_718_){
_start:
{
lean_object* v___x_720_; lean_object* v_env_721_; uint8_t v___x_722_; uint8_t v_tag_723_; lean_object* v___x_724_; 
v___x_720_ = lean_st_ref_get(v___y_718_);
v_env_721_ = lean_ctor_get(v___x_720_, 0);
lean_inc_ref(v_env_721_);
lean_dec(v___x_720_);
v___x_722_ = l_Lean_Environment_contains(v_env_721_, v_constName_716_, v_skipRealize_717_);
lean_dec_ref(v_env_721_);
v_tag_723_ = 0;
v___x_724_ = lean_box(v___x_722_);
struct lean_results_1 _res = {v___x_724_, v_tag_723_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1___redArg___boxed(lean_object* v_constName_725_, lean_object* v_skipRealize_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
uint8_t v_skipRealize_boxed_729_; lean_object* v_res_730_; 
v_skipRealize_boxed_729_ = lean_unbox(v_skipRealize_726_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1___redArg(v_constName_725_, v_skipRealize_boxed_729_, v___y_727_);
v_res_730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_730_, 0, _res.v0);
}
lean_dec(v___y_727_);
lean_dec(v_constName_725_);
return v_res_730_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1(lean_object* v_constName_731_, uint8_t v_skipRealize_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
return l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1___redArg(v_constName_731_, v_skipRealize_732_, v___y_736_);
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1___boxed(lean_object* v_constName_740_, lean_object* v_skipRealize_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_){
_start:
{
uint8_t v_skipRealize_boxed_747_; lean_object* v_res_748_; 
v_skipRealize_boxed_747_ = lean_unbox(v_skipRealize_741_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1(v_constName_740_, v_skipRealize_boxed_747_, v___y_742_, v___y_743_, v___y_744_, v___y_745_);
v_res_748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_748_, 0, _res.v0);
}
lean_dec(v___y_745_);
lean_dec_ref(v___y_744_);
lean_dec(v___y_743_);
lean_dec_ref(v___y_742_);
lean_dec(v_constName_740_);
return v_res_748_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear(lean_object* v_indName_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_){
_start:
{
lean_object* v___x_760_; lean_object* v___x_761_; uint8_t v___x_762_; 
v___x_760_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_757_);
v___x_761_ = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_backward_linearNoConfusionType;
v___x_762_ = l_Lean_Option_get___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__0(v___x_760_, v___x_761_);
lean_dec_ref(v___x_760_);
if (v___x_762_ == 0)
{
uint8_t v_tag_763_; lean_object* v___x_764_; 
lean_dec(v_indName_754_);
v_tag_763_ = 0;
v___x_764_ = lean_box(v___x_762_);
struct lean_results_1 _res = {v___x_764_, v_tag_763_};
return _res;
}
else
{
lean_object* v___x_765_; lean_object* v___y_766_; uint8_t v___y_767_; uint8_t v___x_768_; 
v___x_765_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___closed__2));
{
struct lean_results_1 _res = l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1___redArg(v___x_765_, v___x_762_, v_a_758_);
v___y_766_ = _res.v0;
v___y_767_ = _res.v1;
}
v___x_768_ = lean_unbox(v___y_766_);
if (v___x_768_ == 0)
{
lean_dec(v_indName_754_);
struct lean_results_1 _res = {v___y_766_, v___y_767_};
return _res;
}
else
{
lean_object* v___x_769_; lean_object* v___y_770_; uint8_t v___y_771_; uint8_t v___x_772_; 
lean_dec(v___y_766_);
v___x_769_ = l_Lean_mkCtorElimName(v_indName_754_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1___redArg(v___x_769_, v___x_762_, v_a_758_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
lean_dec(v___x_769_);
v___x_772_ = lean_unbox(v___y_770_);
if (v___x_772_ == 0)
{
struct lean_results_1 _res = {v___y_770_, v___y_771_};
return _res;
}
else
{
uint8_t v_tag_773_; lean_object* v___x_774_; 
lean_dec(v___y_770_);
v_tag_773_ = 0;
v___x_774_ = lean_box(v___x_762_);
struct lean_results_1 _res = {v___x_774_, v_tag_773_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear___boxed(lean_object* v_indName_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_){
_start:
{
lean_object* v_res_781_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear(v_indName_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
v_res_781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_781_, 0, _res.v0);
}
lean_dec(v_a_779_);
lean_dec_ref(v_a_778_);
lean_dec(v_a_777_);
lean_dec_ref(v_a_776_);
return v_res_781_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__0(lean_object* v_then_782_, lean_object* v_h_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_){
_start:
{
lean_object* v___x_789_; 
lean_inc(v___y_787_);
lean_inc_ref(v___y_786_);
lean_inc(v___y_785_);
lean_inc_ref(v___y_784_);
lean_inc_ref(v_h_783_);
v___x_789_ = lean_apply_6(v_then_782_, v_h_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, lean_box(0));
if (lean_ptr_tag(v___x_789_) == 0)
{
lean_object* v_a_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; uint8_t v___x_794_; uint8_t v___x_795_; uint8_t v___x_796_; lean_object* v___y_797_; uint8_t v___y_798_; 
v_a_790_ = lean_ctor_get(v___x_789_, 0);
lean_inc(v_a_790_);
lean_dec_ref_known(v___x_789_, 1);
v___x_791_ = lean_unsigned_to_nat(1u);
v___x_792_ = lean_mk_empty_array_with_capacity(v___x_791_);
v___x_793_ = lean_array_push(v___x_792_, v_h_783_);
v___x_794_ = 0;
v___x_795_ = 1;
v___x_796_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_793_, v_a_790_, v___x_794_, v___x_795_, v___x_794_, v___x_795_, v___x_796_, v___y_784_, v___y_785_, v___y_786_, v___y_787_);
v___y_797_ = _res.v0;
v___y_798_ = _res.v1;
}
lean_dec_ref(v___x_793_);
struct lean_results_1 _res = {v___y_797_, v___y_798_};
return _res;
}
else
{
lean_dec_ref(v_h_783_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_789_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_789_);
lean_dec_ref(v___x_789_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__0___boxed(lean_object* v_then_799_, lean_object* v_h_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_){
_start:
{
lean_object* v_res_806_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__0(v_then_799_, v_h_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_);
v_res_806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_806_, 0, _res.v0);
}
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
return v_res_806_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__1(lean_object* v_else_807_, lean_object* v_h_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_){
_start:
{
lean_object* v___x_814_; 
lean_inc(v___y_812_);
lean_inc_ref(v___y_811_);
lean_inc(v___y_810_);
lean_inc_ref(v___y_809_);
lean_inc_ref(v_h_808_);
v___x_814_ = lean_apply_6(v_else_807_, v_h_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_, lean_box(0));
if (lean_ptr_tag(v___x_814_) == 0)
{
lean_object* v_a_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; uint8_t v___x_819_; uint8_t v___x_820_; uint8_t v___x_821_; lean_object* v___y_822_; uint8_t v___y_823_; 
v_a_815_ = lean_ctor_get(v___x_814_, 0);
lean_inc(v_a_815_);
lean_dec_ref_known(v___x_814_, 1);
v___x_816_ = lean_unsigned_to_nat(1u);
v___x_817_ = lean_mk_empty_array_with_capacity(v___x_816_);
v___x_818_ = lean_array_push(v___x_817_, v_h_808_);
v___x_819_ = 0;
v___x_820_ = 1;
v___x_821_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_818_, v_a_815_, v___x_819_, v___x_820_, v___x_819_, v___x_820_, v___x_821_, v___y_809_, v___y_810_, v___y_811_, v___y_812_);
v___y_822_ = _res.v0;
v___y_823_ = _res.v1;
}
lean_dec_ref(v___x_818_);
struct lean_results_1 _res = {v___y_822_, v___y_823_};
return _res;
}
else
{
lean_dec_ref(v_h_808_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_814_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_814_);
lean_dec_ref(v___x_814_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__1___boxed(lean_object* v_else_824_, lean_object* v_h_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_){
_start:
{
lean_object* v_res_831_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__1(v_else_824_, v_h_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_);
v_res_831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_831_, 0, _res.v0);
}
lean_dec(v___y_829_);
lean_dec_ref(v___y_828_);
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
return v_res_831_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg___lam__0(lean_object* v_k_832_, lean_object* v_b_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
lean_object* v___x_839_; 
lean_inc(v___y_837_);
lean_inc_ref(v___y_836_);
lean_inc(v___y_835_);
lean_inc_ref(v___y_834_);
v___x_839_ = lean_apply_6(v_k_832_, v_b_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_839_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_839_);
lean_dec_ref(v___x_839_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_840_, lean_object* v_b_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
lean_object* v_res_847_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg___lam__0(v_k_840_, v_b_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_);
v_res_847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_847_, 0, _res.v0);
}
lean_dec(v___y_845_);
lean_dec_ref(v___y_844_);
lean_dec(v___y_843_);
lean_dec_ref(v___y_842_);
return v_res_847_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg(lean_object* v_name_848_, uint8_t v_bi_849_, lean_object* v_type_850_, lean_object* v_k_851_, uint8_t v_kind_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
lean_object* v___f_858_; lean_object* v___y_859_; uint8_t v___y_860_; 
v___f_858_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_858_, 0, v_k_851_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_848_, v_bi_849_, v_type_850_, v___f_858_, v_kind_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_);
v___y_859_ = _res.v0;
v___y_860_ = _res.v1;
}
if (v___y_860_ == 0)
{
uint8_t v_tag_861_; 
v_tag_861_ = 0;
struct lean_results_1 _res = {v___y_859_, v_tag_861_};
return _res;
}
else
{
uint8_t v_tag_862_; 
v_tag_862_ = 1;
struct lean_results_1 _res = {v___y_859_, v_tag_862_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg___boxed(lean_object* v_name_863_, lean_object* v_bi_864_, lean_object* v_type_865_, lean_object* v_k_866_, lean_object* v_kind_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
uint8_t v_bi_boxed_873_; uint8_t v_kind_boxed_874_; lean_object* v_res_875_; 
v_bi_boxed_873_ = lean_unbox(v_bi_864_);
v_kind_boxed_874_ = lean_unbox(v_kind_867_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg(v_name_863_, v_bi_boxed_873_, v_type_865_, v_k_866_, v_kind_boxed_874_, v___y_868_, v___y_869_, v___y_870_, v___y_871_);
v_res_875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_875_, 0, _res.v0);
}
lean_dec(v___y_871_);
lean_dec_ref(v___y_870_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
return v_res_875_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(lean_object* v_name_876_, lean_object* v_type_877_, lean_object* v_k_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_){
_start:
{
uint8_t v___x_884_; uint8_t v___x_885_; 
v___x_884_ = 0;
v___x_885_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg(v_name_876_, v___x_884_, v_type_877_, v_k_878_, v___x_885_, v___y_879_, v___y_880_, v___y_881_, v___y_882_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg___boxed(lean_object* v_name_888_, lean_object* v_type_889_, lean_object* v_k_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_){
_start:
{
lean_object* v_res_896_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v_name_888_, v_type_889_, v_k_890_, v___y_891_, v___y_892_, v___y_893_, v___y_894_);
v_res_896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_896_, 0, _res.v0);
}
lean_dec(v___y_894_);
lean_dec_ref(v___y_893_);
lean_dec(v___y_892_);
lean_dec_ref(v___y_891_);
return v_res_896_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__1(void){
_start:
{
lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_899_ = lean_unsigned_to_nat(1u);
v___x_900_ = l_Lean_Level_ofNat(v___x_899_);
return v___x_900_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__2(void){
_start:
{
lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_901_ = lean_box(0);
v___x_902_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__1, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__1_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__1);
v___x_903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_903_, 0, v___x_902_);
lean_ctor_set(v___x_903_, 1, v___x_901_);
return v___x_903_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__3(void){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_904_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__2, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__2_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__2);
v___x_905_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__0));
v___x_906_ = l_Lean_mkConst(v___x_905_, v___x_904_);
return v___x_906_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__6(void){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; 
v___x_910_ = lean_box(0);
v___x_911_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__5));
v___x_912_ = l_Lean_mkConst(v___x_911_, v___x_910_);
return v___x_912_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__11(void){
_start:
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; 
v___x_920_ = lean_box(0);
v___x_921_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__10));
v___x_922_ = l_Lean_mkConst(v___x_921_, v___x_920_);
return v___x_922_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq(lean_object* v_P_926_, lean_object* v_e1_927_, lean_object* v_e2_928_, lean_object* v_then_929_, lean_object* v_else_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_){
_start:
{
lean_object* v___f_936_; lean_object* v___f_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v_heq_941_; lean_object* v___y_942_; uint8_t v___y_943_; 
v___f_936_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__0___boxed), 7, 1);
lean_closure_set(v___f_936_, 0, v_then_929_);
v___f_937_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___lam__1___boxed), 7, 1);
lean_closure_set(v___f_937_, 0, v_else_930_);
v___x_938_ = lean_box(0);
v___x_939_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__3, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__3_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__3);
v___x_940_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__6, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__6_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__6);
lean_inc_ref(v_e2_928_);
lean_inc_ref(v_e1_927_);
v_heq_941_ = l_Lean_mkApp3(v___x_939_, v___x_940_, v_e1_927_, v_e2_928_);
lean_inc_ref(v_P_926_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_P_926_, v_a_931_, v_a_932_, v_a_933_, v_a_934_);
v___y_942_ = _res.v0;
v___y_943_ = _res.v1;
}
if (v___y_943_ == 0)
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___y_951_; uint8_t v___y_952_; 
v___x_944_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__8));
v___x_945_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_945_, 0, v___y_942_);
lean_ctor_set(v___x_945_, 1, v___x_938_);
v___x_946_ = l_Lean_mkConst(v___x_944_, v___x_945_);
v___x_947_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__11, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__11_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__11);
v___x_948_ = l_Lean_mkAppB(v___x_947_, v_e1_927_, v_e2_928_);
lean_inc_ref_n(v_heq_941_, 2);
v___x_949_ = l_Lean_mkApp3(v___x_946_, v_P_926_, v_heq_941_, v___x_948_);
v___x_950_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__13));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_950_, v_heq_941_, v___f_936_, v_a_931_, v_a_932_, v_a_933_, v_a_934_);
v___y_951_ = _res.v0;
v___y_952_ = _res.v1;
}
if (v___y_952_ == 0)
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___y_955_; uint8_t v___y_956_; 
v___x_953_ = l_Lean_Expr_app___override(v___x_949_, v___y_951_);
v___x_954_ = l_Lean_mkNot(v_heq_941_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_950_, v___x_954_, v___f_937_, v_a_931_, v_a_932_, v_a_933_, v_a_934_);
v___y_955_ = _res.v0;
v___y_956_ = _res.v1;
}
if (v___y_956_ == 0)
{
lean_object* v___x_957_; uint8_t v_tag_958_; 
v___x_957_ = l_Lean_Expr_app___override(v___x_953_, v___y_955_);
v_tag_958_ = 0;
struct lean_results_1 _res = {v___x_957_, v_tag_958_};
return _res;
}
else
{
lean_dec_ref(v___x_953_);
struct lean_results_1 _res = {v___y_955_, v___y_956_};
return _res;
}
}
else
{
lean_dec_ref(v___x_949_);
lean_dec_ref(v_heq_941_);
lean_dec_ref(v___f_937_);
struct lean_results_1 _res = {v___y_951_, v___y_952_};
return _res;
}
}
else
{
uint8_t v_tag_959_; 
lean_dec_ref(v_heq_941_);
lean_dec_ref(v___f_937_);
lean_dec_ref(v___f_936_);
lean_dec_ref(v_e2_928_);
lean_dec_ref(v_e1_927_);
lean_dec_ref(v_P_926_);
v_tag_959_ = 1;
struct lean_results_1 _res = {v___y_942_, v_tag_959_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___boxed(lean_object* v_P_960_, lean_object* v_e1_961_, lean_object* v_e2_962_, lean_object* v_then_963_, lean_object* v_else_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_){
_start:
{
lean_object* v_res_970_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq(v_P_960_, v_e1_961_, v_e2_962_, v_then_963_, v_else_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v_res_970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_970_, 0, _res.v0);
}
lean_dec(v_a_968_);
lean_dec_ref(v_a_967_);
lean_dec(v_a_966_);
lean_dec_ref(v_a_965_);
return v_res_970_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0(lean_object* v_00_u03b1_971_, lean_object* v_name_972_, uint8_t v_bi_973_, lean_object* v_type_974_, lean_object* v_k_975_, uint8_t v_kind_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___redArg(v_name_972_, v_bi_973_, v_type_974_, v_k_975_, v_kind_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___boxed(lean_object* v_00_u03b1_984_, lean_object* v_name_985_, lean_object* v_bi_986_, lean_object* v_type_987_, lean_object* v_k_988_, lean_object* v_kind_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_){
_start:
{
uint8_t v_bi_boxed_995_; uint8_t v_kind_boxed_996_; lean_object* v_res_997_; 
v_bi_boxed_995_ = lean_unbox(v_bi_986_);
v_kind_boxed_996_ = lean_unbox(v_kind_989_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0(v_00_u03b1_984_, v_name_985_, v_bi_boxed_995_, v_type_987_, v_k_988_, v_kind_boxed_996_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v_res_997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_997_, 0, _res.v0);
}
lean_dec(v___y_993_);
lean_dec_ref(v___y_992_);
lean_dec(v___y_991_);
lean_dec_ref(v___y_990_);
return v_res_997_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0(lean_object* v_00_u03b1_998_, lean_object* v_name_999_, lean_object* v_type_1000_, lean_object* v_k_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v_name_999_, v_type_1000_, v_k_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___boxed(lean_object* v_00_u03b1_1009_, lean_object* v_name_1010_, lean_object* v_type_1011_, lean_object* v_k_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_){
_start:
{
lean_object* v_res_1018_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0(v_00_u03b1_1009_, v_name_1010_, v_type_1011_, v_k_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___redArg(lean_object* v_type_1019_, lean_object* v_k_1020_, uint8_t v_cleanupAnnotations_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
lean_object* v___f_1027_; uint8_t v___x_1028_; lean_object* v___x_1029_; lean_object* v___y_1030_; uint8_t v___y_1031_; 
v___f_1027_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1027_, 0, v_k_1020_);
v___x_1028_ = 0;
v___x_1029_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_1028_, v___x_1029_, v_type_1019_, v___f_1027_, v_cleanupAnnotations_1021_, v___x_1028_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
v___y_1030_ = _res.v0;
v___y_1031_ = _res.v1;
}
if (v___y_1031_ == 0)
{
uint8_t v_tag_1032_; 
v_tag_1032_ = 0;
struct lean_results_1 _res = {v___y_1030_, v_tag_1032_};
return _res;
}
else
{
uint8_t v_tag_1033_; 
v_tag_1033_ = 1;
struct lean_results_1 _res = {v___y_1030_, v_tag_1033_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___redArg___boxed(lean_object* v_type_1034_, lean_object* v_k_1035_, lean_object* v_cleanupAnnotations_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1042_; lean_object* v_res_1043_; 
v_cleanupAnnotations_boxed_1042_ = lean_unbox(v_cleanupAnnotations_1036_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___redArg(v_type_1034_, v_k_1035_, v_cleanupAnnotations_boxed_1042_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_);
v_res_1043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1043_, 0, _res.v0);
}
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
return v_res_1043_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2(lean_object* v_00_u03b1_1044_, lean_object* v_type_1045_, lean_object* v_k_1046_, uint8_t v_cleanupAnnotations_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___redArg(v_type_1045_, v_k_1046_, v_cleanupAnnotations_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___boxed(lean_object* v_00_u03b1_1055_, lean_object* v_type_1056_, lean_object* v_k_1057_, lean_object* v_cleanupAnnotations_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1064_; lean_object* v_res_1065_; 
v_cleanupAnnotations_boxed_1064_ = lean_unbox(v_cleanupAnnotations_1058_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2(v_00_u03b1_1055_, v_type_1056_, v_k_1057_, v_cleanupAnnotations_boxed_1064_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
v_res_1065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1065_, 0, _res.v0);
}
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
return v_res_1065_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5___redArg(lean_object* v_name_1066_, lean_object* v_levelParams_1067_, lean_object* v_type_1068_, lean_object* v_value_1069_, lean_object* v_hints_1070_, lean_object* v___y_1071_){
_start:
{
lean_object* v___x_1073_; uint8_t v___y_1075_; lean_object* v_env_1083_; uint8_t v___x_1084_; 
v___x_1073_ = lean_st_ref_get(v___y_1071_);
v_env_1083_ = lean_ctor_get(v___x_1073_, 0);
lean_inc_ref_n(v_env_1083_, 2);
lean_dec(v___x_1073_);
v___x_1084_ = l_Lean_Environment_hasUnsafe(v_env_1083_, v_type_1068_);
if (v___x_1084_ == 0)
{
uint8_t v___x_1085_; 
v___x_1085_ = l_Lean_Environment_hasUnsafe(v_env_1083_, v_value_1069_);
if (v___x_1085_ == 0)
{
uint8_t v___x_1086_; 
v___x_1086_ = 1;
v___y_1075_ = v___x_1086_;
goto v___jp_1074_;
}
else
{
goto v___jp_1081_;
}
}
else
{
lean_dec_ref(v_env_1083_);
goto v___jp_1081_;
}
v___jp_1074_:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; uint8_t v_tag_1080_; 
lean_inc(v_name_1066_);
v___x_1076_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1076_, 0, v_name_1066_);
lean_ctor_set(v___x_1076_, 1, v_levelParams_1067_);
lean_ctor_set(v___x_1076_, 2, v_type_1068_);
v___x_1077_ = lean_box(0);
v___x_1078_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1078_, 0, v_name_1066_);
lean_ctor_set(v___x_1078_, 1, v___x_1077_);
v___x_1079_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1079_, 0, v___x_1076_);
lean_ctor_set(v___x_1079_, 1, v_value_1069_);
lean_ctor_set(v___x_1079_, 2, v_hints_1070_);
lean_ctor_set(v___x_1079_, 3, v___x_1078_);
lean_ctor_set_uint8(v___x_1079_, sizeof(void*)*4, v___y_1075_);
v_tag_1080_ = 0;
struct lean_results_1 _res = {v___x_1079_, v_tag_1080_};
return _res;
}
v___jp_1081_:
{
uint8_t v___x_1082_; 
v___x_1082_ = 0;
v___y_1075_ = v___x_1082_;
goto v___jp_1074_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5___redArg___boxed(lean_object* v_name_1087_, lean_object* v_levelParams_1088_, lean_object* v_type_1089_, lean_object* v_value_1090_, lean_object* v_hints_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
lean_object* v_res_1094_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5___redArg(v_name_1087_, v_levelParams_1088_, v_type_1089_, v_value_1090_, v_hints_1091_, v___y_1092_);
v_res_1094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1094_, 0, _res.v0);
}
lean_dec(v___y_1092_);
return v_res_1094_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5(lean_object* v_name_1095_, lean_object* v_levelParams_1096_, lean_object* v_type_1097_, lean_object* v_value_1098_, lean_object* v_hints_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
return l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5___redArg(v_name_1095_, v_levelParams_1096_, v_type_1097_, v_value_1098_, v_hints_1099_, v___y_1103_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5___boxed(lean_object* v_name_1107_, lean_object* v_levelParams_1108_, lean_object* v_type_1109_, lean_object* v_value_1110_, lean_object* v_hints_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
lean_object* v_res_1117_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5(v_name_1107_, v_levelParams_1108_, v_type_1109_, v_value_1110_, v_hints_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_);
v_res_1117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1117_, 0, _res.v0);
}
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
return v_res_1117_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1118_; 
v___x_1118_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1118_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1119_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0);
v___x_1120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg(){
_start:
{
lean_object* v___x_1122_; 
v___x_1122_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__1);
return v___x_1122_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___boxed(lean_object* v___dummy_1123_){
_start:
{
lean_object* v_res_1124_; 
v_res_1124_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg();
return v_res_1124_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0(void){
_start:
{
lean_object* v___x_1125_; 
v___x_1125_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg();
return v___x_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7(lean_object* v_00_u03b2_1126_){
_start:
{
lean_object* v___x_1127_; 
v___x_1127_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0);
return v___x_1127_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9(lean_object* v_msg_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_){
_start:
{
lean_object* v___f_1135_; lean_object* v___x_11855__overap_1136_; lean_object* v___x_1137_; 
v___f_1135_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9___closed__0));
v___x_11855__overap_1136_ = lean_panic_fn_borrowed(v___f_1135_, v_msg_1129_);
lean_inc(v___y_1133_);
lean_inc_ref(v___y_1132_);
lean_inc(v___y_1131_);
lean_inc_ref(v___y_1130_);
v___x_1137_ = lean_apply_5(v___x_11855__overap_1136_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1137_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1137_);
lean_dec_ref(v___x_1137_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9___boxed(lean_object* v_msg_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
lean_object* v_res_1144_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9(v_msg_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_);
v_res_1144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1144_, 0, _res.v0);
}
lean_dec(v___y_1142_);
lean_dec_ref(v___y_1141_);
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
return v_res_1144_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__0(lean_object* v___x_1145_, uint8_t v___x_1146_, lean_object* v_ys_1147_, lean_object* v_x_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_){
_start:
{
uint8_t v___x_1154_; uint8_t v___x_1155_; 
v___x_1154_ = 0;
v___x_1155_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_ys_1147_, v___x_1145_, v___x_1154_, v___x_1146_, v___x_1154_, v___x_1146_, v___x_1155_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__0___boxed(lean_object* v___x_1158_, lean_object* v___x_1159_, lean_object* v_ys_1160_, lean_object* v_x_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_){
_start:
{
uint8_t v___x_14256__boxed_1167_; lean_object* v_res_1168_; 
v___x_14256__boxed_1167_ = lean_unbox(v___x_1159_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__0(v___x_1158_, v___x_14256__boxed_1167_, v_ys_1160_, v_x_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_);
v_res_1168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1168_, 0, _res.v0);
}
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
lean_dec(v___y_1163_);
lean_dec_ref(v___y_1162_);
lean_dec_ref(v_x_1161_);
lean_dec_ref(v_ys_1160_);
return v_res_1168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__1(lean_object* v___x_1169_, lean_object* v_ctorArgs_1170_, lean_object* v___x_1171_, lean_object* v_P_1172_, lean_object* v_xs1_1173_, lean_object* v_zs1_1174_, lean_object* v_xs2_1175_, uint8_t v___x_1176_, uint8_t v___x_1177_, lean_object* v_zs2_1178_, lean_object* v_x_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_){
_start:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___y_1194_; uint8_t v___y_1195_; 
v___x_1185_ = lean_array_get_borrowed(v___x_1169_, v_ctorArgs_1170_, v___x_1171_);
v___x_1186_ = lean_unsigned_to_nat(1u);
v___x_1187_ = lean_mk_empty_array_with_capacity(v___x_1186_);
lean_inc_ref(v_P_1172_);
v___x_1188_ = lean_array_push(v___x_1187_, v_P_1172_);
v___x_1189_ = l_Array_append___redArg(v___x_1188_, v_xs1_1173_);
v___x_1190_ = l_Array_append___redArg(v___x_1189_, v_zs1_1174_);
v___x_1191_ = l_Array_append___redArg(v___x_1190_, v_xs2_1175_);
v___x_1192_ = l_Array_append___redArg(v___x_1191_, v_zs2_1178_);
lean_inc(v___x_1185_);
v___x_1193_ = l_Lean_Expr_beta(v___x_1185_, v___x_1192_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___x_1193_, v_P_1172_, v___y_1182_, v___y_1183_);
v___y_1194_ = _res.v0;
v___y_1195_ = _res.v1;
}
if (v___y_1195_ == 0)
{
uint8_t v___x_1196_; 
v___x_1196_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_zs2_1178_, v___y_1194_, v___x_1176_, v___x_1177_, v___x_1176_, v___x_1177_, v___x_1196_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_);
}
else
{
struct lean_results_1 _res = {v___y_1194_, v___y_1195_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__1___boxed(lean_object* v___x_1199_, lean_object* v_ctorArgs_1200_, lean_object* v___x_1201_, lean_object* v_P_1202_, lean_object* v_xs1_1203_, lean_object* v_zs1_1204_, lean_object* v_xs2_1205_, lean_object* v___x_1206_, lean_object* v___x_1207_, lean_object* v_zs2_1208_, lean_object* v_x_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_){
_start:
{
uint8_t v___x_14293__boxed_1215_; uint8_t v___x_14294__boxed_1216_; lean_object* v_res_1217_; 
v___x_14293__boxed_1215_ = lean_unbox(v___x_1206_);
v___x_14294__boxed_1216_ = lean_unbox(v___x_1207_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__1(v___x_1199_, v_ctorArgs_1200_, v___x_1201_, v_P_1202_, v_xs1_1203_, v_zs1_1204_, v_xs2_1205_, v___x_14293__boxed_1215_, v___x_14294__boxed_1216_, v_zs2_1208_, v_x_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v_res_1217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1217_, 0, _res.v0);
}
lean_dec(v___y_1213_);
lean_dec_ref(v___y_1212_);
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
lean_dec_ref(v_x_1209_);
lean_dec_ref(v_zs2_1208_);
lean_dec_ref(v_xs2_1205_);
lean_dec_ref(v_zs1_1204_);
lean_dec_ref(v_xs1_1203_);
lean_dec(v___x_1201_);
lean_dec_ref(v_ctorArgs_1200_);
lean_dec_ref(v___x_1199_);
return v_res_1217_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__2(lean_object* v_info_1218_, lean_object* v___x_1219_, lean_object* v___x_1220_, lean_object* v_indName_1221_, lean_object* v___x_1222_, lean_object* v_xs2_1223_, lean_object* v___x_1224_, lean_object* v_ysx2_1225_, lean_object* v___f_1226_, uint8_t v___x_1227_, lean_object* v_h_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_){
_start:
{
lean_object* v_ctors_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
v_ctors_1234_ = lean_ctor_get(v_info_1218_, 4);
v___x_1235_ = l_List_get_x21Internal___redArg(v___x_1219_, v_ctors_1234_, v___x_1220_);
v___x_1236_ = l_Lean_mkConstructorElimName(v_indName_1221_, v___x_1235_);
v___x_1237_ = l_Lean_mkConst(v___x_1236_, v___x_1222_);
v___x_1238_ = l_Array_append___redArg(v_xs2_1223_, v___x_1224_);
v___x_1239_ = l_Array_append___redArg(v___x_1238_, v_ysx2_1225_);
v___x_1240_ = lean_unsigned_to_nat(1u);
v___x_1241_ = lean_mk_empty_array_with_capacity(v___x_1240_);
v___x_1242_ = lean_array_push(v___x_1241_, v_h_1228_);
v___x_1243_ = l_Array_append___redArg(v___x_1239_, v___x_1242_);
lean_dec_ref(v___x_1242_);
v___x_1244_ = l_Lean_mkAppN(v___x_1237_, v___x_1243_);
lean_dec_ref(v___x_1243_);
lean_inc_ref(v___x_1244_);
v___x_1245_ = lean_infer_type(v___x_1244_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_);
if (lean_ptr_tag(v___x_1245_) == 0)
{
lean_object* v_a_1246_; lean_object* v___x_1247_; 
v_a_1246_ = lean_ctor_get(v___x_1245_, 0);
lean_inc(v_a_1246_);
lean_dec_ref_known(v___x_1245_, 1);
v___x_1247_ = lean_whnf(v_a_1246_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_);
if (lean_ptr_tag(v___x_1247_) == 0)
{
lean_object* v_a_1248_; lean_object* v___x_1249_; lean_object* v___y_1250_; uint8_t v___y_1251_; 
v_a_1248_ = lean_ctor_get(v___x_1247_, 0);
lean_inc(v_a_1248_);
lean_dec_ref_known(v___x_1247_, 1);
v___x_1249_ = l_Lean_Expr_bindingDomain_x21(v_a_1248_);
lean_dec(v_a_1248_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg(v___x_1249_, v___f_1226_, v___x_1227_, v___x_1227_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_);
v___y_1250_ = _res.v0;
v___y_1251_ = _res.v1;
}
if (v___y_1251_ == 0)
{
lean_object* v___x_1252_; uint8_t v_tag_1253_; 
v___x_1252_ = l_Lean_Expr_app___override(v___x_1244_, v___y_1250_);
v_tag_1253_ = 0;
struct lean_results_1 _res = {v___x_1252_, v_tag_1253_};
return _res;
}
else
{
lean_dec_ref(v___x_1244_);
struct lean_results_1 _res = {v___y_1250_, v___y_1251_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1244_);
lean_dec_ref(v___f_1226_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1247_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1247_);
lean_dec_ref(v___x_1247_);
return _res;
}
}
else
{
lean_dec_ref(v___x_1244_);
lean_dec_ref(v___f_1226_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1245_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1245_);
lean_dec_ref(v___x_1245_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__2___boxed(lean_object* v_info_1254_, lean_object* v___x_1255_, lean_object* v___x_1256_, lean_object* v_indName_1257_, lean_object* v___x_1258_, lean_object* v_xs2_1259_, lean_object* v___x_1260_, lean_object* v_ysx2_1261_, lean_object* v___f_1262_, lean_object* v___x_1263_, lean_object* v_h_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_){
_start:
{
uint8_t v___x_14357__boxed_1270_; lean_object* v_res_1271_; 
v___x_14357__boxed_1270_ = lean_unbox(v___x_1263_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__2(v_info_1254_, v___x_1255_, v___x_1256_, v_indName_1257_, v___x_1258_, v_xs2_1259_, v___x_1260_, v_ysx2_1261_, v___f_1262_, v___x_14357__boxed_1270_, v_h_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_);
v_res_1271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1271_, 0, _res.v0);
}
lean_dec(v___y_1268_);
lean_dec_ref(v___y_1267_);
lean_dec(v___y_1266_);
lean_dec_ref(v___y_1265_);
lean_dec_ref(v_ysx2_1261_);
lean_dec_ref(v___x_1260_);
lean_dec(v___x_1255_);
lean_dec_ref(v_info_1254_);
return v_res_1271_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg___lam__0(lean_object* v_i_1272_, lean_object* v___x_1273_, lean_object* v_P_1274_, uint8_t v___x_1275_, uint8_t v___x_1276_, lean_object* v___x_1277_, lean_object* v_ctorArgs_1278_, lean_object* v_xs1_1279_, lean_object* v_zs1_1280_, lean_object* v_xs2_1281_, lean_object* v_zs2_1282_, lean_object* v_x_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_){
_start:
{
uint8_t v___x_1289_; 
v___x_1289_ = lean_nat_dec_eq(v_i_1272_, v___x_1273_);
if (v___x_1289_ == 0)
{
uint8_t v___x_1290_; 
v___x_1290_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_zs2_1282_, v_P_1274_, v___x_1275_, v___x_1276_, v___x_1275_, v___x_1276_, v___x_1290_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_);
}
else
{
lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___y_1302_; uint8_t v___y_1303_; 
v___x_1293_ = lean_array_get_borrowed(v___x_1277_, v_ctorArgs_1278_, v_i_1272_);
v___x_1294_ = lean_unsigned_to_nat(1u);
v___x_1295_ = lean_mk_empty_array_with_capacity(v___x_1294_);
lean_inc_ref(v_P_1274_);
v___x_1296_ = lean_array_push(v___x_1295_, v_P_1274_);
v___x_1297_ = l_Array_append___redArg(v___x_1296_, v_xs1_1279_);
v___x_1298_ = l_Array_append___redArg(v___x_1297_, v_zs1_1280_);
v___x_1299_ = l_Array_append___redArg(v___x_1298_, v_xs2_1281_);
v___x_1300_ = l_Array_append___redArg(v___x_1299_, v_zs2_1282_);
lean_inc(v___x_1293_);
v___x_1301_ = l_Lean_Expr_beta(v___x_1293_, v___x_1300_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___x_1301_, v_P_1274_, v___y_1286_, v___y_1287_);
v___y_1302_ = _res.v0;
v___y_1303_ = _res.v1;
}
if (v___y_1303_ == 0)
{
uint8_t v___x_1304_; 
v___x_1304_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_zs2_1282_, v___y_1302_, v___x_1275_, v___x_1276_, v___x_1275_, v___x_1276_, v___x_1304_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_);
}
else
{
struct lean_results_1 _res = {v___y_1302_, v___y_1303_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_i_1307_ = _args[0];
lean_object* v___x_1308_ = _args[1];
lean_object* v_P_1309_ = _args[2];
lean_object* v___x_1310_ = _args[3];
lean_object* v___x_1311_ = _args[4];
lean_object* v___x_1312_ = _args[5];
lean_object* v_ctorArgs_1313_ = _args[6];
lean_object* v_xs1_1314_ = _args[7];
lean_object* v_zs1_1315_ = _args[8];
lean_object* v_xs2_1316_ = _args[9];
lean_object* v_zs2_1317_ = _args[10];
lean_object* v_x_1318_ = _args[11];
lean_object* v___y_1319_ = _args[12];
lean_object* v___y_1320_ = _args[13];
lean_object* v___y_1321_ = _args[14];
lean_object* v___y_1322_ = _args[15];
lean_object* v___y_1323_ = _args[16];
_start:
{
uint8_t v___x_14432__boxed_1324_; uint8_t v___x_14433__boxed_1325_; lean_object* v_res_1326_; 
v___x_14432__boxed_1324_ = lean_unbox(v___x_1310_);
v___x_14433__boxed_1325_ = lean_unbox(v___x_1311_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg___lam__0(v_i_1307_, v___x_1308_, v_P_1309_, v___x_14432__boxed_1324_, v___x_14433__boxed_1325_, v___x_1312_, v_ctorArgs_1313_, v_xs1_1314_, v_zs1_1315_, v_xs2_1316_, v_zs2_1317_, v_x_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_);
v_res_1326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1326_, 0, _res.v0);
}
lean_dec(v___y_1322_);
lean_dec_ref(v___y_1321_);
lean_dec(v___y_1320_);
lean_dec_ref(v___y_1319_);
lean_dec_ref(v_x_1318_);
lean_dec_ref(v_zs2_1317_);
lean_dec_ref(v_xs2_1316_);
lean_dec_ref(v_zs1_1315_);
lean_dec_ref(v_xs1_1314_);
lean_dec_ref(v_ctorArgs_1313_);
lean_dec_ref(v___x_1312_);
lean_dec(v___x_1308_);
lean_dec(v_i_1307_);
return v_res_1326_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg(lean_object* v_i_1327_, lean_object* v_P_1328_, lean_object* v_ctorArgs_1329_, lean_object* v_xs1_1330_, lean_object* v_zs1_1331_, lean_object* v_xs2_1332_, size_t v_sz_1333_, size_t v_i_1334_, lean_object* v_bs_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
uint8_t v___x_1341_; 
v___x_1341_ = lean_usize_dec_lt(v_i_1334_, v_sz_1333_);
if (v___x_1341_ == 0)
{
uint8_t v_tag_1342_; 
lean_dec_ref(v_xs2_1332_);
lean_dec_ref(v_zs1_1331_);
lean_dec_ref(v_xs1_1330_);
lean_dec_ref(v_ctorArgs_1329_);
lean_dec_ref(v_P_1328_);
lean_dec(v_i_1327_);
v_tag_1342_ = 0;
struct lean_results_1 _res = {v_bs_1335_, v_tag_1342_};
return _res;
}
else
{
uint8_t v___x_1343_; lean_object* v___x_1344_; lean_object* v_v_1345_; lean_object* v___x_1346_; lean_object* v_bs_x27_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___f_1351_; lean_object* v___y_1352_; uint8_t v___y_1353_; 
v___x_1343_ = 0;
v___x_1344_ = l_Lean_instInhabitedExpr;
v_v_1345_ = lean_array_uget(v_bs_1335_, v_i_1334_);
v___x_1346_ = lean_unsigned_to_nat(0u);
v_bs_x27_1347_ = lean_array_uset(v_bs_1335_, v_i_1334_, v___x_1346_);
v___x_1348_ = lean_usize_to_nat(v_i_1334_);
v___x_1349_ = lean_box(v___x_1343_);
v___x_1350_ = lean_box(v___x_1341_);
lean_inc_ref(v_xs2_1332_);
lean_inc_ref(v_zs1_1331_);
lean_inc_ref(v_xs1_1330_);
lean_inc_ref(v_ctorArgs_1329_);
lean_inc_ref(v_P_1328_);
lean_inc(v_i_1327_);
v___f_1351_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg___lam__0___boxed), 17, 10);
lean_closure_set(v___f_1351_, 0, v_i_1327_);
lean_closure_set(v___f_1351_, 1, v___x_1348_);
lean_closure_set(v___f_1351_, 2, v_P_1328_);
lean_closure_set(v___f_1351_, 3, v___x_1349_);
lean_closure_set(v___f_1351_, 4, v___x_1350_);
lean_closure_set(v___f_1351_, 5, v___x_1344_);
lean_closure_set(v___f_1351_, 6, v_ctorArgs_1329_);
lean_closure_set(v___f_1351_, 7, v_xs1_1330_);
lean_closure_set(v___f_1351_, 8, v_zs1_1331_);
lean_closure_set(v___f_1351_, 9, v_xs2_1332_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___redArg(v_v_1345_, v___f_1351_, v___x_1343_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_);
v___y_1352_ = _res.v0;
v___y_1353_ = _res.v1;
}
if (v___y_1353_ == 0)
{
size_t v___x_1354_; size_t v___x_1355_; lean_object* v___x_1356_; 
v___x_1354_ = ((size_t)1ULL);
v___x_1355_ = lean_usize_add(v_i_1334_, v___x_1354_);
v___x_1356_ = lean_array_uset(v_bs_x27_1347_, v_i_1334_, v___y_1352_);
v_i_1334_ = v___x_1355_;
v_bs_1335_ = v___x_1356_;
goto _start;
}
else
{
uint8_t v_tag_1359_; 
lean_dec_ref(v_bs_x27_1347_);
lean_dec_ref(v_xs2_1332_);
lean_dec_ref(v_zs1_1331_);
lean_dec_ref(v_xs1_1330_);
lean_dec_ref(v_ctorArgs_1329_);
lean_dec_ref(v_P_1328_);
lean_dec(v_i_1327_);
v_tag_1359_ = 1;
struct lean_results_1 _res = {v___y_1352_, v_tag_1359_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg___boxed(lean_object* v_i_1360_, lean_object* v_P_1361_, lean_object* v_ctorArgs_1362_, lean_object* v_xs1_1363_, lean_object* v_zs1_1364_, lean_object* v_xs2_1365_, lean_object* v_sz_1366_, lean_object* v_i_1367_, lean_object* v_bs_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
size_t v_sz_boxed_1374_; size_t v_i_boxed_1375_; lean_object* v_res_1376_; 
v_sz_boxed_1374_ = lean_unbox_usize(v_sz_1366_);
lean_dec(v_sz_1366_);
v_i_boxed_1375_ = lean_unbox_usize(v_i_1367_);
lean_dec(v_i_1367_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg(v_i_1360_, v_P_1361_, v_ctorArgs_1362_, v_xs1_1363_, v_zs1_1364_, v_xs2_1365_, v_sz_boxed_1374_, v_i_boxed_1375_, v_bs_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_);
v_res_1376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1376_, 0, _res.v0);
}
lean_dec(v___y_1372_);
lean_dec_ref(v___y_1371_);
lean_dec(v___y_1370_);
lean_dec_ref(v___y_1369_);
return v_res_1376_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__3(uint8_t v___y_1377_, lean_object* v_xs2_1378_, lean_object* v___x_1379_, lean_object* v_ysx2_1380_, lean_object* v___x_1381_, lean_object* v___x_1382_, lean_object* v___x_1383_, lean_object* v_P_1384_, lean_object* v_ctorArgs_1385_, lean_object* v_xs1_1386_, uint8_t v___x_1387_, uint8_t v___x_1388_, lean_object* v___x_1389_, lean_object* v_info_1390_, lean_object* v___x_1391_, lean_object* v_indName_1392_, lean_object* v___x_1393_, lean_object* v_tail_1394_, lean_object* v___x_1395_, lean_object* v___f_1396_, lean_object* v_zs1_1397_, lean_object* v_x_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_){
_start:
{
if (v___y_1377_ == 0)
{
lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
lean_dec_ref(v___f_1396_);
lean_dec_ref(v___x_1395_);
lean_dec(v_tail_1394_);
lean_dec(v___x_1393_);
lean_dec(v_indName_1392_);
lean_dec(v___x_1391_);
lean_dec_ref(v_info_1390_);
lean_dec_ref(v___x_1389_);
lean_inc_ref(v_xs2_1378_);
v___x_1404_ = l_Array_append___redArg(v_xs2_1378_, v___x_1379_);
lean_dec_ref(v___x_1379_);
v___x_1405_ = l_Array_append___redArg(v___x_1404_, v_ysx2_1380_);
lean_dec_ref(v_ysx2_1380_);
v___x_1406_ = l_Lean_mkAppN(v___x_1381_, v___x_1405_);
lean_dec_ref(v___x_1405_);
lean_inc_ref(v___x_1406_);
v___x_1407_ = lean_infer_type(v___x_1406_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
if (lean_ptr_tag(v___x_1407_) == 0)
{
lean_object* v_a_1408_; lean_object* v___y_1409_; uint8_t v___y_1410_; 
v_a_1408_ = lean_ctor_get(v___x_1407_, 0);
lean_inc(v_a_1408_);
lean_dec_ref_known(v___x_1407_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_arrowDomainsN(v___x_1382_, v_a_1408_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
v___y_1409_ = _res.v0;
v___y_1410_ = _res.v1;
}
if (v___y_1410_ == 0)
{
size_t v_sz_1411_; size_t v___x_1412_; lean_object* v___y_1413_; uint8_t v___y_1414_; 
v_sz_1411_ = lean_array_size(v___y_1409_);
v___x_1412_ = ((size_t)0ULL);
lean_inc_ref(v_zs1_1397_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg(v___x_1383_, v_P_1384_, v_ctorArgs_1385_, v_xs1_1386_, v_zs1_1397_, v_xs2_1378_, v_sz_1411_, v___x_1412_, v___y_1409_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
v___y_1413_ = _res.v0;
v___y_1414_ = _res.v1;
}
if (v___y_1414_ == 0)
{
lean_object* v___x_1415_; uint8_t v___x_1416_; lean_object* v___y_1417_; uint8_t v___y_1418_; 
v___x_1415_ = l_Lean_mkAppN(v___x_1406_, v___y_1413_);
lean_dec(v___y_1413_);
v___x_1416_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_zs1_1397_, v___x_1415_, v___x_1387_, v___x_1388_, v___x_1387_, v___x_1388_, v___x_1416_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
v___y_1417_ = _res.v0;
v___y_1418_ = _res.v1;
}
lean_dec_ref(v_zs1_1397_);
struct lean_results_1 _res = {v___y_1417_, v___y_1418_};
return _res;
}
else
{
uint8_t v_tag_1419_; 
lean_dec_ref(v___x_1406_);
lean_dec_ref(v_zs1_1397_);
v_tag_1419_ = 1;
struct lean_results_1 _res = {v___y_1413_, v_tag_1419_};
return _res;
}
}
else
{
uint8_t v_tag_1420_; 
lean_dec_ref(v___x_1406_);
lean_dec_ref(v_zs1_1397_);
lean_dec_ref(v_xs1_1386_);
lean_dec_ref(v_ctorArgs_1385_);
lean_dec_ref(v_P_1384_);
lean_dec(v___x_1383_);
lean_dec_ref(v_xs2_1378_);
v_tag_1420_ = 1;
struct lean_results_1 _res = {v___y_1409_, v_tag_1420_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1406_);
lean_dec_ref(v_zs1_1397_);
lean_dec_ref(v_xs1_1386_);
lean_dec_ref(v_ctorArgs_1385_);
lean_dec_ref(v_P_1384_);
lean_dec(v___x_1383_);
lean_dec(v___x_1382_);
lean_dec_ref(v_xs2_1378_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1407_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1407_);
lean_dec_ref(v___x_1407_);
return _res;
}
}
else
{
lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___f_1423_; lean_object* v___x_1424_; lean_object* v___f_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___y_1431_; uint8_t v___y_1432_; 
lean_dec(v___x_1382_);
lean_dec_ref(v___x_1381_);
v___x_1421_ = lean_box(v___x_1387_);
v___x_1422_ = lean_box(v___x_1388_);
lean_inc_ref_n(v_xs2_1378_, 2);
lean_inc_ref(v_zs1_1397_);
lean_inc_n(v___x_1383_, 2);
v___f_1423_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__1___boxed), 16, 9);
lean_closure_set(v___f_1423_, 0, v___x_1389_);
lean_closure_set(v___f_1423_, 1, v_ctorArgs_1385_);
lean_closure_set(v___f_1423_, 2, v___x_1383_);
lean_closure_set(v___f_1423_, 3, v_P_1384_);
lean_closure_set(v___f_1423_, 4, v_xs1_1386_);
lean_closure_set(v___f_1423_, 5, v_zs1_1397_);
lean_closure_set(v___f_1423_, 6, v_xs2_1378_);
lean_closure_set(v___f_1423_, 7, v___x_1421_);
lean_closure_set(v___f_1423_, 8, v___x_1422_);
v___x_1424_ = lean_box(v___x_1387_);
lean_inc_ref(v_ysx2_1380_);
lean_inc(v_indName_1392_);
v___f_1425_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__2___boxed), 16, 10);
lean_closure_set(v___f_1425_, 0, v_info_1390_);
lean_closure_set(v___f_1425_, 1, v___x_1391_);
lean_closure_set(v___f_1425_, 2, v___x_1383_);
lean_closure_set(v___f_1425_, 3, v_indName_1392_);
lean_closure_set(v___f_1425_, 4, v___x_1393_);
lean_closure_set(v___f_1425_, 5, v_xs2_1378_);
lean_closure_set(v___f_1425_, 6, v___x_1379_);
lean_closure_set(v___f_1425_, 7, v_ysx2_1380_);
lean_closure_set(v___f_1425_, 8, v___f_1423_);
lean_closure_set(v___f_1425_, 9, v___x_1424_);
v___x_1426_ = l_Lean_mkCtorIdxName(v_indName_1392_);
v___x_1427_ = l_Lean_mkConst(v___x_1426_, v_tail_1394_);
v___x_1428_ = l_Array_append___redArg(v_xs2_1378_, v_ysx2_1380_);
lean_dec_ref(v_ysx2_1380_);
v___x_1429_ = l_Lean_mkAppN(v___x_1427_, v___x_1428_);
lean_dec_ref(v___x_1428_);
v___x_1430_ = l_Lean_mkRawNatLit(v___x_1383_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq(v___x_1395_, v___x_1429_, v___x_1430_, v___f_1425_, v___f_1396_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
v___y_1431_ = _res.v0;
v___y_1432_ = _res.v1;
}
if (v___y_1432_ == 0)
{
uint8_t v___x_1433_; lean_object* v___y_1434_; uint8_t v___y_1435_; 
v___x_1433_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_zs1_1397_, v___y_1431_, v___x_1387_, v___x_1388_, v___x_1387_, v___x_1388_, v___x_1433_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
v___y_1434_ = _res.v0;
v___y_1435_ = _res.v1;
}
lean_dec_ref(v_zs1_1397_);
struct lean_results_1 _res = {v___y_1434_, v___y_1435_};
return _res;
}
else
{
lean_dec_ref(v_zs1_1397_);
struct lean_results_1 _res = {v___y_1431_, v___y_1432_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___y_1436_ = _args[0];
lean_object* v_xs2_1437_ = _args[1];
lean_object* v___x_1438_ = _args[2];
lean_object* v_ysx2_1439_ = _args[3];
lean_object* v___x_1440_ = _args[4];
lean_object* v___x_1441_ = _args[5];
lean_object* v___x_1442_ = _args[6];
lean_object* v_P_1443_ = _args[7];
lean_object* v_ctorArgs_1444_ = _args[8];
lean_object* v_xs1_1445_ = _args[9];
lean_object* v___x_1446_ = _args[10];
lean_object* v___x_1447_ = _args[11];
lean_object* v___x_1448_ = _args[12];
lean_object* v_info_1449_ = _args[13];
lean_object* v___x_1450_ = _args[14];
lean_object* v_indName_1451_ = _args[15];
lean_object* v___x_1452_ = _args[16];
lean_object* v_tail_1453_ = _args[17];
lean_object* v___x_1454_ = _args[18];
lean_object* v___f_1455_ = _args[19];
lean_object* v_zs1_1456_ = _args[20];
lean_object* v_x_1457_ = _args[21];
lean_object* v___y_1458_ = _args[22];
lean_object* v___y_1459_ = _args[23];
lean_object* v___y_1460_ = _args[24];
lean_object* v___y_1461_ = _args[25];
lean_object* v___y_1462_ = _args[26];
_start:
{
uint8_t v___y_14564__boxed_1463_; uint8_t v___x_14569__boxed_1464_; uint8_t v___x_14570__boxed_1465_; lean_object* v_res_1466_; 
v___y_14564__boxed_1463_ = lean_unbox(v___y_1436_);
v___x_14569__boxed_1464_ = lean_unbox(v___x_1446_);
v___x_14570__boxed_1465_ = lean_unbox(v___x_1447_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__3(v___y_14564__boxed_1463_, v_xs2_1437_, v___x_1438_, v_ysx2_1439_, v___x_1440_, v___x_1441_, v___x_1442_, v_P_1443_, v_ctorArgs_1444_, v_xs1_1445_, v___x_14569__boxed_1464_, v___x_14570__boxed_1465_, v___x_1448_, v_info_1449_, v___x_1450_, v_indName_1451_, v___x_1452_, v_tail_1453_, v___x_1454_, v___f_1455_, v_zs1_1456_, v_x_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_);
v_res_1466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1466_, 0, _res.v0);
}
lean_dec(v___y_1461_);
lean_dec_ref(v___y_1460_);
lean_dec(v___y_1459_);
lean_dec_ref(v___y_1458_);
lean_dec_ref(v_x_1457_);
return v_res_1466_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__0(lean_object* v_P_1467_, lean_object* v_x_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_){
_start:
{
uint8_t v_tag_1474_; 
v_tag_1474_ = 0;
struct lean_results_1 _res = {v_P_1467_, v_tag_1474_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__0___boxed(lean_object* v_P_1475_, lean_object* v_x_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_){
_start:
{
lean_object* v_res_1482_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__0(v_P_1475_, v_x_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_);
v_res_1482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1482_, 0, _res.v0);
}
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
lean_dec(v___y_1478_);
lean_dec_ref(v___y_1477_);
lean_dec_ref(v_x_1476_);
return v_res_1482_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg(lean_object* v_ctorArgs_1483_, lean_object* v_P_1484_, lean_object* v_xs1_1485_, lean_object* v_xs2_1486_, lean_object* v_info_1487_, lean_object* v_indName_1488_, lean_object* v___x_1489_, lean_object* v___x_1490_, lean_object* v_ysx2_1491_, uint8_t v___y_1492_, lean_object* v___x_1493_, lean_object* v___x_1494_, lean_object* v_tail_1495_, lean_object* v___x_1496_, size_t v_sz_1497_, size_t v_i_1498_, lean_object* v_bs_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
uint8_t v___x_1505_; 
v___x_1505_ = lean_usize_dec_lt(v_i_1498_, v_sz_1497_);
if (v___x_1505_ == 0)
{
uint8_t v_tag_1506_; 
lean_dec_ref(v___x_1496_);
lean_dec(v_tail_1495_);
lean_dec(v___x_1494_);
lean_dec_ref(v___x_1493_);
lean_dec_ref(v_ysx2_1491_);
lean_dec_ref(v___x_1490_);
lean_dec(v___x_1489_);
lean_dec(v_indName_1488_);
lean_dec_ref(v_info_1487_);
lean_dec_ref(v_xs2_1486_);
lean_dec_ref(v_xs1_1485_);
lean_dec_ref(v_P_1484_);
lean_dec_ref(v_ctorArgs_1483_);
v_tag_1506_ = 0;
struct lean_results_1 _res = {v_bs_1499_, v_tag_1506_};
return _res;
}
else
{
lean_object* v___f_1507_; lean_object* v___x_1508_; uint8_t v___x_1509_; lean_object* v___x_1510_; lean_object* v_v_1511_; lean_object* v___x_1512_; lean_object* v_bs_x27_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___f_1518_; lean_object* v___y_1519_; uint8_t v___y_1520_; 
lean_inc_ref_n(v_P_1484_, 2);
v___f_1507_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1507_, 0, v_P_1484_);
v___x_1508_ = l_Lean_instInhabitedExpr;
v___x_1509_ = 0;
v___x_1510_ = lean_box(0);
v_v_1511_ = lean_array_uget(v_bs_1499_, v_i_1498_);
v___x_1512_ = lean_unsigned_to_nat(0u);
v_bs_x27_1513_ = lean_array_uset(v_bs_1499_, v_i_1498_, v___x_1512_);
v___x_1514_ = lean_usize_to_nat(v_i_1498_);
v___x_1515_ = lean_box(v___y_1492_);
v___x_1516_ = lean_box(v___x_1509_);
v___x_1517_ = lean_box(v___x_1505_);
lean_inc_ref(v___x_1496_);
lean_inc(v_tail_1495_);
lean_inc(v___x_1489_);
lean_inc(v_indName_1488_);
lean_inc_ref(v_info_1487_);
lean_inc_ref(v_xs1_1485_);
lean_inc_ref(v_ctorArgs_1483_);
lean_inc(v___x_1494_);
lean_inc_ref(v___x_1493_);
lean_inc_ref(v_ysx2_1491_);
lean_inc_ref(v___x_1490_);
lean_inc_ref(v_xs2_1486_);
v___f_1518_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___lam__3___boxed), 27, 20);
lean_closure_set(v___f_1518_, 0, v___x_1515_);
lean_closure_set(v___f_1518_, 1, v_xs2_1486_);
lean_closure_set(v___f_1518_, 2, v___x_1490_);
lean_closure_set(v___f_1518_, 3, v_ysx2_1491_);
lean_closure_set(v___f_1518_, 4, v___x_1493_);
lean_closure_set(v___f_1518_, 5, v___x_1494_);
lean_closure_set(v___f_1518_, 6, v___x_1514_);
lean_closure_set(v___f_1518_, 7, v_P_1484_);
lean_closure_set(v___f_1518_, 8, v_ctorArgs_1483_);
lean_closure_set(v___f_1518_, 9, v_xs1_1485_);
lean_closure_set(v___f_1518_, 10, v___x_1516_);
lean_closure_set(v___f_1518_, 11, v___x_1517_);
lean_closure_set(v___f_1518_, 12, v___x_1508_);
lean_closure_set(v___f_1518_, 13, v_info_1487_);
lean_closure_set(v___f_1518_, 14, v___x_1510_);
lean_closure_set(v___f_1518_, 15, v_indName_1488_);
lean_closure_set(v___f_1518_, 16, v___x_1489_);
lean_closure_set(v___f_1518_, 17, v_tail_1495_);
lean_closure_set(v___f_1518_, 18, v___x_1496_);
lean_closure_set(v___f_1518_, 19, v___f_1507_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___redArg(v_v_1511_, v___f_1518_, v___x_1509_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_);
v___y_1519_ = _res.v0;
v___y_1520_ = _res.v1;
}
if (v___y_1520_ == 0)
{
size_t v___x_1521_; size_t v___x_1522_; lean_object* v___x_1523_; 
v___x_1521_ = ((size_t)1ULL);
v___x_1522_ = lean_usize_add(v_i_1498_, v___x_1521_);
v___x_1523_ = lean_array_uset(v_bs_x27_1513_, v_i_1498_, v___y_1519_);
v_i_1498_ = v___x_1522_;
v_bs_1499_ = v___x_1523_;
goto _start;
}
else
{
uint8_t v_tag_1526_; 
lean_dec_ref(v_bs_x27_1513_);
lean_dec_ref(v___x_1496_);
lean_dec(v_tail_1495_);
lean_dec(v___x_1494_);
lean_dec_ref(v___x_1493_);
lean_dec_ref(v_ysx2_1491_);
lean_dec_ref(v___x_1490_);
lean_dec(v___x_1489_);
lean_dec(v_indName_1488_);
lean_dec_ref(v_info_1487_);
lean_dec_ref(v_xs2_1486_);
lean_dec_ref(v_xs1_1485_);
lean_dec_ref(v_P_1484_);
lean_dec_ref(v_ctorArgs_1483_);
v_tag_1526_ = 1;
struct lean_results_1 _res = {v___y_1519_, v_tag_1526_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg___boxed(lean_object** _args){
lean_object* v_ctorArgs_1527_ = _args[0];
lean_object* v_P_1528_ = _args[1];
lean_object* v_xs1_1529_ = _args[2];
lean_object* v_xs2_1530_ = _args[3];
lean_object* v_info_1531_ = _args[4];
lean_object* v_indName_1532_ = _args[5];
lean_object* v___x_1533_ = _args[6];
lean_object* v___x_1534_ = _args[7];
lean_object* v_ysx2_1535_ = _args[8];
lean_object* v___y_1536_ = _args[9];
lean_object* v___x_1537_ = _args[10];
lean_object* v___x_1538_ = _args[11];
lean_object* v_tail_1539_ = _args[12];
lean_object* v___x_1540_ = _args[13];
lean_object* v_sz_1541_ = _args[14];
lean_object* v_i_1542_ = _args[15];
lean_object* v_bs_1543_ = _args[16];
lean_object* v___y_1544_ = _args[17];
lean_object* v___y_1545_ = _args[18];
lean_object* v___y_1546_ = _args[19];
lean_object* v___y_1547_ = _args[20];
lean_object* v___y_1548_ = _args[21];
_start:
{
uint8_t v___y_14713__boxed_1549_; size_t v_sz_boxed_1550_; size_t v_i_boxed_1551_; lean_object* v_res_1552_; 
v___y_14713__boxed_1549_ = lean_unbox(v___y_1536_);
v_sz_boxed_1550_ = lean_unbox_usize(v_sz_1541_);
lean_dec(v_sz_1541_);
v_i_boxed_1551_ = lean_unbox_usize(v_i_1542_);
lean_dec(v_i_1542_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg(v_ctorArgs_1527_, v_P_1528_, v_xs1_1529_, v_xs2_1530_, v_info_1531_, v_indName_1532_, v___x_1533_, v___x_1534_, v_ysx2_1535_, v___y_14713__boxed_1549_, v___x_1537_, v___x_1538_, v_tail_1539_, v___x_1540_, v_sz_boxed_1550_, v_i_boxed_1551_, v_bs_1543_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_);
v_res_1552_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1552_, 0, _res.v0);
}
lean_dec(v___y_1547_);
lean_dec_ref(v___y_1546_);
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
return v_res_1552_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__1(lean_object* v___x_1553_, lean_object* v_t1_1554_, lean_object* v_ctorArgs_1555_, lean_object* v_P_1556_, lean_object* v_xs1_1557_, lean_object* v_xs2_1558_, lean_object* v_info_1559_, lean_object* v_name_1560_, lean_object* v___x_1561_, lean_object* v___x_1562_, lean_object* v_ysx2_1563_, uint8_t v___y_1564_, lean_object* v___x_1565_, lean_object* v_tail_1566_, lean_object* v___x_1567_, lean_object* v___x_1568_, lean_object* v___x_1569_, lean_object* v_ysx1_1570_, uint8_t v___x_1571_, uint8_t v___x_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_){
_start:
{
lean_object* v___y_1578_; uint8_t v___y_1579_; 
lean_inc(v___x_1553_);
{
struct lean_results_1 _res = l_Lean_Meta_arrowDomainsN(v___x_1553_, v_t1_1554_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
v___y_1578_ = _res.v0;
v___y_1579_ = _res.v1;
}
if (v___y_1579_ == 0)
{
size_t v_sz_1580_; size_t v___x_1581_; lean_object* v___y_1582_; uint8_t v___y_1583_; 
v_sz_1580_ = lean_array_size(v___y_1578_);
v___x_1581_ = ((size_t)0ULL);
lean_inc_ref(v_ysx2_1563_);
lean_inc_ref(v_xs2_1558_);
lean_inc_ref(v_xs1_1557_);
lean_inc_ref(v_P_1556_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg(v_ctorArgs_1555_, v_P_1556_, v_xs1_1557_, v_xs2_1558_, v_info_1559_, v_name_1560_, v___x_1561_, v___x_1562_, v_ysx2_1563_, v___y_1564_, v___x_1565_, v___x_1553_, v_tail_1566_, v___x_1567_, v_sz_1580_, v___x_1581_, v___y_1578_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
v___y_1582_ = _res.v0;
v___y_1583_ = _res.v1;
}
if (v___y_1583_ == 0)
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; lean_object* v___y_1591_; uint8_t v___y_1592_; 
v___x_1584_ = l_Lean_mkAppN(v___x_1568_, v___y_1582_);
lean_dec(v___y_1582_);
v___x_1585_ = lean_array_push(v___x_1569_, v_P_1556_);
v___x_1586_ = l_Array_append___redArg(v___x_1585_, v_xs1_1557_);
lean_dec_ref(v_xs1_1557_);
v___x_1587_ = l_Array_append___redArg(v___x_1586_, v_ysx1_1570_);
v___x_1588_ = l_Array_append___redArg(v___x_1587_, v_xs2_1558_);
lean_dec_ref(v_xs2_1558_);
v___x_1589_ = l_Array_append___redArg(v___x_1588_, v_ysx2_1563_);
lean_dec_ref(v_ysx2_1563_);
v___x_1590_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1589_, v___x_1584_, v___x_1571_, v___x_1572_, v___x_1571_, v___x_1572_, v___x_1590_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
v___y_1591_ = _res.v0;
v___y_1592_ = _res.v1;
}
lean_dec_ref(v___x_1589_);
struct lean_results_1 _res = {v___y_1591_, v___y_1592_};
return _res;
}
else
{
uint8_t v_tag_1593_; 
lean_dec_ref(v___x_1569_);
lean_dec_ref(v___x_1568_);
lean_dec_ref(v_ysx2_1563_);
lean_dec_ref(v_xs2_1558_);
lean_dec_ref(v_xs1_1557_);
lean_dec_ref(v_P_1556_);
v_tag_1593_ = 1;
struct lean_results_1 _res = {v___y_1582_, v_tag_1593_};
return _res;
}
}
else
{
uint8_t v_tag_1594_; 
lean_dec_ref(v___x_1569_);
lean_dec_ref(v___x_1568_);
lean_dec_ref(v___x_1567_);
lean_dec(v_tail_1566_);
lean_dec_ref(v___x_1565_);
lean_dec_ref(v_ysx2_1563_);
lean_dec_ref(v___x_1562_);
lean_dec(v___x_1561_);
lean_dec(v_name_1560_);
lean_dec_ref(v_info_1559_);
lean_dec_ref(v_xs2_1558_);
lean_dec_ref(v_xs1_1557_);
lean_dec_ref(v_P_1556_);
lean_dec_ref(v_ctorArgs_1555_);
lean_dec(v___x_1553_);
v_tag_1594_ = 1;
struct lean_results_1 _res = {v___y_1578_, v_tag_1594_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__1___boxed(lean_object** _args){
lean_object* v___x_1595_ = _args[0];
lean_object* v_t1_1596_ = _args[1];
lean_object* v_ctorArgs_1597_ = _args[2];
lean_object* v_P_1598_ = _args[3];
lean_object* v_xs1_1599_ = _args[4];
lean_object* v_xs2_1600_ = _args[5];
lean_object* v_info_1601_ = _args[6];
lean_object* v_name_1602_ = _args[7];
lean_object* v___x_1603_ = _args[8];
lean_object* v___x_1604_ = _args[9];
lean_object* v_ysx2_1605_ = _args[10];
lean_object* v___y_1606_ = _args[11];
lean_object* v___x_1607_ = _args[12];
lean_object* v_tail_1608_ = _args[13];
lean_object* v___x_1609_ = _args[14];
lean_object* v___x_1610_ = _args[15];
lean_object* v___x_1611_ = _args[16];
lean_object* v_ysx1_1612_ = _args[17];
lean_object* v___x_1613_ = _args[18];
lean_object* v___x_1614_ = _args[19];
lean_object* v___y_1615_ = _args[20];
lean_object* v___y_1616_ = _args[21];
lean_object* v___y_1617_ = _args[22];
lean_object* v___y_1618_ = _args[23];
lean_object* v___y_1619_ = _args[24];
_start:
{
uint8_t v___y_14798__boxed_1620_; uint8_t v___x_14804__boxed_1621_; uint8_t v___x_14805__boxed_1622_; lean_object* v_res_1623_; 
v___y_14798__boxed_1620_ = lean_unbox(v___y_1606_);
v___x_14804__boxed_1621_ = lean_unbox(v___x_1613_);
v___x_14805__boxed_1622_ = lean_unbox(v___x_1614_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__1(v___x_1595_, v_t1_1596_, v_ctorArgs_1597_, v_P_1598_, v_xs1_1599_, v_xs2_1600_, v_info_1601_, v_name_1602_, v___x_1603_, v___x_1604_, v_ysx2_1605_, v___y_14798__boxed_1620_, v___x_1607_, v_tail_1608_, v___x_1609_, v___x_1610_, v___x_1611_, v_ysx1_1612_, v___x_14804__boxed_1621_, v___x_14805__boxed_1622_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
v_res_1623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1623_, 0, _res.v0);
}
lean_dec(v___y_1618_);
lean_dec_ref(v___y_1617_);
lean_dec(v___y_1616_);
lean_dec_ref(v___y_1615_);
lean_dec_ref(v_ysx1_1612_);
return v_res_1623_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__2(lean_object* v___x_1624_, lean_object* v_ysx1_1625_, lean_object* v___x_1626_, lean_object* v_t1_1627_, lean_object* v_ctorArgs_1628_, lean_object* v_P_1629_, lean_object* v_xs1_1630_, lean_object* v_xs2_1631_, lean_object* v_info_1632_, lean_object* v_name_1633_, lean_object* v___x_1634_, lean_object* v___x_1635_, uint8_t v___y_1636_, lean_object* v___x_1637_, lean_object* v_tail_1638_, lean_object* v___x_1639_, lean_object* v___x_1640_, uint8_t v___x_1641_, uint8_t v___x_1642_, lean_object* v_ysx2_1643_, lean_object* v___t2_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_){
_start:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___f_1654_; 
v___x_1650_ = l_Lean_mkAppN(v___x_1624_, v_ysx1_1625_);
v___x_1651_ = lean_box(v___y_1636_);
v___x_1652_ = lean_box(v___x_1641_);
v___x_1653_ = lean_box(v___x_1642_);
lean_inc_ref(v_ysx2_1643_);
v___f_1654_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__1___boxed), 25, 20);
lean_closure_set(v___f_1654_, 0, v___x_1626_);
lean_closure_set(v___f_1654_, 1, v_t1_1627_);
lean_closure_set(v___f_1654_, 2, v_ctorArgs_1628_);
lean_closure_set(v___f_1654_, 3, v_P_1629_);
lean_closure_set(v___f_1654_, 4, v_xs1_1630_);
lean_closure_set(v___f_1654_, 5, v_xs2_1631_);
lean_closure_set(v___f_1654_, 6, v_info_1632_);
lean_closure_set(v___f_1654_, 7, v_name_1633_);
lean_closure_set(v___f_1654_, 8, v___x_1634_);
lean_closure_set(v___f_1654_, 9, v___x_1635_);
lean_closure_set(v___f_1654_, 10, v_ysx2_1643_);
lean_closure_set(v___f_1654_, 11, v___x_1651_);
lean_closure_set(v___f_1654_, 12, v___x_1637_);
lean_closure_set(v___f_1654_, 13, v_tail_1638_);
lean_closure_set(v___f_1654_, 14, v___x_1639_);
lean_closure_set(v___f_1654_, 15, v___x_1650_);
lean_closure_set(v___f_1654_, 16, v___x_1640_);
lean_closure_set(v___f_1654_, 17, v_ysx1_1625_);
lean_closure_set(v___f_1654_, 18, v___x_1652_);
lean_closure_set(v___f_1654_, 19, v___x_1653_);
return l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___redArg(v_ysx2_1643_, v___f_1654_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__2___boxed(lean_object** _args){
lean_object* v___x_1657_ = _args[0];
lean_object* v_ysx1_1658_ = _args[1];
lean_object* v___x_1659_ = _args[2];
lean_object* v_t1_1660_ = _args[3];
lean_object* v_ctorArgs_1661_ = _args[4];
lean_object* v_P_1662_ = _args[5];
lean_object* v_xs1_1663_ = _args[6];
lean_object* v_xs2_1664_ = _args[7];
lean_object* v_info_1665_ = _args[8];
lean_object* v_name_1666_ = _args[9];
lean_object* v___x_1667_ = _args[10];
lean_object* v___x_1668_ = _args[11];
lean_object* v___y_1669_ = _args[12];
lean_object* v___x_1670_ = _args[13];
lean_object* v_tail_1671_ = _args[14];
lean_object* v___x_1672_ = _args[15];
lean_object* v___x_1673_ = _args[16];
lean_object* v___x_1674_ = _args[17];
lean_object* v___x_1675_ = _args[18];
lean_object* v_ysx2_1676_ = _args[19];
lean_object* v___t2_1677_ = _args[20];
lean_object* v___y_1678_ = _args[21];
lean_object* v___y_1679_ = _args[22];
lean_object* v___y_1680_ = _args[23];
lean_object* v___y_1681_ = _args[24];
lean_object* v___y_1682_ = _args[25];
_start:
{
uint8_t v___y_14881__boxed_1683_; uint8_t v___x_14886__boxed_1684_; uint8_t v___x_14887__boxed_1685_; lean_object* v_res_1686_; 
v___y_14881__boxed_1683_ = lean_unbox(v___y_1669_);
v___x_14886__boxed_1684_ = lean_unbox(v___x_1674_);
v___x_14887__boxed_1685_ = lean_unbox(v___x_1675_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__2(v___x_1657_, v_ysx1_1658_, v___x_1659_, v_t1_1660_, v_ctorArgs_1661_, v_P_1662_, v_xs1_1663_, v_xs2_1664_, v_info_1665_, v_name_1666_, v___x_1667_, v___x_1668_, v___y_14881__boxed_1683_, v___x_1670_, v_tail_1671_, v___x_1672_, v___x_1673_, v___x_14886__boxed_1684_, v___x_14887__boxed_1685_, v_ysx2_1676_, v___t2_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v_res_1686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1686_, 0, _res.v0);
}
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
lean_dec_ref(v___t2_1677_);
return v_res_1686_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__3(lean_object* v___x_1687_, lean_object* v___x_1688_, lean_object* v_ctorArgs_1689_, lean_object* v_P_1690_, lean_object* v_xs1_1691_, lean_object* v_xs2_1692_, lean_object* v_info_1693_, lean_object* v_name_1694_, lean_object* v___x_1695_, lean_object* v___x_1696_, uint8_t v___y_1697_, lean_object* v___x_1698_, lean_object* v_tail_1699_, lean_object* v___x_1700_, lean_object* v___x_1701_, uint8_t v___x_1702_, uint8_t v___x_1703_, lean_object* v_a_1704_, lean_object* v___x_1705_, lean_object* v_ysx1_1706_, lean_object* v_t1_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_){
_start:
{
lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___f_1716_; 
v___x_1713_ = lean_box(v___y_1697_);
v___x_1714_ = lean_box(v___x_1702_);
v___x_1715_ = lean_box(v___x_1703_);
v___f_1716_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__2___boxed), 26, 19);
lean_closure_set(v___f_1716_, 0, v___x_1687_);
lean_closure_set(v___f_1716_, 1, v_ysx1_1706_);
lean_closure_set(v___f_1716_, 2, v___x_1688_);
lean_closure_set(v___f_1716_, 3, v_t1_1707_);
lean_closure_set(v___f_1716_, 4, v_ctorArgs_1689_);
lean_closure_set(v___f_1716_, 5, v_P_1690_);
lean_closure_set(v___f_1716_, 6, v_xs1_1691_);
lean_closure_set(v___f_1716_, 7, v_xs2_1692_);
lean_closure_set(v___f_1716_, 8, v_info_1693_);
lean_closure_set(v___f_1716_, 9, v_name_1694_);
lean_closure_set(v___f_1716_, 10, v___x_1695_);
lean_closure_set(v___f_1716_, 11, v___x_1696_);
lean_closure_set(v___f_1716_, 12, v___x_1713_);
lean_closure_set(v___f_1716_, 13, v___x_1698_);
lean_closure_set(v___f_1716_, 14, v_tail_1699_);
lean_closure_set(v___f_1716_, 15, v___x_1700_);
lean_closure_set(v___f_1716_, 16, v___x_1701_);
lean_closure_set(v___f_1716_, 17, v___x_1714_);
lean_closure_set(v___f_1716_, 18, v___x_1715_);
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_a_1704_, v___x_1705_, v___f_1716_, v___x_1702_, v___x_1702_, v___y_1708_, v___y_1709_, v___y_1710_, v___y_1711_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__3___boxed(lean_object** _args){
lean_object* v___x_1719_ = _args[0];
lean_object* v___x_1720_ = _args[1];
lean_object* v_ctorArgs_1721_ = _args[2];
lean_object* v_P_1722_ = _args[3];
lean_object* v_xs1_1723_ = _args[4];
lean_object* v_xs2_1724_ = _args[5];
lean_object* v_info_1725_ = _args[6];
lean_object* v_name_1726_ = _args[7];
lean_object* v___x_1727_ = _args[8];
lean_object* v___x_1728_ = _args[9];
lean_object* v___y_1729_ = _args[10];
lean_object* v___x_1730_ = _args[11];
lean_object* v_tail_1731_ = _args[12];
lean_object* v___x_1732_ = _args[13];
lean_object* v___x_1733_ = _args[14];
lean_object* v___x_1734_ = _args[15];
lean_object* v___x_1735_ = _args[16];
lean_object* v_a_1736_ = _args[17];
lean_object* v___x_1737_ = _args[18];
lean_object* v_ysx1_1738_ = _args[19];
lean_object* v_t1_1739_ = _args[20];
lean_object* v___y_1740_ = _args[21];
lean_object* v___y_1741_ = _args[22];
lean_object* v___y_1742_ = _args[23];
lean_object* v___y_1743_ = _args[24];
lean_object* v___y_1744_ = _args[25];
_start:
{
uint8_t v___y_14945__boxed_1745_; uint8_t v___x_14950__boxed_1746_; uint8_t v___x_14951__boxed_1747_; lean_object* v_res_1748_; 
v___y_14945__boxed_1745_ = lean_unbox(v___y_1729_);
v___x_14950__boxed_1746_ = lean_unbox(v___x_1734_);
v___x_14951__boxed_1747_ = lean_unbox(v___x_1735_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__3(v___x_1719_, v___x_1720_, v_ctorArgs_1721_, v_P_1722_, v_xs1_1723_, v_xs2_1724_, v_info_1725_, v_name_1726_, v___x_1727_, v___x_1728_, v___y_14945__boxed_1745_, v___x_1730_, v_tail_1731_, v___x_1732_, v___x_1733_, v___x_14950__boxed_1746_, v___x_14951__boxed_1747_, v_a_1736_, v___x_1737_, v_ysx1_1738_, v_t1_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_);
v_res_1748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1748_, 0, _res.v0);
}
lean_dec(v___y_1743_);
lean_dec_ref(v___y_1742_);
lean_dec(v___y_1741_);
lean_dec_ref(v___y_1740_);
return v_res_1748_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__4(lean_object* v_t1_1749_, lean_object* v___f_1750_, lean_object* v___x_1751_, lean_object* v_t2_1752_, lean_object* v_numIndices_1753_, lean_object* v___x_1754_, lean_object* v_ctorArgs_1755_, lean_object* v_P_1756_, lean_object* v_xs1_1757_, lean_object* v_xs2_1758_, lean_object* v_info_1759_, lean_object* v_name_1760_, lean_object* v___x_1761_, uint8_t v___y_1762_, lean_object* v___x_1763_, lean_object* v_tail_1764_, lean_object* v___x_1765_, uint8_t v___x_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
lean_object* v___y_1772_; uint8_t v___y_1773_; 
lean_inc_ref(v_t1_1749_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_t1_1749_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
v___y_1772_ = _res.v0;
v___y_1773_ = _res.v1;
}
if (v___y_1773_ == 0)
{
lean_object* v___x_1774_; uint8_t v___x_1775_; lean_object* v___y_1776_; uint8_t v___y_1777_; 
v___x_1774_ = l_Lean_Expr_bindingDomain_x21(v___y_1772_);
lean_dec(v___y_1772_);
v___x_1775_ = 0;
lean_inc_ref(v___f_1750_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___redArg(v___x_1774_, v___f_1750_, v___x_1775_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
v___y_1776_ = _res.v0;
v___y_1777_ = _res.v1;
}
if (v___y_1777_ == 0)
{
lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___y_1781_; uint8_t v___y_1782_; 
v___x_1778_ = lean_unsigned_to_nat(1u);
v___x_1779_ = lean_mk_empty_array_with_capacity(v___x_1778_);
lean_inc(v___y_1776_);
lean_inc_ref(v___x_1779_);
v___x_1780_ = lean_array_push(v___x_1779_, v___y_1776_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_t1_1749_, v___x_1780_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
lean_dec_ref(v___x_1780_);
if (v___y_1782_ == 0)
{
lean_object* v___x_1783_; lean_object* v___y_1784_; uint8_t v___y_1785_; 
v___x_1783_ = l_Lean_Expr_app___override(v___x_1751_, v___y_1776_);
lean_inc_ref(v_t2_1752_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_t2_1752_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
v___y_1784_ = _res.v0;
v___y_1785_ = _res.v1;
}
if (v___y_1785_ == 0)
{
lean_object* v___x_1786_; lean_object* v___y_1787_; uint8_t v___y_1788_; 
v___x_1786_ = l_Lean_Expr_bindingDomain_x21(v___y_1784_);
lean_dec(v___y_1784_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__2___redArg(v___x_1786_, v___f_1750_, v___x_1775_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
v___y_1787_ = _res.v0;
v___y_1788_ = _res.v1;
}
if (v___y_1788_ == 0)
{
lean_object* v___x_1789_; lean_object* v___y_1790_; uint8_t v___y_1791_; 
lean_inc_ref(v___x_1779_);
v___x_1789_ = lean_array_push(v___x_1779_, v___y_1787_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_t2_1752_, v___x_1789_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
v___y_1790_ = _res.v0;
v___y_1791_ = _res.v1;
}
if (v___y_1791_ == 0)
{
lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___f_1797_; 
v___x_1792_ = lean_nat_add(v_numIndices_1753_, v___x_1778_);
v___x_1793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1792_);
v___x_1794_ = lean_box(v___y_1762_);
v___x_1795_ = lean_box(v___x_1775_);
v___x_1796_ = lean_box(v___x_1766_);
lean_inc_ref(v___x_1793_);
v___f_1797_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__3___boxed), 26, 19);
lean_closure_set(v___f_1797_, 0, v___x_1783_);
lean_closure_set(v___f_1797_, 1, v___x_1754_);
lean_closure_set(v___f_1797_, 2, v_ctorArgs_1755_);
lean_closure_set(v___f_1797_, 3, v_P_1756_);
lean_closure_set(v___f_1797_, 4, v_xs1_1757_);
lean_closure_set(v___f_1797_, 5, v_xs2_1758_);
lean_closure_set(v___f_1797_, 6, v_info_1759_);
lean_closure_set(v___f_1797_, 7, v_name_1760_);
lean_closure_set(v___f_1797_, 8, v___x_1761_);
lean_closure_set(v___f_1797_, 9, v___x_1789_);
lean_closure_set(v___f_1797_, 10, v___x_1794_);
lean_closure_set(v___f_1797_, 11, v___x_1763_);
lean_closure_set(v___f_1797_, 12, v_tail_1764_);
lean_closure_set(v___f_1797_, 13, v___x_1765_);
lean_closure_set(v___f_1797_, 14, v___x_1779_);
lean_closure_set(v___f_1797_, 15, v___x_1795_);
lean_closure_set(v___f_1797_, 16, v___x_1796_);
lean_closure_set(v___f_1797_, 17, v___y_1790_);
lean_closure_set(v___f_1797_, 18, v___x_1793_);
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v___y_1781_, v___x_1793_, v___f_1797_, v___x_1775_, v___x_1775_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
}
else
{
lean_dec_ref(v___x_1789_);
lean_dec_ref(v___x_1783_);
lean_dec(v___y_1781_);
lean_dec_ref(v___x_1779_);
lean_dec_ref(v___x_1765_);
lean_dec(v_tail_1764_);
lean_dec_ref(v___x_1763_);
lean_dec(v___x_1761_);
lean_dec(v_name_1760_);
lean_dec_ref(v_info_1759_);
lean_dec_ref(v_xs2_1758_);
lean_dec_ref(v_xs1_1757_);
lean_dec_ref(v_P_1756_);
lean_dec_ref(v_ctorArgs_1755_);
lean_dec(v___x_1754_);
struct lean_results_1 _res = {v___y_1790_, v___y_1791_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1783_);
lean_dec(v___y_1781_);
lean_dec_ref(v___x_1779_);
lean_dec_ref(v___x_1765_);
lean_dec(v_tail_1764_);
lean_dec_ref(v___x_1763_);
lean_dec(v___x_1761_);
lean_dec(v_name_1760_);
lean_dec_ref(v_info_1759_);
lean_dec_ref(v_xs2_1758_);
lean_dec_ref(v_xs1_1757_);
lean_dec_ref(v_P_1756_);
lean_dec_ref(v_ctorArgs_1755_);
lean_dec(v___x_1754_);
lean_dec_ref(v_t2_1752_);
struct lean_results_1 _res = {v___y_1787_, v___y_1788_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1783_);
lean_dec(v___y_1781_);
lean_dec_ref(v___x_1779_);
lean_dec_ref(v___x_1765_);
lean_dec(v_tail_1764_);
lean_dec_ref(v___x_1763_);
lean_dec(v___x_1761_);
lean_dec(v_name_1760_);
lean_dec_ref(v_info_1759_);
lean_dec_ref(v_xs2_1758_);
lean_dec_ref(v_xs1_1757_);
lean_dec_ref(v_P_1756_);
lean_dec_ref(v_ctorArgs_1755_);
lean_dec(v___x_1754_);
lean_dec_ref(v_t2_1752_);
lean_dec_ref(v___f_1750_);
struct lean_results_1 _res = {v___y_1784_, v___y_1785_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1779_);
lean_dec(v___y_1776_);
lean_dec_ref(v___x_1765_);
lean_dec(v_tail_1764_);
lean_dec_ref(v___x_1763_);
lean_dec(v___x_1761_);
lean_dec(v_name_1760_);
lean_dec_ref(v_info_1759_);
lean_dec_ref(v_xs2_1758_);
lean_dec_ref(v_xs1_1757_);
lean_dec_ref(v_P_1756_);
lean_dec_ref(v_ctorArgs_1755_);
lean_dec(v___x_1754_);
lean_dec_ref(v_t2_1752_);
lean_dec_ref(v___x_1751_);
lean_dec_ref(v___f_1750_);
struct lean_results_1 _res = {v___y_1781_, v___y_1782_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1765_);
lean_dec(v_tail_1764_);
lean_dec_ref(v___x_1763_);
lean_dec(v___x_1761_);
lean_dec(v_name_1760_);
lean_dec_ref(v_info_1759_);
lean_dec_ref(v_xs2_1758_);
lean_dec_ref(v_xs1_1757_);
lean_dec_ref(v_P_1756_);
lean_dec_ref(v_ctorArgs_1755_);
lean_dec(v___x_1754_);
lean_dec_ref(v_t2_1752_);
lean_dec_ref(v___x_1751_);
lean_dec_ref(v___f_1750_);
lean_dec_ref(v_t1_1749_);
struct lean_results_1 _res = {v___y_1776_, v___y_1777_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1765_);
lean_dec(v_tail_1764_);
lean_dec_ref(v___x_1763_);
lean_dec(v___x_1761_);
lean_dec(v_name_1760_);
lean_dec_ref(v_info_1759_);
lean_dec_ref(v_xs2_1758_);
lean_dec_ref(v_xs1_1757_);
lean_dec_ref(v_P_1756_);
lean_dec_ref(v_ctorArgs_1755_);
lean_dec(v___x_1754_);
lean_dec_ref(v_t2_1752_);
lean_dec_ref(v___x_1751_);
lean_dec_ref(v___f_1750_);
lean_dec_ref(v_t1_1749_);
struct lean_results_1 _res = {v___y_1772_, v___y_1773_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__4___boxed(lean_object** _args){
lean_object* v_t1_1800_ = _args[0];
lean_object* v___f_1801_ = _args[1];
lean_object* v___x_1802_ = _args[2];
lean_object* v_t2_1803_ = _args[3];
lean_object* v_numIndices_1804_ = _args[4];
lean_object* v___x_1805_ = _args[5];
lean_object* v_ctorArgs_1806_ = _args[6];
lean_object* v_P_1807_ = _args[7];
lean_object* v_xs1_1808_ = _args[8];
lean_object* v_xs2_1809_ = _args[9];
lean_object* v_info_1810_ = _args[10];
lean_object* v_name_1811_ = _args[11];
lean_object* v___x_1812_ = _args[12];
lean_object* v___y_1813_ = _args[13];
lean_object* v___x_1814_ = _args[14];
lean_object* v_tail_1815_ = _args[15];
lean_object* v___x_1816_ = _args[16];
lean_object* v___x_1817_ = _args[17];
lean_object* v___y_1818_ = _args[18];
lean_object* v___y_1819_ = _args[19];
lean_object* v___y_1820_ = _args[20];
lean_object* v___y_1821_ = _args[21];
lean_object* v___y_1822_ = _args[22];
_start:
{
uint8_t v___y_15025__boxed_1823_; uint8_t v___x_15029__boxed_1824_; lean_object* v_res_1825_; 
v___y_15025__boxed_1823_ = lean_unbox(v___y_1813_);
v___x_15029__boxed_1824_ = lean_unbox(v___x_1817_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__4(v_t1_1800_, v___f_1801_, v___x_1802_, v_t2_1803_, v_numIndices_1804_, v___x_1805_, v_ctorArgs_1806_, v_P_1807_, v_xs1_1808_, v_xs2_1809_, v_info_1810_, v_name_1811_, v___x_1812_, v___y_15025__boxed_1823_, v___x_1814_, v_tail_1815_, v___x_1816_, v___x_15029__boxed_1824_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_);
v_res_1825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1825_, 0, _res.v0);
}
lean_dec(v___y_1821_);
lean_dec_ref(v___y_1820_);
lean_dec(v___y_1819_);
lean_dec_ref(v___y_1818_);
lean_dec(v_numIndices_1804_);
return v_res_1825_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__5(lean_object* v___x_1826_, lean_object* v_xs1_1827_, lean_object* v_t1_1828_, lean_object* v___f_1829_, lean_object* v_numIndices_1830_, lean_object* v___x_1831_, lean_object* v_ctorArgs_1832_, lean_object* v_P_1833_, lean_object* v_info_1834_, lean_object* v_name_1835_, lean_object* v___x_1836_, uint8_t v___y_1837_, lean_object* v_tail_1838_, lean_object* v___x_1839_, uint8_t v___x_1840_, lean_object* v_xs2_1841_, lean_object* v_t2_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_){
_start:
{
lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___f_1851_; 
lean_inc_ref(v___x_1826_);
v___x_1848_ = l_Lean_mkAppN(v___x_1826_, v_xs1_1827_);
v___x_1849_ = lean_box(v___y_1837_);
v___x_1850_ = lean_box(v___x_1840_);
lean_inc_ref(v_xs2_1841_);
v___f_1851_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__4___boxed), 23, 18);
lean_closure_set(v___f_1851_, 0, v_t1_1828_);
lean_closure_set(v___f_1851_, 1, v___f_1829_);
lean_closure_set(v___f_1851_, 2, v___x_1848_);
lean_closure_set(v___f_1851_, 3, v_t2_1842_);
lean_closure_set(v___f_1851_, 4, v_numIndices_1830_);
lean_closure_set(v___f_1851_, 5, v___x_1831_);
lean_closure_set(v___f_1851_, 6, v_ctorArgs_1832_);
lean_closure_set(v___f_1851_, 7, v_P_1833_);
lean_closure_set(v___f_1851_, 8, v_xs1_1827_);
lean_closure_set(v___f_1851_, 9, v_xs2_1841_);
lean_closure_set(v___f_1851_, 10, v_info_1834_);
lean_closure_set(v___f_1851_, 11, v_name_1835_);
lean_closure_set(v___f_1851_, 12, v___x_1836_);
lean_closure_set(v___f_1851_, 13, v___x_1849_);
lean_closure_set(v___f_1851_, 14, v___x_1826_);
lean_closure_set(v___f_1851_, 15, v_tail_1838_);
lean_closure_set(v___f_1851_, 16, v___x_1839_);
lean_closure_set(v___f_1851_, 17, v___x_1850_);
return l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___redArg(v_xs2_1841_, v___f_1851_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__5___boxed(lean_object** _args){
lean_object* v___x_1854_ = _args[0];
lean_object* v_xs1_1855_ = _args[1];
lean_object* v_t1_1856_ = _args[2];
lean_object* v___f_1857_ = _args[3];
lean_object* v_numIndices_1858_ = _args[4];
lean_object* v___x_1859_ = _args[5];
lean_object* v_ctorArgs_1860_ = _args[6];
lean_object* v_P_1861_ = _args[7];
lean_object* v_info_1862_ = _args[8];
lean_object* v_name_1863_ = _args[9];
lean_object* v___x_1864_ = _args[10];
lean_object* v___y_1865_ = _args[11];
lean_object* v_tail_1866_ = _args[12];
lean_object* v___x_1867_ = _args[13];
lean_object* v___x_1868_ = _args[14];
lean_object* v_xs2_1869_ = _args[15];
lean_object* v_t2_1870_ = _args[16];
lean_object* v___y_1871_ = _args[17];
lean_object* v___y_1872_ = _args[18];
lean_object* v___y_1873_ = _args[19];
lean_object* v___y_1874_ = _args[20];
lean_object* v___y_1875_ = _args[21];
_start:
{
uint8_t v___y_15125__boxed_1876_; uint8_t v___x_15128__boxed_1877_; lean_object* v_res_1878_; 
v___y_15125__boxed_1876_ = lean_unbox(v___y_1865_);
v___x_15128__boxed_1877_ = lean_unbox(v___x_1868_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__5(v___x_1854_, v_xs1_1855_, v_t1_1856_, v___f_1857_, v_numIndices_1858_, v___x_1859_, v_ctorArgs_1860_, v_P_1861_, v_info_1862_, v_name_1863_, v___x_1864_, v___y_15125__boxed_1876_, v_tail_1866_, v___x_1867_, v___x_15128__boxed_1877_, v_xs2_1869_, v_t2_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v_res_1878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1878_, 0, _res.v0);
}
lean_dec(v___y_1874_);
lean_dec_ref(v___y_1873_);
lean_dec(v___y_1872_);
lean_dec_ref(v___y_1871_);
return v_res_1878_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__6(lean_object* v___x_1879_, lean_object* v___f_1880_, lean_object* v_numIndices_1881_, lean_object* v___x_1882_, lean_object* v_ctorArgs_1883_, lean_object* v_P_1884_, lean_object* v_info_1885_, lean_object* v_name_1886_, lean_object* v___x_1887_, uint8_t v___y_1888_, lean_object* v_tail_1889_, lean_object* v___x_1890_, uint8_t v___x_1891_, lean_object* v_a_1892_, lean_object* v___x_1893_, lean_object* v_xs1_1894_, lean_object* v_t1_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_){
_start:
{
lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___f_1903_; uint8_t v___x_1904_; 
v___x_1901_ = lean_box(v___y_1888_);
v___x_1902_ = lean_box(v___x_1891_);
v___f_1903_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__5___boxed), 22, 15);
lean_closure_set(v___f_1903_, 0, v___x_1879_);
lean_closure_set(v___f_1903_, 1, v_xs1_1894_);
lean_closure_set(v___f_1903_, 2, v_t1_1895_);
lean_closure_set(v___f_1903_, 3, v___f_1880_);
lean_closure_set(v___f_1903_, 4, v_numIndices_1881_);
lean_closure_set(v___f_1903_, 5, v___x_1882_);
lean_closure_set(v___f_1903_, 6, v_ctorArgs_1883_);
lean_closure_set(v___f_1903_, 7, v_P_1884_);
lean_closure_set(v___f_1903_, 8, v_info_1885_);
lean_closure_set(v___f_1903_, 9, v_name_1886_);
lean_closure_set(v___f_1903_, 10, v___x_1887_);
lean_closure_set(v___f_1903_, 11, v___x_1901_);
lean_closure_set(v___f_1903_, 12, v_tail_1889_);
lean_closure_set(v___f_1903_, 13, v___x_1890_);
lean_closure_set(v___f_1903_, 14, v___x_1902_);
v___x_1904_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_a_1892_, v___x_1893_, v___f_1903_, v___x_1904_, v___x_1904_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__6___boxed(lean_object** _args){
lean_object* v___x_1907_ = _args[0];
lean_object* v___f_1908_ = _args[1];
lean_object* v_numIndices_1909_ = _args[2];
lean_object* v___x_1910_ = _args[3];
lean_object* v_ctorArgs_1911_ = _args[4];
lean_object* v_P_1912_ = _args[5];
lean_object* v_info_1913_ = _args[6];
lean_object* v_name_1914_ = _args[7];
lean_object* v___x_1915_ = _args[8];
lean_object* v___y_1916_ = _args[9];
lean_object* v_tail_1917_ = _args[10];
lean_object* v___x_1918_ = _args[11];
lean_object* v___x_1919_ = _args[12];
lean_object* v_a_1920_ = _args[13];
lean_object* v___x_1921_ = _args[14];
lean_object* v_xs1_1922_ = _args[15];
lean_object* v_t1_1923_ = _args[16];
lean_object* v___y_1924_ = _args[17];
lean_object* v___y_1925_ = _args[18];
lean_object* v___y_1926_ = _args[19];
lean_object* v___y_1927_ = _args[20];
lean_object* v___y_1928_ = _args[21];
_start:
{
uint8_t v___y_15178__boxed_1929_; uint8_t v___x_15181__boxed_1930_; lean_object* v_res_1931_; 
v___y_15178__boxed_1929_ = lean_unbox(v___y_1916_);
v___x_15181__boxed_1930_ = lean_unbox(v___x_1919_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__6(v___x_1907_, v___f_1908_, v_numIndices_1909_, v___x_1910_, v_ctorArgs_1911_, v_P_1912_, v_info_1913_, v_name_1914_, v___x_1915_, v___y_15178__boxed_1929_, v_tail_1917_, v___x_1918_, v___x_15181__boxed_1930_, v_a_1920_, v___x_1921_, v_xs1_1922_, v_t1_1923_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_);
v_res_1931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1931_, 0, _res.v0);
}
lean_dec(v___y_1927_);
lean_dec_ref(v___y_1926_);
lean_dec(v___y_1925_);
lean_dec_ref(v___y_1924_);
return v_res_1931_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__7(lean_object* v_numParams_1932_, lean_object* v___x_1933_, lean_object* v___f_1934_, lean_object* v_numIndices_1935_, lean_object* v___x_1936_, lean_object* v_ctorArgs_1937_, lean_object* v_info_1938_, lean_object* v_name_1939_, lean_object* v___x_1940_, uint8_t v___y_1941_, lean_object* v_tail_1942_, lean_object* v___x_1943_, uint8_t v___x_1944_, lean_object* v_a_1945_, lean_object* v_P_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_){
_start:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___f_1955_; uint8_t v___x_1956_; 
v___x_1952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1952_, 0, v_numParams_1932_);
v___x_1953_ = lean_box(v___y_1941_);
v___x_1954_ = lean_box(v___x_1944_);
lean_inc_ref(v___x_1952_);
lean_inc_ref(v_a_1945_);
v___f_1955_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__6___boxed), 22, 15);
lean_closure_set(v___f_1955_, 0, v___x_1933_);
lean_closure_set(v___f_1955_, 1, v___f_1934_);
lean_closure_set(v___f_1955_, 2, v_numIndices_1935_);
lean_closure_set(v___f_1955_, 3, v___x_1936_);
lean_closure_set(v___f_1955_, 4, v_ctorArgs_1937_);
lean_closure_set(v___f_1955_, 5, v_P_1946_);
lean_closure_set(v___f_1955_, 6, v_info_1938_);
lean_closure_set(v___f_1955_, 7, v_name_1939_);
lean_closure_set(v___f_1955_, 8, v___x_1940_);
lean_closure_set(v___f_1955_, 9, v___x_1953_);
lean_closure_set(v___f_1955_, 10, v_tail_1942_);
lean_closure_set(v___f_1955_, 11, v___x_1943_);
lean_closure_set(v___f_1955_, 12, v___x_1954_);
lean_closure_set(v___f_1955_, 13, v_a_1945_);
lean_closure_set(v___f_1955_, 14, v___x_1952_);
v___x_1956_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_a_1945_, v___x_1952_, v___f_1955_, v___x_1956_, v___x_1956_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__7___boxed(lean_object** _args){
lean_object* v_numParams_1959_ = _args[0];
lean_object* v___x_1960_ = _args[1];
lean_object* v___f_1961_ = _args[2];
lean_object* v_numIndices_1962_ = _args[3];
lean_object* v___x_1963_ = _args[4];
lean_object* v_ctorArgs_1964_ = _args[5];
lean_object* v_info_1965_ = _args[6];
lean_object* v_name_1966_ = _args[7];
lean_object* v___x_1967_ = _args[8];
lean_object* v___y_1968_ = _args[9];
lean_object* v_tail_1969_ = _args[10];
lean_object* v___x_1970_ = _args[11];
lean_object* v___x_1971_ = _args[12];
lean_object* v_a_1972_ = _args[13];
lean_object* v_P_1973_ = _args[14];
lean_object* v___y_1974_ = _args[15];
lean_object* v___y_1975_ = _args[16];
lean_object* v___y_1976_ = _args[17];
lean_object* v___y_1977_ = _args[18];
lean_object* v___y_1978_ = _args[19];
_start:
{
uint8_t v___y_15237__boxed_1979_; uint8_t v___x_15240__boxed_1980_; lean_object* v_res_1981_; 
v___y_15237__boxed_1979_ = lean_unbox(v___y_1968_);
v___x_15240__boxed_1980_ = lean_unbox(v___x_1971_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__7(v_numParams_1959_, v___x_1960_, v___f_1961_, v_numIndices_1962_, v___x_1963_, v_ctorArgs_1964_, v_info_1965_, v_name_1966_, v___x_1967_, v___y_15237__boxed_1979_, v_tail_1969_, v___x_1970_, v___x_15240__boxed_1980_, v_a_1972_, v_P_1973_, v___y_1974_, v___y_1975_, v___y_1976_, v___y_1977_);
v_res_1981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1981_, 0, _res.v0);
}
lean_dec(v___y_1977_);
lean_dec_ref(v___y_1976_);
lean_dec(v___y_1975_);
lean_dec_ref(v___y_1974_);
return v_res_1981_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1982_; lean_object* v___x_1983_; 
v___x_1982_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0);
v___x_1983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1982_);
return v___x_1983_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg(){
_start:
{
lean_object* v___x_1985_; 
v___x_1985_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg___closed__0);
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg___boxed(lean_object* v___dummy_1986_){
_start:
{
lean_object* v_res_1987_; 
v_res_1987_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg();
return v_res_1987_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__0(void){
_start:
{
lean_object* v___x_1988_; lean_object* v___x_1989_; 
v___x_1988_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0);
v___x_1989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1988_);
return v___x_1989_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__1(void){
_start:
{
lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; 
v___x_1990_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__0);
v___x_1991_ = lean_unsigned_to_nat(0u);
v___x_1992_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1992_, 0, v___x_1991_);
lean_ctor_set(v___x_1992_, 1, v___x_1991_);
lean_ctor_set(v___x_1992_, 2, v___x_1991_);
lean_ctor_set(v___x_1992_, 3, v___x_1991_);
lean_ctor_set(v___x_1992_, 4, v___x_1990_);
lean_ctor_set(v___x_1992_, 5, v___x_1990_);
lean_ctor_set(v___x_1992_, 6, v___x_1990_);
lean_ctor_set(v___x_1992_, 7, v___x_1990_);
lean_ctor_set(v___x_1992_, 8, v___x_1990_);
lean_ctor_set(v___x_1992_, 9, v___x_1990_);
lean_ctor_set(v___x_1992_, 10, v___x_1990_);
return v___x_1992_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__2(void){
_start:
{
lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1993_ = lean_unsigned_to_nat(32u);
v___x_1994_ = lean_mk_empty_array_with_capacity(v___x_1993_);
v___x_1995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1995_, 0, v___x_1994_);
return v___x_1995_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__3(void){
_start:
{
size_t v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_1996_ = ((size_t)5ULL);
v___x_1997_ = lean_unsigned_to_nat(0u);
v___x_1998_ = lean_unsigned_to_nat(32u);
v___x_1999_ = lean_mk_empty_array_with_capacity(v___x_1998_);
v___x_2000_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__2);
v___x_2001_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2001_, 0, v___x_2000_);
lean_ctor_set(v___x_2001_, 1, v___x_1999_);
lean_ctor_set(v___x_2001_, 2, v___x_1997_);
lean_ctor_set(v___x_2001_, 3, v___x_1997_);
lean_ctor_set_usize(v___x_2001_, 4, v___x_1996_);
return v___x_2001_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__4(void){
_start:
{
lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2002_ = lean_box(1);
v___x_2003_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__3);
v___x_2004_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__0);
v___x_2005_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2005_, 0, v___x_2004_);
lean_ctor_set(v___x_2005_, 1, v___x_2003_);
lean_ctor_set(v___x_2005_, 2, v___x_2002_);
return v___x_2005_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__6(void){
_start:
{
lean_object* v___x_2007_; lean_object* v___x_2008_; 
v___x_2007_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__5));
v___x_2008_ = l_Lean_stringToMessageData(v___x_2007_);
return v___x_2008_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__8(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; 
v___x_2010_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__7));
v___x_2011_ = l_Lean_stringToMessageData(v___x_2010_);
return v___x_2011_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__10(void){
_start:
{
lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2013_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__9));
v___x_2014_ = l_Lean_stringToMessageData(v___x_2013_);
return v___x_2014_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__12(void){
_start:
{
lean_object* v___x_2016_; lean_object* v___x_2017_; 
v___x_2016_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__11));
v___x_2017_ = l_Lean_stringToMessageData(v___x_2016_);
return v___x_2017_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__14(void){
_start:
{
lean_object* v___x_2019_; lean_object* v___x_2020_; 
v___x_2019_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__13));
v___x_2020_ = l_Lean_stringToMessageData(v___x_2019_);
return v___x_2020_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__16(void){
_start:
{
lean_object* v___x_2022_; lean_object* v___x_2023_; 
v___x_2022_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__15));
v___x_2023_ = l_Lean_stringToMessageData(v___x_2022_);
return v___x_2023_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__18(void){
_start:
{
lean_object* v___x_2025_; lean_object* v___x_2026_; 
v___x_2025_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__17));
v___x_2026_ = l_Lean_stringToMessageData(v___x_2025_);
return v___x_2026_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__20(void){
_start:
{
lean_object* v___x_2028_; lean_object* v___x_2029_; 
v___x_2028_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__19));
v___x_2029_ = l_Lean_stringToMessageData(v___x_2028_);
return v___x_2029_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__22(void){
_start:
{
lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2031_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__21));
v___x_2032_ = l_Lean_stringToMessageData(v___x_2031_);
return v___x_2032_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__24(void){
_start:
{
lean_object* v___x_2034_; lean_object* v___x_2035_; 
v___x_2034_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__23));
v___x_2035_ = l_Lean_stringToMessageData(v___x_2034_);
return v___x_2035_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__26(void){
_start:
{
lean_object* v___x_2037_; lean_object* v___x_2038_; 
v___x_2037_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__25));
v___x_2038_ = l_Lean_stringToMessageData(v___x_2037_);
return v___x_2038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg(lean_object* v_msg_2039_, lean_object* v_declHint_2040_, lean_object* v___y_2041_){
_start:
{
lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v_env_2045_; uint8_t v___x_2046_; 
v___x_2043_ = lean_box(0);
v___x_2044_ = lean_st_ref_get(v___y_2041_);
v_env_2045_ = lean_ctor_get(v___x_2044_, 0);
lean_inc_ref(v_env_2045_);
lean_dec(v___x_2044_);
v___x_2046_ = l_Lean_Name_isAnonymous(v_declHint_2040_);
if (v___x_2046_ == 0)
{
uint8_t v_isExporting_2047_; 
v_isExporting_2047_ = lean_ctor_get_uint8(v_env_2045_, sizeof(void*)*13);
if (v_isExporting_2047_ == 0)
{
uint8_t v_tag_2048_; 
lean_dec_ref(v_env_2045_);
lean_dec(v_declHint_2040_);
v_tag_2048_ = 0;
struct lean_results_1 _res = {v_msg_2039_, v_tag_2048_};
return _res;
}
else
{
lean_object* v___x_2049_; uint8_t v___x_2050_; 
lean_inc_ref(v_env_2045_);
v___x_2049_ = l_Lean_Environment_setExporting(v_env_2045_, v___x_2046_);
v___x_2050_ = l_Lean_Environment_contains(v___x_2049_, v_declHint_2040_, v_isExporting_2047_);
if (v___x_2050_ == 0)
{
uint8_t v_tag_2051_; 
lean_dec_ref(v___x_2049_);
lean_dec_ref(v_env_2045_);
lean_dec(v_declHint_2040_);
v_tag_2051_ = 0;
struct lean_results_1 _res = {v_msg_2039_, v_tag_2051_};
return _res;
}
else
{
lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v_c_2057_; lean_object* v___x_2058_; 
v___x_2052_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__1);
v___x_2053_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__4);
v___x_2054_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2049_);
v___x_2055_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2055_, 0, v___x_2049_);
lean_ctor_set(v___x_2055_, 1, v___x_2052_);
lean_ctor_set(v___x_2055_, 2, v___x_2053_);
lean_ctor_set(v___x_2055_, 3, v___x_2054_);
lean_inc(v_declHint_2040_);
v___x_2056_ = l_Lean_MessageData_ofConstName(v_declHint_2040_, v___x_2046_);
v_c_2057_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_2057_, 0, v___x_2055_);
lean_ctor_set(v_c_2057_, 1, v___x_2056_);
v___x_2058_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2049_, v_declHint_2040_);
lean_dec_ref(v___x_2049_);
if (!lean_is_scalar(v___x_2058_))
{
lean_object* v_val_2066_; lean_object* v___x_2067_; lean_object* v_modules_2068_; lean_object* v_moduleNames_2069_; lean_object* v_mod_2070_; uint8_t v___x_2083_; 
v_val_2066_ = lean_ctor_get(v___x_2058_, 0);
lean_inc(v_val_2066_);
lean_dec_ref_known(v___x_2058_, 1);
v___x_2067_ = l_Lean_Environment_header(v_env_2045_);
lean_dec_ref(v_env_2045_);
v_modules_2068_ = lean_ctor_get(v___x_2067_, 3);
lean_inc_ref(v_modules_2068_);
v_moduleNames_2069_ = lean_ctor_get(v___x_2067_, 4);
lean_inc_ref(v_moduleNames_2069_);
lean_dec_ref(v___x_2067_);
v_mod_2070_ = lean_array_get(v___x_2043_, v_moduleNames_2069_, v_val_2066_);
lean_dec_ref(v_moduleNames_2069_);
v___x_2083_ = l_Lean_isPrivateName(v_declHint_2040_);
lean_dec(v_declHint_2040_);
if (v___x_2083_ == 0)
{
lean_object* v___x_2084_; uint8_t v___x_2085_; 
v___x_2084_ = lean_array_get_size(v_modules_2068_);
v___x_2085_ = lean_nat_dec_lt(v_val_2066_, v___x_2084_);
if (v___x_2085_ == 0)
{
lean_dec_ref(v_modules_2068_);
lean_dec(v_val_2066_);
goto v___jp_2071_;
}
else
{
lean_object* v___x_2086_; lean_object* v_toImport_2087_; uint8_t v_isExported_2088_; 
v___x_2086_ = lean_array_fget(v_modules_2068_, v_val_2066_);
lean_dec(v_val_2066_);
lean_dec_ref(v_modules_2068_);
v_toImport_2087_ = lean_ctor_get(v___x_2086_, 0);
lean_inc_ref(v_toImport_2087_);
lean_dec(v___x_2086_);
v_isExported_2088_ = lean_ctor_get_uint8(v_toImport_2087_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2087_);
if (v_isExported_2088_ == 0)
{
goto v___jp_2071_;
}
else
{
lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; uint8_t v_tag_2102_; 
v___x_2089_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__16);
v___x_2090_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2089_);
lean_ctor_set(v___x_2090_, 1, v_c_2057_);
v___x_2091_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__18);
v___x_2092_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2090_);
lean_ctor_set(v___x_2092_, 1, v___x_2091_);
v___x_2093_ = l_Lean_MessageData_ofName(v_mod_2070_);
lean_inc_ref(v___x_2093_);
v___x_2094_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2094_, 0, v___x_2092_);
lean_ctor_set(v___x_2094_, 1, v___x_2093_);
v___x_2095_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__20);
v___x_2096_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2096_, 0, v___x_2094_);
lean_ctor_set(v___x_2096_, 1, v___x_2095_);
v___x_2097_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2097_, 0, v___x_2096_);
lean_ctor_set(v___x_2097_, 1, v___x_2093_);
v___x_2098_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__22);
v___x_2099_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2099_, 0, v___x_2097_);
lean_ctor_set(v___x_2099_, 1, v___x_2098_);
v___x_2100_ = l_Lean_MessageData_note(v___x_2099_);
v___x_2101_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2101_, 0, v_msg_2039_);
lean_ctor_set(v___x_2101_, 1, v___x_2100_);
v_tag_2102_ = 0;
struct lean_results_1 _res = {v___x_2101_, v_tag_2102_};
return _res;
}
}
}
else
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; uint8_t v_tag_2113_; 
lean_dec_ref(v_modules_2068_);
lean_dec(v_val_2066_);
v___x_2103_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__6);
v___x_2104_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2104_, 0, v___x_2103_);
lean_ctor_set(v___x_2104_, 1, v_c_2057_);
v___x_2105_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__24);
v___x_2106_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2104_);
lean_ctor_set(v___x_2106_, 1, v___x_2105_);
v___x_2107_ = l_Lean_MessageData_ofName(v_mod_2070_);
v___x_2108_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2106_);
lean_ctor_set(v___x_2108_, 1, v___x_2107_);
v___x_2109_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__26);
v___x_2110_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2110_, 0, v___x_2108_);
lean_ctor_set(v___x_2110_, 1, v___x_2109_);
v___x_2111_ = l_Lean_MessageData_note(v___x_2110_);
v___x_2112_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2112_, 0, v_msg_2039_);
lean_ctor_set(v___x_2112_, 1, v___x_2111_);
v_tag_2113_ = 0;
struct lean_results_1 _res = {v___x_2112_, v_tag_2113_};
return _res;
}
v___jp_2071_:
{
lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; uint8_t v_tag_2082_; 
v___x_2072_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__10);
v___x_2073_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2073_, 0, v___x_2072_);
lean_ctor_set(v___x_2073_, 1, v_c_2057_);
v___x_2074_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__12);
v___x_2075_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2073_);
lean_ctor_set(v___x_2075_, 1, v___x_2074_);
v___x_2076_ = l_Lean_MessageData_ofName(v_mod_2070_);
v___x_2077_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2077_, 0, v___x_2075_);
lean_ctor_set(v___x_2077_, 1, v___x_2076_);
v___x_2078_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__14);
v___x_2079_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2079_, 0, v___x_2077_);
lean_ctor_set(v___x_2079_, 1, v___x_2078_);
v___x_2080_ = l_Lean_MessageData_note(v___x_2079_);
v___x_2081_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2081_, 0, v_msg_2039_);
lean_ctor_set(v___x_2081_, 1, v___x_2080_);
v_tag_2082_ = 0;
struct lean_results_1 _res = {v___x_2081_, v_tag_2082_};
return _res;
}
}
else
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; uint8_t v_tag_2065_; 
lean_dec_ref(v_env_2045_);
lean_dec(v_declHint_2040_);
v___x_2059_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__6);
v___x_2060_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2059_);
lean_ctor_set(v___x_2060_, 1, v_c_2057_);
v___x_2061_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___closed__8);
v___x_2062_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2062_, 0, v___x_2060_);
lean_ctor_set(v___x_2062_, 1, v___x_2061_);
v___x_2063_ = l_Lean_MessageData_note(v___x_2062_);
v___x_2064_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2064_, 0, v_msg_2039_);
lean_ctor_set(v___x_2064_, 1, v___x_2063_);
v_tag_2065_ = 0;
struct lean_results_1 _res = {v___x_2064_, v_tag_2065_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2114_; 
lean_dec_ref(v_env_2045_);
lean_dec(v_declHint_2040_);
v_tag_2114_ = 0;
struct lean_results_1 _res = {v_msg_2039_, v_tag_2114_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg___boxed(lean_object* v_msg_2115_, lean_object* v_declHint_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_){
_start:
{
lean_object* v_res_2119_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg(v_msg_2115_, v_declHint_2116_, v___y_2117_);
v_res_2119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2119_, 0, _res.v0);
}
lean_dec(v___y_2117_);
return v_res_2119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14(lean_object* v_msg_2120_, lean_object* v_declHint_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_){
_start:
{
lean_object* v___y_2127_; uint8_t v___y_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; uint8_t v_tag_2131_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg(v_msg_2120_, v_declHint_2121_, v___y_2125_);
v___y_2127_ = _res.v0;
v___y_2128_ = _res.v1;
}
v___x_2129_ = l_Lean_unknownIdentifierMessageTag;
v___x_2130_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2130_, 0, v___x_2129_);
lean_ctor_set(v___x_2130_, 1, v___y_2127_);
v_tag_2131_ = 0;
struct lean_results_1 _res = {v___x_2130_, v_tag_2131_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14___boxed(lean_object* v_msg_2132_, lean_object* v_declHint_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_){
_start:
{
lean_object* v_res_2139_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14(v_msg_2132_, v_declHint_2133_, v___y_2134_, v___y_2135_, v___y_2136_, v___y_2137_);
v_res_2139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2139_, 0, _res.v0);
}
lean_dec(v___y_2137_);
lean_dec_ref(v___y_2136_);
lean_dec(v___y_2135_);
lean_dec_ref(v___y_2134_);
return v_res_2139_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15___redArg(lean_object* v_ref_2140_, lean_object* v_msg_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_){
_start:
{
lean_object* v_toCold_2147_; lean_object* v_currRecDepth_2148_; lean_object* v_ref_2149_; uint16_t v_optionFlags_2150_; uint8_t v_suppressElabErrors_2151_; uint8_t v_checkDeprecated_2152_; uint8_t v_isRecordingDeps_2153_; lean_object* v_ref_2154_; lean_object* v___x_2155_; lean_object* v___y_2156_; uint8_t v___y_2157_; 
v_toCold_2147_ = lean_ctor_get(v___y_2144_, 0);
v_currRecDepth_2148_ = lean_ctor_get(v___y_2144_, 1);
v_ref_2149_ = lean_ctor_get(v___y_2144_, 2);
v_optionFlags_2150_ = lean_ctor_get_uint16(v___y_2144_, sizeof(void*)*3);
v_suppressElabErrors_2151_ = lean_ctor_get_uint8(v___y_2144_, sizeof(void*)*3 + 2);
v_checkDeprecated_2152_ = lean_ctor_get_uint8(v___y_2144_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2153_ = lean_ctor_get_uint8(v___y_2144_, sizeof(void*)*3 + 4);
v_ref_2154_ = l_Lean_replaceRef(v_ref_2140_, v_ref_2149_);
lean_inc(v_currRecDepth_2148_);
lean_inc_ref(v_toCold_2147_);
v___x_2155_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2155_, 0, v_toCold_2147_);
lean_ctor_set(v___x_2155_, 1, v_currRecDepth_2148_);
lean_ctor_set(v___x_2155_, 2, v_ref_2154_);
lean_ctor_set_uint16(v___x_2155_, sizeof(void*)*3, v_optionFlags_2150_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*3 + 2, v_suppressElabErrors_2151_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*3 + 3, v_checkDeprecated_2152_);
lean_ctor_set_uint8(v___x_2155_, sizeof(void*)*3 + 4, v_isRecordingDeps_2153_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg(v_msg_2141_, v___y_2142_, v___y_2143_, v___x_2155_, v___y_2145_);
v___y_2156_ = _res.v0;
v___y_2157_ = _res.v1;
}
lean_dec_ref_known(v___x_2155_, 3);
struct lean_results_1 _res = {v___y_2156_, v___y_2157_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15___redArg___boxed(lean_object* v_ref_2158_, lean_object* v_msg_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_){
_start:
{
lean_object* v_res_2165_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15___redArg(v_ref_2158_, v_msg_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_);
v_res_2165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2165_, 0, _res.v0);
}
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
lean_dec(v___y_2161_);
lean_dec_ref(v___y_2160_);
lean_dec(v_ref_2158_);
return v_res_2165_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12___redArg(lean_object* v_ref_2166_, lean_object* v_msg_2167_, lean_object* v_declHint_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_){
_start:
{
lean_object* v___y_2174_; uint8_t v___y_2175_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14(v_msg_2167_, v_declHint_2168_, v___y_2169_, v___y_2170_, v___y_2171_, v___y_2172_);
v___y_2174_ = _res.v0;
v___y_2175_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15___redArg(v_ref_2166_, v___y_2174_, v___y_2169_, v___y_2170_, v___y_2171_, v___y_2172_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12___redArg___boxed(lean_object* v_ref_2178_, lean_object* v_msg_2179_, lean_object* v_declHint_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_){
_start:
{
lean_object* v_res_2186_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12___redArg(v_ref_2178_, v_msg_2179_, v_declHint_2180_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_);
v_res_2186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2186_, 0, _res.v0);
}
lean_dec(v___y_2184_);
lean_dec_ref(v___y_2183_);
lean_dec(v___y_2182_);
lean_dec_ref(v___y_2181_);
lean_dec(v_ref_2178_);
return v_res_2186_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_2188_; lean_object* v___x_2189_; 
v___x_2188_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___closed__0));
v___x_2189_ = l_Lean_stringToMessageData(v___x_2188_);
return v___x_2189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg(lean_object* v_ref_2190_, lean_object* v_constName_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_){
_start:
{
lean_object* v___x_2197_; uint8_t v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; 
v___x_2197_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___closed__1);
v___x_2198_ = 0;
lean_inc(v_constName_2191_);
v___x_2199_ = l_Lean_MessageData_ofConstName(v_constName_2191_, v___x_2198_);
v___x_2200_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2200_, 0, v___x_2197_);
lean_ctor_set(v___x_2200_, 1, v___x_2199_);
v___x_2201_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__1);
v___x_2202_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2202_, 0, v___x_2200_);
lean_ctor_set(v___x_2202_, 1, v___x_2201_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12___redArg(v_ref_2190_, v___x_2202_, v_constName_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg___boxed(lean_object* v_ref_2205_, lean_object* v_constName_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_){
_start:
{
lean_object* v_res_2212_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg(v_ref_2205_, v_constName_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_);
v_res_2212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2212_, 0, _res.v0);
}
lean_dec(v___y_2210_);
lean_dec_ref(v___y_2209_);
lean_dec(v___y_2208_);
lean_dec_ref(v___y_2207_);
lean_dec(v_ref_2205_);
return v_res_2212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0___redArg(lean_object* v_constName_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_){
_start:
{
lean_object* v_ref_2219_; 
v_ref_2219_ = lean_ctor_get(v___y_2216_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg(v_ref_2219_, v_constName_2213_, v___y_2214_, v___y_2215_, v___y_2216_, v___y_2217_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0___redArg___boxed(lean_object* v_constName_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_){
_start:
{
lean_object* v_res_2228_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0___redArg(v_constName_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_);
v_res_2228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2228_, 0, _res.v0);
}
lean_dec(v___y_2226_);
lean_dec_ref(v___y_2225_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
return v_res_2228_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0(lean_object* v_constName_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_){
_start:
{
lean_object* v___x_2235_; lean_object* v_env_2236_; uint8_t v___x_2237_; lean_object* v___x_2238_; 
v___x_2235_ = lean_st_ref_get(v___y_2233_);
v_env_2236_ = lean_ctor_get(v___x_2235_, 0);
lean_inc_ref(v_env_2236_);
lean_dec(v___x_2235_);
v___x_2237_ = 0;
v___x_2238_ = l_Lean_Environment_findConstVal_x3f(v_env_2236_, v_constName_2229_, v___x_2237_);
lean_dec_ref(v_env_2236_);
if (!lean_is_scalar(v___x_2238_))
{
lean_object* v_val_2241_; uint8_t v_tag_2242_; 
lean_dec(v_constName_2229_);
v_val_2241_ = lean_ctor_get(v___x_2238_, 0);
lean_inc(v_val_2241_);
lean_dec_ref_known(v___x_2238_, 1);
v_tag_2242_ = 0;
struct lean_results_1 _res = {v_val_2241_, v_tag_2242_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0___redArg(v_constName_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0___boxed(lean_object* v_constName_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_){
_start:
{
lean_object* v_res_2249_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0(v_constName_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_);
v_res_2249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2249_, 0, _res.v0);
}
lean_dec(v___y_2247_);
lean_dec_ref(v___y_2246_);
lean_dec(v___y_2245_);
lean_dec_ref(v___y_2244_);
return v_res_2249_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_2250_; lean_object* v___x_2251_; 
v___x_2250_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___redArg___closed__0);
v___x_2251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2251_, 0, v___x_2250_);
return v___x_2251_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1(void){
_start:
{
lean_object* v___x_2252_; lean_object* v___x_2253_; 
v___x_2252_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0);
v___x_2253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2253_, 0, v___x_2252_);
lean_ctor_set(v___x_2253_, 1, v___x_2252_);
return v___x_2253_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2(void){
_start:
{
lean_object* v___x_2254_; 
v___x_2254_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7___redArg();
return v___x_2254_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__3(void){
_start:
{
lean_object* v___x_2255_; lean_object* v___x_2256_; 
v___x_2255_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0);
v___x_2256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2256_, 0, v___x_2255_);
lean_ctor_set(v___x_2256_, 1, v___x_2255_);
return v___x_2256_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__4(void){
_start:
{
lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
v___x_2257_ = lean_unsigned_to_nat(0u);
v___x_2258_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0);
v___x_2259_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2258_);
lean_ctor_set(v___x_2259_, 1, v___x_2258_);
lean_ctor_set(v___x_2259_, 2, v___x_2257_);
return v___x_2259_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__5(void){
_start:
{
lean_object* v___x_2260_; lean_object* v___x_2261_; 
v___x_2260_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0);
v___x_2261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2261_, 0, v___x_2260_);
lean_ctor_set(v___x_2261_, 1, v___x_2260_);
return v___x_2261_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6(void){
_start:
{
lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___x_2262_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0);
v___x_2263_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__5);
v___x_2264_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__4, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__4_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__4);
v___x_2265_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__3);
v___x_2266_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0);
v___x_2267_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2);
v___x_2268_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2268_, 0, v___x_2267_);
lean_ctor_set(v___x_2268_, 1, v___x_2266_);
lean_ctor_set(v___x_2268_, 2, v___x_2265_);
lean_ctor_set(v___x_2268_, 3, v___x_2266_);
lean_ctor_set(v___x_2268_, 4, v___x_2266_);
lean_ctor_set(v___x_2268_, 5, v___x_2266_);
lean_ctor_set(v___x_2268_, 6, v___x_2264_);
lean_ctor_set(v___x_2268_, 7, v___x_2263_);
lean_ctor_set(v___x_2268_, 8, v___x_2262_);
return v___x_2268_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg(lean_object* v_declName_2269_, uint8_t v_s_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_){
_start:
{
lean_object* v___x_2274_; lean_object* v_env_2275_; lean_object* v_nextMacroScope_2276_; lean_object* v_ngen_2277_; lean_object* v_auxDeclNGen_2278_; lean_object* v_traceState_2279_; lean_object* v_recordedDeps_2280_; lean_object* v_messages_2281_; lean_object* v_infoState_2282_; lean_object* v_snapshotTasks_2283_; lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2312_; 
v___x_2274_ = lean_st_ref_take(v___y_2272_);
v_env_2275_ = lean_ctor_get(v___x_2274_, 0);
v_nextMacroScope_2276_ = lean_ctor_get(v___x_2274_, 1);
v_ngen_2277_ = lean_ctor_get(v___x_2274_, 2);
v_auxDeclNGen_2278_ = lean_ctor_get(v___x_2274_, 3);
v_traceState_2279_ = lean_ctor_get(v___x_2274_, 4);
v_recordedDeps_2280_ = lean_ctor_get(v___x_2274_, 6);
v_messages_2281_ = lean_ctor_get(v___x_2274_, 7);
v_infoState_2282_ = lean_ctor_get(v___x_2274_, 8);
v_snapshotTasks_2283_ = lean_ctor_get(v___x_2274_, 9);
v_isSharedCheck_2312_ = !lean_is_exclusive(v___x_2274_);
if (v_isSharedCheck_2312_ == 0)
{
lean_object* v_unused_2313_; 
v_unused_2313_ = lean_ctor_get(v___x_2274_, 5);
lean_dec(v_unused_2313_);
v___x_2285_ = v___x_2274_;
v_isShared_2286_ = v_isSharedCheck_2312_;
goto v_resetjp_2284_;
}
else
{
lean_inc(v_snapshotTasks_2283_);
lean_inc(v_infoState_2282_);
lean_inc(v_messages_2281_);
lean_inc(v_recordedDeps_2280_);
lean_inc(v_traceState_2279_);
lean_inc(v_auxDeclNGen_2278_);
lean_inc(v_ngen_2277_);
lean_inc(v_nextMacroScope_2276_);
lean_inc(v_env_2275_);
lean_dec(v___x_2274_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2312_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
uint8_t v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2292_; 
v___x_2287_ = 0;
v___x_2288_ = lean_box(0);
v___x_2289_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_2275_, v_declName_2269_, v_s_2270_, v___x_2287_, v___x_2288_);
v___x_2290_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1);
if (v_isShared_2286_ == 0)
{
lean_ctor_set(v___x_2285_, 5, v___x_2290_);
lean_ctor_set(v___x_2285_, 0, v___x_2289_);
v___x_2292_ = v___x_2285_;
goto v_reusejp_2291_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v___x_2289_);
lean_ctor_set(v_reuseFailAlloc_2311_, 1, v_nextMacroScope_2276_);
lean_ctor_set(v_reuseFailAlloc_2311_, 2, v_ngen_2277_);
lean_ctor_set(v_reuseFailAlloc_2311_, 3, v_auxDeclNGen_2278_);
lean_ctor_set(v_reuseFailAlloc_2311_, 4, v_traceState_2279_);
lean_ctor_set(v_reuseFailAlloc_2311_, 5, v___x_2290_);
lean_ctor_set(v_reuseFailAlloc_2311_, 6, v_recordedDeps_2280_);
lean_ctor_set(v_reuseFailAlloc_2311_, 7, v_messages_2281_);
lean_ctor_set(v_reuseFailAlloc_2311_, 8, v_infoState_2282_);
lean_ctor_set(v_reuseFailAlloc_2311_, 9, v_snapshotTasks_2283_);
v___x_2292_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2291_;
}
v_reusejp_2291_:
{
lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v_mctx_2295_; lean_object* v_zetaDeltaFVarIds_2296_; lean_object* v_postponed_2297_; lean_object* v_diag_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2309_; 
v___x_2293_ = lean_st_ref_put(v___y_2272_, v___x_2292_);
v___x_2294_ = lean_st_ref_take(v___y_2271_);
v_mctx_2295_ = lean_ctor_get(v___x_2294_, 0);
v_zetaDeltaFVarIds_2296_ = lean_ctor_get(v___x_2294_, 2);
v_postponed_2297_ = lean_ctor_get(v___x_2294_, 3);
v_diag_2298_ = lean_ctor_get(v___x_2294_, 4);
v_isSharedCheck_2309_ = !lean_is_exclusive(v___x_2294_);
if (v_isSharedCheck_2309_ == 0)
{
lean_object* v_unused_2310_; 
v_unused_2310_ = lean_ctor_get(v___x_2294_, 1);
lean_dec(v_unused_2310_);
v___x_2300_ = v___x_2294_;
v_isShared_2301_ = v_isSharedCheck_2309_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_diag_2298_);
lean_inc(v_postponed_2297_);
lean_inc(v_zetaDeltaFVarIds_2296_);
lean_inc(v_mctx_2295_);
lean_dec(v___x_2294_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2309_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2305_; 
v___x_2302_ = lean_box(0);
v___x_2303_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6);
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 1, v___x_2303_);
v___x_2305_ = v___x_2300_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2308_; 
v_reuseFailAlloc_2308_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2308_, 0, v_mctx_2295_);
lean_ctor_set(v_reuseFailAlloc_2308_, 1, v___x_2303_);
lean_ctor_set(v_reuseFailAlloc_2308_, 2, v_zetaDeltaFVarIds_2296_);
lean_ctor_set(v_reuseFailAlloc_2308_, 3, v_postponed_2297_);
lean_ctor_set(v_reuseFailAlloc_2308_, 4, v_diag_2298_);
v___x_2305_ = v_reuseFailAlloc_2308_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
lean_object* v___x_2306_; uint8_t v_tag_2307_; 
v___x_2306_ = lean_st_ref_put(v___y_2271_, v___x_2305_);
v_tag_2307_ = 0;
struct lean_results_1 _res = {v___x_2302_, v_tag_2307_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___boxed(lean_object* v_declName_2314_, lean_object* v_s_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_){
_start:
{
uint8_t v_s_boxed_2319_; lean_object* v_res_2320_; 
v_s_boxed_2319_ = lean_unbox(v_s_2315_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg(v_declName_2314_, v_s_boxed_2319_, v___y_2316_, v___y_2317_);
v_res_2320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2320_, 0, _res.v0);
}
lean_dec(v___y_2317_);
lean_dec(v___y_2316_);
return v_res_2320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8(lean_object* v_declName_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_){
_start:
{
uint8_t v___x_2327_; 
v___x_2327_ = 0;
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg(v_declName_2321_, v___x_2327_, v___y_2323_, v___y_2325_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8___boxed(lean_object* v_declName_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_){
_start:
{
lean_object* v_res_2336_; 
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8(v_declName_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_);
v_res_2336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2336_, 0, _res.v0);
}
lean_dec(v___y_2334_);
lean_dec_ref(v___y_2333_);
lean_dec(v___y_2332_);
lean_dec_ref(v___y_2331_);
return v_res_2336_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__1(lean_object* v_a_2337_, lean_object* v_a_2338_){
_start:
{
if (!lean_is_scalar(v_a_2337_))
{
lean_object* v_head_2340_; lean_object* v_tail_2341_; lean_object* v___x_2343_; uint8_t v_isShared_2344_; uint8_t v_isSharedCheck_2350_; 
v_head_2340_ = lean_ctor_get(v_a_2337_, 0);
v_tail_2341_ = lean_ctor_get(v_a_2337_, 1);
v_isSharedCheck_2350_ = !lean_is_exclusive(v_a_2337_);
if (v_isSharedCheck_2350_ == 0)
{
v___x_2343_ = v_a_2337_;
v_isShared_2344_ = v_isSharedCheck_2350_;
goto v_resetjp_2342_;
}
else
{
lean_inc(v_tail_2341_);
lean_inc(v_head_2340_);
lean_dec(v_a_2337_);
v___x_2343_ = lean_box(0);
v_isShared_2344_ = v_isSharedCheck_2350_;
goto v_resetjp_2342_;
}
v_resetjp_2342_:
{
lean_object* v___x_2345_; lean_object* v___x_2347_; 
v___x_2345_ = l_Lean_mkLevelParam(v_head_2340_);
if (v_isShared_2344_ == 0)
{
lean_ctor_set(v___x_2343_, 1, v_a_2338_);
lean_ctor_set(v___x_2343_, 0, v___x_2345_);
v___x_2347_ = v___x_2343_;
goto v_reusejp_2346_;
}
else
{
lean_object* v_reuseFailAlloc_2349_; 
v_reuseFailAlloc_2349_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2349_, 0, v___x_2345_);
lean_ctor_set(v_reuseFailAlloc_2349_, 1, v_a_2338_);
v___x_2347_ = v_reuseFailAlloc_2349_;
goto v_reusejp_2346_;
}
v_reusejp_2346_:
{
v_a_2337_ = v_tail_2341_;
v_a_2338_ = v___x_2347_;
goto _start;
}
}
}
else
{
lean_object* v___x_2339_; 
v___x_2339_ = l_List_reverse___redArg(v_a_2338_);
return v___x_2339_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__5(void){
_start:
{
lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; 
v___x_2357_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__4));
v___x_2358_ = lean_unsigned_to_nat(58u);
v___x_2359_ = lean_unsigned_to_nat(81u);
v___x_2360_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__3));
v___x_2361_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__2));
v___x_2362_ = l_mkPanicMessageWithDecl(v___x_2361_, v___x_2360_, v___x_2359_, v___x_2358_, v___x_2357_);
return v___x_2362_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType(lean_object* v_info_2363_, lean_object* v_ctorArgs_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_){
_start:
{
lean_object* v_toConstantVal_2370_; lean_object* v_numParams_2371_; lean_object* v_numIndices_2372_; lean_object* v_name_2373_; lean_object* v_declName_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; uint8_t v___x_2377_; lean_object* v___y_2378_; uint8_t v___y_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; uint8_t v___y_2383_; uint8_t v___x_2508_; 
v_toConstantVal_2370_ = lean_ctor_get(v_info_2363_, 0);
v_numParams_2371_ = lean_ctor_get(v_info_2363_, 1);
lean_inc(v_numParams_2371_);
v_numIndices_2372_ = lean_ctor_get(v_info_2363_, 2);
lean_inc(v_numIndices_2372_);
v_name_2373_ = lean_ctor_get(v_toConstantVal_2370_, 0);
lean_inc_n(v_name_2373_, 3);
v_declName_2374_ = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionTypeName(v_name_2373_);
v___x_2375_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2367_);
v___x_2376_ = l_Lean_mkCtorElimName(v_name_2373_);
v___x_2377_ = 1;
{
struct lean_results_1 _res = l_Lean_hasConst___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__1___redArg(v___x_2376_, v___x_2377_, v_a_2368_);
v___y_2378_ = _res.v0;
v___y_2379_ = _res.v1;
}
lean_dec(v___x_2376_);
v___x_2380_ = lean_unsigned_to_nat(2u);
v___x_2381_ = l_Lean_InductiveVal_numCtors(v_info_2363_);
v___x_2508_ = lean_nat_dec_lt(v___x_2380_, v___x_2381_);
if (v___x_2508_ == 0)
{
lean_dec(v___y_2378_);
lean_dec_ref(v___x_2375_);
v___y_2383_ = v___x_2508_;
goto v___jp_2382_;
}
else
{
lean_object* v___x_2509_; uint8_t v___x_2510_; 
v___x_2509_ = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_backward_linearNoConfusionType;
v___x_2510_ = l_Lean_Option_get___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__0(v___x_2375_, v___x_2509_);
lean_dec_ref(v___x_2375_);
if (v___x_2510_ == 0)
{
lean_dec(v___y_2378_);
v___y_2383_ = v___x_2510_;
goto v___jp_2382_;
}
else
{
uint8_t v___x_2511_; 
v___x_2511_ = lean_unbox(v___y_2378_);
lean_dec(v___y_2378_);
v___y_2383_ = v___x_2511_;
goto v___jp_2382_;
}
}
v___jp_2382_:
{
lean_object* v___x_2384_; lean_object* v___y_2385_; uint8_t v___y_2386_; 
lean_inc(v_name_2373_);
v___x_2384_ = l_Lean_mkCasesOnName(v_name_2373_);
lean_inc(v___x_2384_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0(v___x_2384_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_);
v___y_2385_ = _res.v0;
v___y_2386_ = _res.v1;
}
if (v___y_2386_ == 0)
{
lean_object* v_levelParams_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; 
v_levelParams_2387_ = lean_ctor_get(v___y_2385_, 1);
lean_inc_n(v_levelParams_2387_, 2);
lean_dec(v___y_2385_);
v___x_2388_ = lean_box(0);
v___x_2389_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__1(v_levelParams_2387_, v___x_2388_);
if (lean_obj_tag(v___x_2389_) == 1)
{
lean_object* v_head_2390_; lean_object* v_tail_2391_; lean_object* v___x_2393_; uint8_t v_isShared_2394_; uint8_t v_isSharedCheck_2503_; 
v_head_2390_ = lean_ctor_get(v___x_2389_, 0);
v_tail_2391_ = lean_ctor_get(v___x_2389_, 1);
v_isSharedCheck_2503_ = !lean_is_exclusive(v___x_2389_);
if (v_isSharedCheck_2503_ == 0)
{
v___x_2393_ = v___x_2389_;
v_isShared_2394_ = v_isSharedCheck_2503_;
goto v_resetjp_2392_;
}
else
{
lean_inc(v_tail_2391_);
lean_inc(v_head_2390_);
lean_dec(v___x_2389_);
v___x_2393_ = lean_box(0);
v_isShared_2394_ = v_isSharedCheck_2503_;
goto v_resetjp_2392_;
}
v_resetjp_2392_:
{
lean_object* v___x_2395_; lean_object* v___x_2397_; 
lean_inc(v_head_2390_);
v___x_2395_ = l_Lean_Level_succ___override(v_head_2390_);
lean_inc(v_tail_2391_);
if (v_isShared_2394_ == 0)
{
lean_ctor_set(v___x_2393_, 0, v___x_2395_);
v___x_2397_ = v___x_2393_;
goto v_reusejp_2396_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v___x_2395_);
lean_ctor_set(v_reuseFailAlloc_2502_, 1, v_tail_2391_);
v___x_2397_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2396_;
}
v_reusejp_2396_:
{
lean_object* v___x_2398_; lean_object* v___x_2399_; 
lean_inc_ref(v___x_2397_);
v___x_2398_ = l_Lean_mkConst(v___x_2384_, v___x_2397_);
lean_inc_ref(v___x_2398_);
v___x_2399_ = lean_infer_type(v___x_2398_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_);
if (lean_ptr_tag(v___x_2399_) == 0)
{
lean_object* v_a_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___f_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___f_2406_; lean_object* v___x_2407_; lean_object* v___y_2408_; uint8_t v___y_2409_; 
v_a_2400_ = lean_ctor_get(v___x_2399_, 0);
lean_inc(v_a_2400_);
lean_dec_ref_known(v___x_2399_, 1);
v___x_2401_ = l_Lean_mkSort(v_head_2390_);
v___x_2402_ = lean_box(v___x_2377_);
lean_inc_ref_n(v___x_2401_, 2);
v___f_2403_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__0___boxed), 9, 2);
lean_closure_set(v___f_2403_, 0, v___x_2401_);
lean_closure_set(v___f_2403_, 1, v___x_2402_);
v___x_2404_ = lean_box(v___y_2383_);
v___x_2405_ = lean_box(v___x_2377_);
v___f_2406_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___lam__7___boxed), 20, 14);
lean_closure_set(v___f_2406_, 0, v_numParams_2371_);
lean_closure_set(v___f_2406_, 1, v___x_2398_);
lean_closure_set(v___f_2406_, 2, v___f_2403_);
lean_closure_set(v___f_2406_, 3, v_numIndices_2372_);
lean_closure_set(v___f_2406_, 4, v___x_2381_);
lean_closure_set(v___f_2406_, 5, v_ctorArgs_2364_);
lean_closure_set(v___f_2406_, 6, v_info_2363_);
lean_closure_set(v___f_2406_, 7, v_name_2373_);
lean_closure_set(v___f_2406_, 8, v___x_2397_);
lean_closure_set(v___f_2406_, 9, v___x_2404_);
lean_closure_set(v___f_2406_, 10, v_tail_2391_);
lean_closure_set(v___f_2406_, 11, v___x_2401_);
lean_closure_set(v___f_2406_, 12, v___x_2405_);
lean_closure_set(v___f_2406_, 13, v_a_2400_);
v___x_2407_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_2407_, v___x_2401_, v___f_2406_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_);
v___y_2408_ = _res.v0;
v___y_2409_ = _res.v1;
}
if (v___y_2409_ == 0)
{
lean_object* v___x_2410_; 
lean_inc(v___y_2408_);
v___x_2410_ = lean_infer_type(v___y_2408_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_);
if (lean_ptr_tag(v___x_2410_) == 0)
{
lean_object* v_a_2411_; lean_object* v___x_2413_; uint8_t v_isShared_2414_; uint8_t v_isSharedCheck_2496_; 
v_a_2411_ = lean_ctor_get(v___x_2410_, 0);
v_isSharedCheck_2496_ = !lean_is_exclusive(v___x_2410_);
if (v_isSharedCheck_2496_ == 0)
{
v___x_2413_ = v___x_2410_;
v_isShared_2414_ = v_isSharedCheck_2496_;
goto v_resetjp_2412_;
}
else
{
lean_inc(v_a_2411_);
lean_dec(v___x_2410_);
v___x_2413_ = lean_box(0);
v_isShared_2414_ = v_isSharedCheck_2496_;
goto v_resetjp_2412_;
}
v_resetjp_2412_:
{
lean_object* v___x_2415_; lean_object* v___y_2416_; uint8_t v___y_2417_; lean_object* v___x_2419_; 
v___x_2415_ = lean_box(1);
lean_inc(v_declName_2374_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5___redArg(v_declName_2374_, v_levelParams_2387_, v_a_2411_, v___y_2408_, v___x_2415_, v_a_2368_);
v___y_2416_ = _res.v0;
v___y_2417_ = _res.v1;
}
if (v_isShared_2414_ == 0)
{
lean_ctor_set_tag(v___x_2413_, 1);
lean_ctor_set(v___x_2413_, 0, v___y_2416_);
v___x_2419_ = v___x_2413_;
goto v_reusejp_2418_;
}
else
{
lean_object* v_reuseFailAlloc_2495_; 
v_reuseFailAlloc_2495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2495_, 0, v___y_2416_);
v___x_2419_ = v_reuseFailAlloc_2495_;
goto v_reusejp_2418_;
}
v_reusejp_2418_:
{
uint8_t v___x_2420_; lean_object* v___y_2421_; uint8_t v___y_2422_; 
v___x_2420_ = 0;
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2419_, v___x_2420_, v_a_2367_, v_a_2368_);
v___y_2421_ = _res.v0;
v___y_2422_ = _res.v1;
}
if (v___y_2422_ == 0)
{
lean_object* v___x_2423_; lean_object* v_env_2424_; lean_object* v_nextMacroScope_2425_; lean_object* v_ngen_2426_; lean_object* v_auxDeclNGen_2427_; lean_object* v_traceState_2428_; lean_object* v_recordedDeps_2429_; lean_object* v_messages_2430_; lean_object* v_infoState_2431_; lean_object* v_snapshotTasks_2432_; lean_object* v___x_2434_; uint8_t v_isShared_2435_; uint8_t v_isSharedCheck_2493_; 
lean_dec(v___y_2421_);
v___x_2423_ = lean_st_ref_take(v_a_2368_);
v_env_2424_ = lean_ctor_get(v___x_2423_, 0);
v_nextMacroScope_2425_ = lean_ctor_get(v___x_2423_, 1);
v_ngen_2426_ = lean_ctor_get(v___x_2423_, 2);
v_auxDeclNGen_2427_ = lean_ctor_get(v___x_2423_, 3);
v_traceState_2428_ = lean_ctor_get(v___x_2423_, 4);
v_recordedDeps_2429_ = lean_ctor_get(v___x_2423_, 6);
v_messages_2430_ = lean_ctor_get(v___x_2423_, 7);
v_infoState_2431_ = lean_ctor_get(v___x_2423_, 8);
v_snapshotTasks_2432_ = lean_ctor_get(v___x_2423_, 9);
v_isSharedCheck_2493_ = !lean_is_exclusive(v___x_2423_);
if (v_isSharedCheck_2493_ == 0)
{
lean_object* v_unused_2494_; 
v_unused_2494_ = lean_ctor_get(v___x_2423_, 5);
lean_dec(v_unused_2494_);
v___x_2434_ = v___x_2423_;
v_isShared_2435_ = v_isSharedCheck_2493_;
goto v_resetjp_2433_;
}
else
{
lean_inc(v_snapshotTasks_2432_);
lean_inc(v_infoState_2431_);
lean_inc(v_messages_2430_);
lean_inc(v_recordedDeps_2429_);
lean_inc(v_traceState_2428_);
lean_inc(v_auxDeclNGen_2427_);
lean_inc(v_ngen_2426_);
lean_inc(v_nextMacroScope_2425_);
lean_inc(v_env_2424_);
lean_dec(v___x_2423_);
v___x_2434_ = lean_box(0);
v_isShared_2435_ = v_isSharedCheck_2493_;
goto v_resetjp_2433_;
}
v_resetjp_2433_:
{
lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2439_; 
lean_inc(v_declName_2374_);
v___x_2436_ = l_Lean_Meta_addToCompletionBlackList(v_env_2424_, v_declName_2374_);
v___x_2437_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1);
if (v_isShared_2435_ == 0)
{
lean_ctor_set(v___x_2434_, 5, v___x_2437_);
lean_ctor_set(v___x_2434_, 0, v___x_2436_);
v___x_2439_ = v___x_2434_;
goto v_reusejp_2438_;
}
else
{
lean_object* v_reuseFailAlloc_2492_; 
v_reuseFailAlloc_2492_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2492_, 0, v___x_2436_);
lean_ctor_set(v_reuseFailAlloc_2492_, 1, v_nextMacroScope_2425_);
lean_ctor_set(v_reuseFailAlloc_2492_, 2, v_ngen_2426_);
lean_ctor_set(v_reuseFailAlloc_2492_, 3, v_auxDeclNGen_2427_);
lean_ctor_set(v_reuseFailAlloc_2492_, 4, v_traceState_2428_);
lean_ctor_set(v_reuseFailAlloc_2492_, 5, v___x_2437_);
lean_ctor_set(v_reuseFailAlloc_2492_, 6, v_recordedDeps_2429_);
lean_ctor_set(v_reuseFailAlloc_2492_, 7, v_messages_2430_);
lean_ctor_set(v_reuseFailAlloc_2492_, 8, v_infoState_2431_);
lean_ctor_set(v_reuseFailAlloc_2492_, 9, v_snapshotTasks_2432_);
v___x_2439_ = v_reuseFailAlloc_2492_;
goto v_reusejp_2438_;
}
v_reusejp_2438_:
{
lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v_mctx_2442_; lean_object* v_zetaDeltaFVarIds_2443_; lean_object* v_postponed_2444_; lean_object* v_diag_2445_; lean_object* v___x_2447_; uint8_t v_isShared_2448_; uint8_t v_isSharedCheck_2490_; 
v___x_2440_ = lean_st_ref_put(v_a_2368_, v___x_2439_);
v___x_2441_ = lean_st_ref_take(v_a_2366_);
v_mctx_2442_ = lean_ctor_get(v___x_2441_, 0);
v_zetaDeltaFVarIds_2443_ = lean_ctor_get(v___x_2441_, 2);
v_postponed_2444_ = lean_ctor_get(v___x_2441_, 3);
v_diag_2445_ = lean_ctor_get(v___x_2441_, 4);
v_isSharedCheck_2490_ = !lean_is_exclusive(v___x_2441_);
if (v_isSharedCheck_2490_ == 0)
{
lean_object* v_unused_2491_; 
v_unused_2491_ = lean_ctor_get(v___x_2441_, 1);
lean_dec(v_unused_2491_);
v___x_2447_ = v___x_2441_;
v_isShared_2448_ = v_isSharedCheck_2490_;
goto v_resetjp_2446_;
}
else
{
lean_inc(v_diag_2445_);
lean_inc(v_postponed_2444_);
lean_inc(v_zetaDeltaFVarIds_2443_);
lean_inc(v_mctx_2442_);
lean_dec(v___x_2441_);
v___x_2447_ = lean_box(0);
v_isShared_2448_ = v_isSharedCheck_2490_;
goto v_resetjp_2446_;
}
v_resetjp_2446_:
{
lean_object* v___x_2449_; lean_object* v___x_2451_; 
v___x_2449_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6);
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 1, v___x_2449_);
v___x_2451_ = v___x_2447_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2489_; 
v_reuseFailAlloc_2489_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2489_, 0, v_mctx_2442_);
lean_ctor_set(v_reuseFailAlloc_2489_, 1, v___x_2449_);
lean_ctor_set(v_reuseFailAlloc_2489_, 2, v_zetaDeltaFVarIds_2443_);
lean_ctor_set(v_reuseFailAlloc_2489_, 3, v_postponed_2444_);
lean_ctor_set(v_reuseFailAlloc_2489_, 4, v_diag_2445_);
v___x_2451_ = v_reuseFailAlloc_2489_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v_env_2454_; lean_object* v_nextMacroScope_2455_; lean_object* v_ngen_2456_; lean_object* v_auxDeclNGen_2457_; lean_object* v_traceState_2458_; lean_object* v_recordedDeps_2459_; lean_object* v_messages_2460_; lean_object* v_infoState_2461_; lean_object* v_snapshotTasks_2462_; lean_object* v___x_2464_; uint8_t v_isShared_2465_; uint8_t v_isSharedCheck_2487_; 
v___x_2452_ = lean_st_ref_put(v_a_2366_, v___x_2451_);
v___x_2453_ = lean_st_ref_take(v_a_2368_);
v_env_2454_ = lean_ctor_get(v___x_2453_, 0);
v_nextMacroScope_2455_ = lean_ctor_get(v___x_2453_, 1);
v_ngen_2456_ = lean_ctor_get(v___x_2453_, 2);
v_auxDeclNGen_2457_ = lean_ctor_get(v___x_2453_, 3);
v_traceState_2458_ = lean_ctor_get(v___x_2453_, 4);
v_recordedDeps_2459_ = lean_ctor_get(v___x_2453_, 6);
v_messages_2460_ = lean_ctor_get(v___x_2453_, 7);
v_infoState_2461_ = lean_ctor_get(v___x_2453_, 8);
v_snapshotTasks_2462_ = lean_ctor_get(v___x_2453_, 9);
v_isSharedCheck_2487_ = !lean_is_exclusive(v___x_2453_);
if (v_isSharedCheck_2487_ == 0)
{
lean_object* v_unused_2488_; 
v_unused_2488_ = lean_ctor_get(v___x_2453_, 5);
lean_dec(v_unused_2488_);
v___x_2464_ = v___x_2453_;
v_isShared_2465_ = v_isSharedCheck_2487_;
goto v_resetjp_2463_;
}
else
{
lean_inc(v_snapshotTasks_2462_);
lean_inc(v_infoState_2461_);
lean_inc(v_messages_2460_);
lean_inc(v_recordedDeps_2459_);
lean_inc(v_traceState_2458_);
lean_inc(v_auxDeclNGen_2457_);
lean_inc(v_ngen_2456_);
lean_inc(v_nextMacroScope_2455_);
lean_inc(v_env_2454_);
lean_dec(v___x_2453_);
v___x_2464_ = lean_box(0);
v_isShared_2465_ = v_isSharedCheck_2487_;
goto v_resetjp_2463_;
}
v_resetjp_2463_:
{
lean_object* v___x_2466_; lean_object* v___x_2468_; 
lean_inc(v_declName_2374_);
v___x_2466_ = l_Lean_addProtected(v_env_2454_, v_declName_2374_);
if (v_isShared_2465_ == 0)
{
lean_ctor_set(v___x_2464_, 5, v___x_2437_);
lean_ctor_set(v___x_2464_, 0, v___x_2466_);
v___x_2468_ = v___x_2464_;
goto v_reusejp_2467_;
}
else
{
lean_object* v_reuseFailAlloc_2486_; 
v_reuseFailAlloc_2486_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2486_, 0, v___x_2466_);
lean_ctor_set(v_reuseFailAlloc_2486_, 1, v_nextMacroScope_2455_);
lean_ctor_set(v_reuseFailAlloc_2486_, 2, v_ngen_2456_);
lean_ctor_set(v_reuseFailAlloc_2486_, 3, v_auxDeclNGen_2457_);
lean_ctor_set(v_reuseFailAlloc_2486_, 4, v_traceState_2458_);
lean_ctor_set(v_reuseFailAlloc_2486_, 5, v___x_2437_);
lean_ctor_set(v_reuseFailAlloc_2486_, 6, v_recordedDeps_2459_);
lean_ctor_set(v_reuseFailAlloc_2486_, 7, v_messages_2460_);
lean_ctor_set(v_reuseFailAlloc_2486_, 8, v_infoState_2461_);
lean_ctor_set(v_reuseFailAlloc_2486_, 9, v_snapshotTasks_2462_);
v___x_2468_ = v_reuseFailAlloc_2486_;
goto v_reusejp_2467_;
}
v_reusejp_2467_:
{
lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v_mctx_2471_; lean_object* v_zetaDeltaFVarIds_2472_; lean_object* v_postponed_2473_; lean_object* v_diag_2474_; lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2484_; 
v___x_2469_ = lean_st_ref_put(v_a_2368_, v___x_2468_);
v___x_2470_ = lean_st_ref_take(v_a_2366_);
v_mctx_2471_ = lean_ctor_get(v___x_2470_, 0);
v_zetaDeltaFVarIds_2472_ = lean_ctor_get(v___x_2470_, 2);
v_postponed_2473_ = lean_ctor_get(v___x_2470_, 3);
v_diag_2474_ = lean_ctor_get(v___x_2470_, 4);
v_isSharedCheck_2484_ = !lean_is_exclusive(v___x_2470_);
if (v_isSharedCheck_2484_ == 0)
{
lean_object* v_unused_2485_; 
v_unused_2485_ = lean_ctor_get(v___x_2470_, 1);
lean_dec(v_unused_2485_);
v___x_2476_ = v___x_2470_;
v_isShared_2477_ = v_isSharedCheck_2484_;
goto v_resetjp_2475_;
}
else
{
lean_inc(v_diag_2474_);
lean_inc(v_postponed_2473_);
lean_inc(v_zetaDeltaFVarIds_2472_);
lean_inc(v_mctx_2471_);
lean_dec(v___x_2470_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2484_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
lean_object* v___x_2479_; 
if (v_isShared_2477_ == 0)
{
lean_ctor_set(v___x_2476_, 1, v___x_2449_);
v___x_2479_ = v___x_2476_;
goto v_reusejp_2478_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v_mctx_2471_);
lean_ctor_set(v_reuseFailAlloc_2483_, 1, v___x_2449_);
lean_ctor_set(v_reuseFailAlloc_2483_, 2, v_zetaDeltaFVarIds_2472_);
lean_ctor_set(v_reuseFailAlloc_2483_, 3, v_postponed_2473_);
lean_ctor_set(v_reuseFailAlloc_2483_, 4, v_diag_2474_);
v___x_2479_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2478_;
}
v_reusejp_2478_:
{
lean_object* v___x_2480_; 
v___x_2480_ = lean_st_ref_put(v_a_2366_, v___x_2479_);
return l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8(v_declName_2374_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_);
}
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
lean_dec(v_declName_2374_);
struct lean_results_1 _res = {v___y_2421_, v___y_2422_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2497_; uint8_t v_tag_2498_; 
lean_dec(v___y_2408_);
lean_dec(v_levelParams_2387_);
lean_dec(v_declName_2374_);
v_a_2497_ = lean_ctor_get(v___x_2410_, 0);
lean_inc(v_a_2497_);
lean_dec_ref_known(v___x_2410_, 1);
v_tag_2498_ = 1;
struct lean_results_1 _res = {v_a_2497_, v_tag_2498_};
return _res;
}
}
else
{
uint8_t v_tag_2499_; 
lean_dec(v_levelParams_2387_);
lean_dec(v_declName_2374_);
v_tag_2499_ = 1;
struct lean_results_1 _res = {v___y_2408_, v_tag_2499_};
return _res;
}
}
else
{
lean_object* v_a_2500_; uint8_t v_tag_2501_; 
lean_dec_ref(v___x_2398_);
lean_dec_ref(v___x_2397_);
lean_dec(v_tail_2391_);
lean_dec(v_head_2390_);
lean_dec(v_levelParams_2387_);
lean_dec(v___x_2381_);
lean_dec(v_declName_2374_);
lean_dec(v_name_2373_);
lean_dec(v_numIndices_2372_);
lean_dec(v_numParams_2371_);
lean_dec_ref(v_ctorArgs_2364_);
lean_dec_ref(v_info_2363_);
v_a_2500_ = lean_ctor_get(v___x_2399_, 0);
lean_inc(v_a_2500_);
lean_dec_ref_known(v___x_2399_, 1);
v_tag_2501_ = 1;
struct lean_results_1 _res = {v_a_2500_, v_tag_2501_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2504_; 
lean_dec(v___x_2389_);
lean_dec(v_levelParams_2387_);
lean_dec(v___x_2384_);
lean_dec(v___x_2381_);
lean_dec(v_declName_2374_);
lean_dec(v_name_2373_);
lean_dec(v_numIndices_2372_);
lean_dec(v_numParams_2371_);
lean_dec_ref(v_ctorArgs_2364_);
lean_dec_ref(v_info_2363_);
v___x_2504_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__5, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__5_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__5);
return l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9(v___x_2504_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_);
}
}
else
{
uint8_t v_tag_2507_; 
lean_dec(v___x_2384_);
lean_dec(v___x_2381_);
lean_dec(v_declName_2374_);
lean_dec(v_name_2373_);
lean_dec(v_numIndices_2372_);
lean_dec(v_numParams_2371_);
lean_dec_ref(v_ctorArgs_2364_);
lean_dec_ref(v_info_2363_);
v_tag_2507_ = 1;
struct lean_results_1 _res = {v___y_2385_, v_tag_2507_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___boxed(lean_object* v_info_2512_, lean_object* v_ctorArgs_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_){
_start:
{
lean_object* v_res_2519_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType(v_info_2512_, v_ctorArgs_2513_, v_a_2514_, v_a_2515_, v_a_2516_, v_a_2517_);
v_res_2519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2519_, 0, _res.v0);
}
lean_dec(v_a_2517_);
lean_dec_ref(v_a_2516_);
lean_dec(v_a_2515_);
lean_dec_ref(v_a_2514_);
return v_res_2519_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3(lean_object* v_i_2520_, lean_object* v_P_2521_, lean_object* v_ctorArgs_2522_, lean_object* v_xs1_2523_, lean_object* v_zs1_2524_, lean_object* v_xs2_2525_, lean_object* v_as_2526_, size_t v_sz_2527_, size_t v_i_2528_, lean_object* v_bs_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___redArg(v_i_2520_, v_P_2521_, v_ctorArgs_2522_, v_xs1_2523_, v_zs1_2524_, v_xs2_2525_, v_sz_2527_, v_i_2528_, v_bs_2529_, v___y_2530_, v___y_2531_, v___y_2532_, v___y_2533_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3___boxed(lean_object* v_i_2537_, lean_object* v_P_2538_, lean_object* v_ctorArgs_2539_, lean_object* v_xs1_2540_, lean_object* v_zs1_2541_, lean_object* v_xs2_2542_, lean_object* v_as_2543_, lean_object* v_sz_2544_, lean_object* v_i_2545_, lean_object* v_bs_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_){
_start:
{
size_t v_sz_boxed_2552_; size_t v_i_boxed_2553_; lean_object* v_res_2554_; 
v_sz_boxed_2552_ = lean_unbox_usize(v_sz_2544_);
lean_dec(v_sz_2544_);
v_i_boxed_2553_ = lean_unbox_usize(v_i_2545_);
lean_dec(v_i_2545_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__3(v_i_2537_, v_P_2538_, v_ctorArgs_2539_, v_xs1_2540_, v_zs1_2541_, v_xs2_2542_, v_as_2543_, v_sz_boxed_2552_, v_i_boxed_2553_, v_bs_2546_, v___y_2547_, v___y_2548_, v___y_2549_, v___y_2550_);
v_res_2554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2554_, 0, _res.v0);
}
lean_dec(v___y_2550_);
lean_dec_ref(v___y_2549_);
lean_dec(v___y_2548_);
lean_dec_ref(v___y_2547_);
lean_dec_ref(v_as_2543_);
return v_res_2554_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4(lean_object* v_ctorArgs_2555_, lean_object* v_P_2556_, lean_object* v_xs1_2557_, lean_object* v_xs2_2558_, lean_object* v_info_2559_, lean_object* v_indName_2560_, lean_object* v___x_2561_, lean_object* v___x_2562_, lean_object* v_ysx2_2563_, uint8_t v___y_2564_, lean_object* v___x_2565_, lean_object* v___x_2566_, lean_object* v_tail_2567_, lean_object* v___x_2568_, lean_object* v_as_2569_, size_t v_sz_2570_, size_t v_i_2571_, lean_object* v_bs_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___redArg(v_ctorArgs_2555_, v_P_2556_, v_xs1_2557_, v_xs2_2558_, v_info_2559_, v_indName_2560_, v___x_2561_, v___x_2562_, v_ysx2_2563_, v___y_2564_, v___x_2565_, v___x_2566_, v_tail_2567_, v___x_2568_, v_sz_2570_, v_i_2571_, v_bs_2572_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4___boxed(lean_object** _args){
lean_object* v_ctorArgs_2580_ = _args[0];
lean_object* v_P_2581_ = _args[1];
lean_object* v_xs1_2582_ = _args[2];
lean_object* v_xs2_2583_ = _args[3];
lean_object* v_info_2584_ = _args[4];
lean_object* v_indName_2585_ = _args[5];
lean_object* v___x_2586_ = _args[6];
lean_object* v___x_2587_ = _args[7];
lean_object* v_ysx2_2588_ = _args[8];
lean_object* v___y_2589_ = _args[9];
lean_object* v___x_2590_ = _args[10];
lean_object* v___x_2591_ = _args[11];
lean_object* v_tail_2592_ = _args[12];
lean_object* v___x_2593_ = _args[13];
lean_object* v_as_2594_ = _args[14];
lean_object* v_sz_2595_ = _args[15];
lean_object* v_i_2596_ = _args[16];
lean_object* v_bs_2597_ = _args[17];
lean_object* v___y_2598_ = _args[18];
lean_object* v___y_2599_ = _args[19];
lean_object* v___y_2600_ = _args[20];
lean_object* v___y_2601_ = _args[21];
lean_object* v___y_2602_ = _args[22];
_start:
{
uint8_t v___y_16310__boxed_2603_; size_t v_sz_boxed_2604_; size_t v_i_boxed_2605_; lean_object* v_res_2606_; 
v___y_16310__boxed_2603_ = lean_unbox(v___y_2589_);
v_sz_boxed_2604_ = lean_unbox_usize(v_sz_2595_);
lean_dec(v_sz_2595_);
v_i_boxed_2605_ = lean_unbox_usize(v_i_2596_);
lean_dec(v_i_2596_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__4(v_ctorArgs_2580_, v_P_2581_, v_xs1_2582_, v_xs2_2583_, v_info_2584_, v_indName_2585_, v___x_2586_, v___x_2587_, v_ysx2_2588_, v___y_16310__boxed_2603_, v___x_2590_, v___x_2591_, v_tail_2592_, v___x_2593_, v_as_2594_, v_sz_boxed_2604_, v_i_boxed_2605_, v_bs_2597_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_);
v_res_2606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2606_, 0, _res.v0);
}
lean_dec(v___y_2601_);
lean_dec_ref(v___y_2600_);
lean_dec(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v_as_2594_);
return v_res_2606_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6_spec__7(lean_object* v_00_u03b2_2607_){
_start:
{
lean_object* v___x_2608_; 
v___x_2608_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2);
return v___x_2608_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6___redArg(){
_start:
{
lean_object* v___x_2610_; 
v___x_2610_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2);
return v___x_2610_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6___redArg___boxed(lean_object* v___dummy_2611_){
_start:
{
lean_object* v_res_2612_; 
v_res_2612_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6___redArg();
return v_res_2612_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__6(lean_object* v_00_u03b2_2613_){
_start:
{
lean_object* v___x_2614_; 
v___x_2614_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2);
return v___x_2614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0(lean_object* v_00_u03b1_2615_, lean_object* v_constName_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0___redArg(v_constName_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2624_, lean_object* v_constName_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_){
_start:
{
lean_object* v_res_2631_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0(v_00_u03b1_2624_, v_constName_2625_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_);
v_res_2631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2631_, 0, _res.v0);
}
lean_dec(v___y_2629_);
lean_dec_ref(v___y_2628_);
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
return v_res_2631_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10(lean_object* v_declName_2632_, uint8_t v_s_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_){
_start:
{
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg(v_declName_2632_, v_s_2633_, v___y_2635_, v___y_2637_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___boxed(lean_object* v_declName_2641_, lean_object* v_s_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_){
_start:
{
uint8_t v_s_boxed_2648_; lean_object* v_res_2649_; 
v_s_boxed_2648_ = lean_unbox(v_s_2642_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10(v_declName_2641_, v_s_boxed_2648_, v___y_2643_, v___y_2644_, v___y_2645_, v___y_2646_);
v_res_2649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2649_, 0, _res.v0);
}
lean_dec(v___y_2646_);
lean_dec_ref(v___y_2645_);
lean_dec(v___y_2644_);
lean_dec_ref(v___y_2643_);
return v_res_2649_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5(lean_object* v_00_u03b1_2650_, lean_object* v_ref_2651_, lean_object* v_constName_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___redArg(v_ref_2651_, v_constName_2652_, v___y_2653_, v___y_2654_, v___y_2655_, v___y_2656_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5___boxed(lean_object* v_00_u03b1_2660_, lean_object* v_ref_2661_, lean_object* v_constName_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_){
_start:
{
lean_object* v_res_2668_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5(v_00_u03b1_2660_, v_ref_2661_, v_constName_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_);
v_res_2668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2668_, 0, _res.v0);
}
lean_dec(v___y_2666_);
lean_dec_ref(v___y_2665_);
lean_dec(v___y_2664_);
lean_dec_ref(v___y_2663_);
lean_dec(v_ref_2661_);
return v_res_2668_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12(lean_object* v_00_u03b1_2669_, lean_object* v_ref_2670_, lean_object* v_msg_2671_, lean_object* v_declHint_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_, lean_object* v___y_2676_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12___redArg(v_ref_2670_, v_msg_2671_, v_declHint_2672_, v___y_2673_, v___y_2674_, v___y_2675_, v___y_2676_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12___boxed(lean_object* v_00_u03b1_2680_, lean_object* v_ref_2681_, lean_object* v_msg_2682_, lean_object* v_declHint_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_){
_start:
{
lean_object* v_res_2689_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12(v_00_u03b1_2680_, v_ref_2681_, v_msg_2682_, v_declHint_2683_, v___y_2684_, v___y_2685_, v___y_2686_, v___y_2687_);
v_res_2689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2689_, 0, _res.v0);
}
lean_dec(v___y_2687_);
lean_dec_ref(v___y_2686_);
lean_dec(v___y_2685_);
lean_dec_ref(v___y_2684_);
lean_dec(v_ref_2681_);
return v_res_2689_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15(lean_object* v_msg_2690_, lean_object* v_declHint_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___redArg(v_msg_2690_, v_declHint_2691_, v___y_2695_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15___boxed(lean_object* v_msg_2699_, lean_object* v_declHint_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_){
_start:
{
lean_object* v_res_2706_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__14_spec__15(v_msg_2699_, v_declHint_2700_, v___y_2701_, v___y_2702_, v___y_2703_, v___y_2704_);
v_res_2706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2706_, 0, _res.v0);
}
lean_dec(v___y_2704_);
lean_dec_ref(v___y_2703_);
lean_dec(v___y_2702_);
lean_dec_ref(v___y_2701_);
return v_res_2706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15(lean_object* v_00_u03b1_2707_, lean_object* v_ref_2708_, lean_object* v_msg_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15___redArg(v_ref_2708_, v_msg_2709_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15___boxed(lean_object* v_00_u03b1_2717_, lean_object* v_ref_2718_, lean_object* v_msg_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_){
_start:
{
lean_object* v_res_2725_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0_spec__5_spec__12_spec__15(v_00_u03b1_2717_, v_ref_2718_, v_msg_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_);
v_res_2725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2725_, 0, _res.v0);
}
lean_dec(v___y_2723_);
lean_dec_ref(v___y_2722_);
lean_dec(v___y_2721_);
lean_dec_ref(v___y_2720_);
lean_dec(v_ref_2718_);
return v_res_2725_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___lam__0___boxed(lean_object* v_x_2726_, lean_object* v_xs_2727_, lean_object* v_k_2728_, lean_object* v_tail_2729_, lean_object* v_tail_2730_, lean_object* v_v_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_){
_start:
{
lean_object* v_res_2737_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___lam__0(v_x_2726_, v_xs_2727_, v_k_2728_, v_tail_2729_, v_tail_2730_, v_v_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_);
v_res_2737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2737_, 0, _res.v0);
}
lean_dec(v___y_2735_);
lean_dec_ref(v___y_2734_);
lean_dec(v___y_2733_);
lean_dec_ref(v___y_2732_);
return v_res_2737_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg(lean_object* v_xs_2741_, lean_object* v_k_2742_, lean_object* v_x_2743_, lean_object* v_x_2744_, lean_object* v_x_2745_, lean_object* v_a_2746_, lean_object* v_a_2747_, lean_object* v_a_2748_, lean_object* v_a_2749_){
_start:
{
if (lean_obj_tag(v_x_2743_) == 1)
{
if (lean_obj_tag(v_x_2744_) == 1)
{
lean_object* v_head_2751_; lean_object* v_tail_2752_; lean_object* v_head_2753_; lean_object* v_tail_2754_; lean_object* v___f_2755_; lean_object* v___y_2756_; uint8_t v___y_2757_; 
v_head_2751_ = lean_ctor_get(v_x_2743_, 0);
lean_inc(v_head_2751_);
v_tail_2752_ = lean_ctor_get(v_x_2743_, 1);
lean_inc(v_tail_2752_);
lean_dec_ref_known(v_x_2743_, 2);
v_head_2753_ = lean_ctor_get(v_x_2744_, 0);
lean_inc(v_head_2753_);
v_tail_2754_ = lean_ctor_get(v_x_2744_, 1);
lean_inc(v_tail_2754_);
lean_dec_ref_known(v_x_2744_, 2);
lean_inc_ref(v_xs_2741_);
lean_inc_ref(v_x_2745_);
v___f_2755_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_2755_, 0, v_x_2745_);
lean_closure_set(v___f_2755_, 1, v_xs_2741_);
lean_closure_set(v___f_2755_, 2, v_k_2742_);
lean_closure_set(v___f_2755_, 3, v_tail_2752_);
lean_closure_set(v___f_2755_, 4, v_tail_2754_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqHEq(v_head_2751_, v_head_2753_, v_a_2746_, v_a_2747_, v_a_2748_, v_a_2749_);
v___y_2756_ = _res.v0;
v___y_2757_ = _res.v1;
}
if (v___y_2757_ == 0)
{
lean_object* v___x_2758_; lean_object* v___x_2759_; uint8_t v___x_2760_; 
v___x_2758_ = lean_unsigned_to_nat(1u);
v___x_2759_ = lean_array_get_size(v_xs_2741_);
lean_dec_ref(v_xs_2741_);
v___x_2760_ = lean_nat_dec_lt(v___x_2758_, v___x_2759_);
if (v___x_2760_ == 0)
{
lean_object* v___x_2761_; 
lean_dec_ref(v_x_2745_);
v___x_2761_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_2761_, v___y_2756_, v___f_2755_, v_a_2746_, v_a_2747_, v_a_2748_, v_a_2749_);
}
else
{
lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; 
v___x_2764_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___closed__1));
v___x_2765_ = lean_array_get_size(v_x_2745_);
lean_dec_ref(v_x_2745_);
v___x_2766_ = lean_nat_add(v___x_2765_, v___x_2758_);
v___x_2767_ = lean_name_append_index_after(v___x_2764_, v___x_2766_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_2767_, v___y_2756_, v___f_2755_, v_a_2746_, v_a_2747_, v_a_2748_, v_a_2749_);
}
}
else
{
uint8_t v_tag_2770_; 
lean_dec_ref(v___f_2755_);
lean_dec_ref(v_x_2745_);
lean_dec_ref(v_xs_2741_);
v_tag_2770_ = 1;
struct lean_results_1 _res = {v___y_2756_, v_tag_2770_};
return _res;
}
}
else
{
lean_object* v___x_2771_; 
lean_dec_ref_known(v_x_2743_, 2);
lean_dec(v_x_2744_);
lean_dec_ref(v_xs_2741_);
lean_inc(v_a_2749_);
lean_inc_ref(v_a_2748_);
lean_inc(v_a_2747_);
lean_inc_ref(v_a_2746_);
v___x_2771_ = lean_apply_6(v_k_2742_, v_x_2745_, v_a_2746_, v_a_2747_, v_a_2748_, v_a_2749_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2771_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2771_);
lean_dec_ref(v___x_2771_);
return _res;
}
}
else
{
lean_object* v___x_2772_; 
lean_dec(v_x_2744_);
lean_dec(v_x_2743_);
lean_dec_ref(v_xs_2741_);
lean_inc(v_a_2749_);
lean_inc_ref(v_a_2748_);
lean_inc(v_a_2747_);
lean_inc_ref(v_a_2746_);
v___x_2772_ = lean_apply_6(v_k_2742_, v_x_2745_, v_a_2746_, v_a_2747_, v_a_2748_, v_a_2749_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2772_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2772_);
lean_dec_ref(v___x_2772_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___lam__0(lean_object* v_x_2773_, lean_object* v_xs_2774_, lean_object* v_k_2775_, lean_object* v_tail_2776_, lean_object* v_tail_2777_, lean_object* v_v_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_){
_start:
{
lean_object* v___x_2784_; 
v___x_2784_ = lean_array_push(v_x_2773_, v_v_2778_);
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg(v_xs_2774_, v_k_2775_, v_tail_2776_, v_tail_2777_, v___x_2784_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___boxed(lean_object* v_xs_2787_, lean_object* v_k_2788_, lean_object* v_x_2789_, lean_object* v_x_2790_, lean_object* v_x_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_, lean_object* v_a_2794_, lean_object* v_a_2795_, lean_object* v_a_2796_){
_start:
{
lean_object* v_res_2797_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg(v_xs_2787_, v_k_2788_, v_x_2789_, v_x_2790_, v_x_2791_, v_a_2792_, v_a_2793_, v_a_2794_, v_a_2795_);
v_res_2797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2797_, 0, _res.v0);
}
lean_dec(v_a_2795_);
lean_dec_ref(v_a_2794_);
lean_dec(v_a_2793_);
lean_dec_ref(v_a_2792_);
return v_res_2797_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go(lean_object* v_00_u03b1_2798_, lean_object* v_xs_2799_, lean_object* v_k_2800_, lean_object* v_x_2801_, lean_object* v_x_2802_, lean_object* v_x_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_){
_start:
{
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg(v_xs_2799_, v_k_2800_, v_x_2801_, v_x_2802_, v_x_2803_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___boxed(lean_object* v_00_u03b1_2811_, lean_object* v_xs_2812_, lean_object* v_k_2813_, lean_object* v_x_2814_, lean_object* v_x_2815_, lean_object* v_x_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_, lean_object* v_a_2819_, lean_object* v_a_2820_, lean_object* v_a_2821_){
_start:
{
lean_object* v_res_2822_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go(v_00_u03b1_2811_, v_xs_2812_, v_k_2813_, v_x_2814_, v_x_2815_, v_x_2816_, v_a_2817_, v_a_2818_, v_a_2819_, v_a_2820_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg(lean_object* v_xs_2825_, lean_object* v_ys_2826_, lean_object* v_k_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_, lean_object* v_a_2831_){
_start:
{
lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; 
lean_inc_ref(v_xs_2825_);
v___x_2833_ = lean_array_to_list(v_xs_2825_);
v___x_2834_ = lean_array_to_list(v_ys_2826_);
v___x_2835_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg___closed__0));
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg(v_xs_2825_, v_k_2827_, v___x_2833_, v___x_2834_, v___x_2835_, v_a_2828_, v_a_2829_, v_a_2830_, v_a_2831_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg___boxed(lean_object* v_xs_2838_, lean_object* v_ys_2839_, lean_object* v_k_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_, lean_object* v_a_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_){
_start:
{
lean_object* v_res_2846_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg(v_xs_2838_, v_ys_2839_, v_k_2840_, v_a_2841_, v_a_2842_, v_a_2843_, v_a_2844_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope(lean_object* v_00_u03b1_2847_, lean_object* v_inst_2848_, lean_object* v_xs_2849_, lean_object* v_ys_2850_, lean_object* v_k_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_, lean_object* v_a_2854_, lean_object* v_a_2855_){
_start:
{
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg(v_xs_2849_, v_ys_2850_, v_k_2851_, v_a_2852_, v_a_2853_, v_a_2854_, v_a_2855_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___boxed(lean_object* v_00_u03b1_2859_, lean_object* v_inst_2860_, lean_object* v_xs_2861_, lean_object* v_ys_2862_, lean_object* v_k_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_, lean_object* v_a_2866_, lean_object* v_a_2867_, lean_object* v_a_2868_){
_start:
{
lean_object* v_res_2869_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope(v_00_u03b1_2859_, v_inst_2860_, v_xs_2861_, v_ys_2862_, v_k_2863_, v_a_2864_, v_a_2865_, v_a_2866_, v_a_2867_);
v_res_2869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2869_, 0, _res.v0);
}
lean_dec(v_a_2867_);
lean_dec_ref(v_a_2866_);
lean_dec(v_a_2865_);
lean_dec_ref(v_a_2864_);
lean_dec(v_inst_2860_);
return v_res_2869_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg___lam__0___boxed(lean_object* v_x_2870_, lean_object* v_x_2871_, lean_object* v_xs_2872_, lean_object* v_k_2873_, lean_object* v_tail_2874_, lean_object* v_tail_2875_, lean_object* v_v_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_){
_start:
{
lean_object* v_res_2882_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg___lam__0(v_x_2870_, v_x_2871_, v_xs_2872_, v_k_2873_, v_tail_2874_, v_tail_2875_, v_v_2876_, v___y_2877_, v___y_2878_, v___y_2879_, v___y_2880_);
v_res_2882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2882_, 0, _res.v0);
}
lean_dec(v___y_2880_);
lean_dec_ref(v___y_2879_);
lean_dec(v___y_2878_);
lean_dec_ref(v___y_2877_);
return v_res_2882_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg(lean_object* v_xs_2883_, lean_object* v_k_2884_, lean_object* v_x_2885_, lean_object* v_x_2886_, lean_object* v_x_2887_, lean_object* v_x_2888_, lean_object* v_a_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_){
_start:
{
if (lean_obj_tag(v_x_2885_) == 1)
{
if (lean_obj_tag(v_x_2886_) == 1)
{
lean_object* v_head_2894_; lean_object* v_tail_2895_; lean_object* v_head_2896_; lean_object* v_tail_2897_; lean_object* v___f_2898_; lean_object* v___y_2899_; uint8_t v___y_2900_; 
v_head_2894_ = lean_ctor_get(v_x_2885_, 0);
lean_inc_n(v_head_2894_, 2);
v_tail_2895_ = lean_ctor_get(v_x_2885_, 1);
lean_inc_n(v_tail_2895_, 2);
lean_dec_ref_known(v_x_2885_, 2);
v_head_2896_ = lean_ctor_get(v_x_2886_, 0);
lean_inc_n(v_head_2896_, 2);
v_tail_2897_ = lean_ctor_get(v_x_2886_, 1);
lean_inc_n(v_tail_2897_, 2);
lean_dec_ref_known(v_x_2886_, 2);
lean_inc_ref(v_k_2884_);
lean_inc_ref(v_xs_2883_);
lean_inc_ref(v_x_2888_);
lean_inc_ref(v_x_2887_);
v___f_2898_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg___lam__0___boxed), 12, 6);
lean_closure_set(v___f_2898_, 0, v_x_2887_);
lean_closure_set(v___f_2898_, 1, v_x_2888_);
lean_closure_set(v___f_2898_, 2, v_xs_2883_);
lean_closure_set(v___f_2898_, 3, v_k_2884_);
lean_closure_set(v___f_2898_, 4, v_tail_2895_);
lean_closure_set(v___f_2898_, 5, v_tail_2897_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_head_2894_, v_head_2896_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_);
v___y_2899_ = _res.v0;
v___y_2900_ = _res.v1;
}
if (v___y_2900_ == 0)
{
uint8_t v___x_2917_; 
v___x_2917_ = l_List_isEmpty___redArg(v_tail_2895_);
if (v___x_2917_ == 0)
{
uint8_t v___x_2918_; 
v___x_2918_ = lean_unbox(v___y_2899_);
lean_dec(v___y_2899_);
if (v___x_2918_ == 0)
{
lean_dec(v_tail_2897_);
lean_dec(v_tail_2895_);
lean_dec_ref(v_x_2887_);
lean_dec_ref(v_k_2884_);
goto v___jp_2901_;
}
else
{
lean_object* v___y_2919_; uint8_t v___y_2920_; 
lean_dec_ref(v___f_2898_);
lean_dec(v_head_2896_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_head_2894_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_);
v___y_2919_ = _res.v0;
v___y_2920_ = _res.v1;
}
if (v___y_2920_ == 0)
{
lean_object* v___x_2921_; 
v___x_2921_ = lean_array_push(v_x_2888_, v___y_2919_);
v_x_2885_ = v_tail_2895_;
v_x_2886_ = v_tail_2897_;
v_x_2888_ = v___x_2921_;
goto _start;
}
else
{
uint8_t v_tag_2924_; 
lean_dec(v_tail_2897_);
lean_dec(v_tail_2895_);
lean_dec_ref(v_x_2888_);
lean_dec_ref(v_x_2887_);
lean_dec_ref(v_k_2884_);
lean_dec_ref(v_xs_2883_);
v_tag_2924_ = 1;
struct lean_results_1 _res = {v___y_2919_, v_tag_2924_};
return _res;
}
}
}
else
{
lean_dec(v___y_2899_);
lean_dec(v_tail_2897_);
lean_dec(v_tail_2895_);
lean_dec_ref(v_x_2887_);
lean_dec_ref(v_k_2884_);
goto v___jp_2901_;
}
v___jp_2901_:
{
lean_object* v___y_2902_; uint8_t v___y_2903_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqHEq(v_head_2894_, v_head_2896_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_);
v___y_2902_ = _res.v0;
v___y_2903_ = _res.v1;
}
if (v___y_2903_ == 0)
{
lean_object* v___x_2904_; lean_object* v___x_2905_; uint8_t v___x_2906_; 
v___x_2904_ = lean_unsigned_to_nat(1u);
v___x_2905_ = lean_array_get_size(v_xs_2883_);
lean_dec_ref(v_xs_2883_);
v___x_2906_ = lean_nat_dec_lt(v___x_2904_, v___x_2905_);
if (v___x_2906_ == 0)
{
lean_object* v___x_2907_; 
lean_dec_ref(v_x_2888_);
v___x_2907_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_2907_, v___y_2902_, v___f_2898_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_);
}
else
{
lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; 
v___x_2910_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope_go___redArg___closed__1));
v___x_2911_ = lean_array_get_size(v_x_2888_);
lean_dec_ref(v_x_2888_);
v___x_2912_ = lean_nat_add(v___x_2911_, v___x_2904_);
v___x_2913_ = lean_name_append_index_after(v___x_2910_, v___x_2912_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_2913_, v___y_2902_, v___f_2898_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_);
}
}
else
{
uint8_t v_tag_2916_; 
lean_dec_ref(v___f_2898_);
lean_dec_ref(v_x_2888_);
lean_dec_ref(v_xs_2883_);
v_tag_2916_ = 1;
struct lean_results_1 _res = {v___y_2902_, v_tag_2916_};
return _res;
}
}
}
else
{
uint8_t v_tag_2925_; 
lean_dec_ref(v___f_2898_);
lean_dec(v_tail_2897_);
lean_dec(v_head_2896_);
lean_dec(v_tail_2895_);
lean_dec(v_head_2894_);
lean_dec_ref(v_x_2888_);
lean_dec_ref(v_x_2887_);
lean_dec_ref(v_k_2884_);
lean_dec_ref(v_xs_2883_);
v_tag_2925_ = 1;
struct lean_results_1 _res = {v___y_2899_, v_tag_2925_};
return _res;
}
}
else
{
lean_object* v___x_2926_; 
lean_dec_ref_known(v_x_2885_, 2);
lean_dec(v_x_2886_);
lean_dec_ref(v_xs_2883_);
lean_inc(v_a_2892_);
lean_inc_ref(v_a_2891_);
lean_inc(v_a_2890_);
lean_inc_ref(v_a_2889_);
v___x_2926_ = lean_apply_7(v_k_2884_, v_x_2887_, v_x_2888_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2926_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2926_);
lean_dec_ref(v___x_2926_);
return _res;
}
}
else
{
lean_object* v___x_2927_; 
lean_dec(v_x_2886_);
lean_dec(v_x_2885_);
lean_dec_ref(v_xs_2883_);
lean_inc(v_a_2892_);
lean_inc_ref(v_a_2891_);
lean_inc(v_a_2890_);
lean_inc_ref(v_a_2889_);
v___x_2927_ = lean_apply_7(v_k_2884_, v_x_2887_, v_x_2888_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2927_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2927_);
lean_dec_ref(v___x_2927_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg___lam__0(lean_object* v_x_2928_, lean_object* v_x_2929_, lean_object* v_xs_2930_, lean_object* v_k_2931_, lean_object* v_tail_2932_, lean_object* v_tail_2933_, lean_object* v_v_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_){
_start:
{
lean_object* v___x_2940_; lean_object* v___x_2941_; 
lean_inc_ref(v_v_2934_);
v___x_2940_ = lean_array_push(v_x_2928_, v_v_2934_);
v___x_2941_ = lean_array_push(v_x_2929_, v_v_2934_);
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg(v_xs_2930_, v_k_2931_, v_tail_2932_, v_tail_2933_, v___x_2940_, v___x_2941_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg___boxed(lean_object* v_xs_2944_, lean_object* v_k_2945_, lean_object* v_x_2946_, lean_object* v_x_2947_, lean_object* v_x_2948_, lean_object* v_x_2949_, lean_object* v_a_2950_, lean_object* v_a_2951_, lean_object* v_a_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_){
_start:
{
lean_object* v_res_2955_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg(v_xs_2944_, v_k_2945_, v_x_2946_, v_x_2947_, v_x_2948_, v_x_2949_, v_a_2950_, v_a_2951_, v_a_2952_, v_a_2953_);
v_res_2955_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2955_, 0, _res.v0);
}
lean_dec(v_a_2953_);
lean_dec_ref(v_a_2952_);
lean_dec(v_a_2951_);
lean_dec_ref(v_a_2950_);
return v_res_2955_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go(lean_object* v_00_u03b1_2956_, lean_object* v_xs_2957_, lean_object* v_k_2958_, lean_object* v_x_2959_, lean_object* v_x_2960_, lean_object* v_x_2961_, lean_object* v_x_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_){
_start:
{
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg(v_xs_2957_, v_k_2958_, v_x_2959_, v_x_2960_, v_x_2961_, v_x_2962_, v_a_2963_, v_a_2964_, v_a_2965_, v_a_2966_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___boxed(lean_object* v_00_u03b1_2970_, lean_object* v_xs_2971_, lean_object* v_k_2972_, lean_object* v_x_2973_, lean_object* v_x_2974_, lean_object* v_x_2975_, lean_object* v_x_2976_, lean_object* v_a_2977_, lean_object* v_a_2978_, lean_object* v_a_2979_, lean_object* v_a_2980_, lean_object* v_a_2981_){
_start:
{
lean_object* v_res_2982_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go(v_00_u03b1_2970_, v_xs_2971_, v_k_2972_, v_x_2973_, v_x_2974_, v_x_2975_, v_x_2976_, v_a_2977_, v_a_2978_, v_a_2979_, v_a_2980_);
v_res_2982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2982_, 0, _res.v0);
}
lean_dec(v_a_2980_);
lean_dec_ref(v_a_2979_);
lean_dec(v_a_2978_);
lean_dec_ref(v_a_2977_);
return v_res_2982_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope___redArg(lean_object* v_xs_2983_, lean_object* v_ys_2984_, lean_object* v_k_2985_, lean_object* v_a_2986_, lean_object* v_a_2987_, lean_object* v_a_2988_, lean_object* v_a_2989_){
_start:
{
lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; 
lean_inc_ref(v_xs_2983_);
v___x_2991_ = lean_array_to_list(v_xs_2983_);
v___x_2992_ = lean_array_to_list(v_ys_2984_);
v___x_2993_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg___closed__0));
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope_go___redArg(v_xs_2983_, v_k_2985_, v___x_2991_, v___x_2992_, v___x_2993_, v___x_2993_, v_a_2986_, v_a_2987_, v_a_2988_, v_a_2989_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope___redArg___boxed(lean_object* v_xs_2996_, lean_object* v_ys_2997_, lean_object* v_k_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_){
_start:
{
lean_object* v_res_3004_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope___redArg(v_xs_2996_, v_ys_2997_, v_k_2998_, v_a_2999_, v_a_3000_, v_a_3001_, v_a_3002_);
v_res_3004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3004_, 0, _res.v0);
}
lean_dec(v_a_3002_);
lean_dec_ref(v_a_3001_);
lean_dec(v_a_3000_);
lean_dec_ref(v_a_2999_);
return v_res_3004_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope(lean_object* v_00_u03b1_3005_, lean_object* v_inst_3006_, lean_object* v_xs_3007_, lean_object* v_ys_3008_, lean_object* v_k_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_, lean_object* v_a_3012_, lean_object* v_a_3013_){
_start:
{
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope___redArg(v_xs_3007_, v_ys_3008_, v_k_3009_, v_a_3010_, v_a_3011_, v_a_3012_, v_a_3013_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope___boxed(lean_object* v_00_u03b1_3017_, lean_object* v_inst_3018_, lean_object* v_xs_3019_, lean_object* v_ys_3020_, lean_object* v_k_3021_, lean_object* v_a_3022_, lean_object* v_a_3023_, lean_object* v_a_3024_, lean_object* v_a_3025_, lean_object* v_a_3026_){
_start:
{
lean_object* v_res_3027_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope(v_00_u03b1_3017_, v_inst_3018_, v_xs_3019_, v_ys_3020_, v_k_3021_, v_a_3022_, v_a_3023_, v_a_3024_, v_a_3025_);
v_res_3027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3027_, 0, _res.v0);
}
lean_dec(v_a_3025_);
lean_dec_ref(v_a_3024_);
lean_dec(v_a_3023_);
lean_dec_ref(v_a_3022_);
lean_dec(v_inst_3018_);
return v_res_3027_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1___redArg(lean_object* v_mvarId_3028_, lean_object* v_x_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_){
_start:
{
lean_object* v___y_3035_; uint8_t v___y_3036_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3028_, v_x_3029_, v___y_3030_, v___y_3031_, v___y_3032_, v___y_3033_);
v___y_3035_ = _res.v0;
v___y_3036_ = _res.v1;
}
if (v___y_3036_ == 0)
{
uint8_t v_tag_3037_; 
v_tag_3037_ = 0;
struct lean_results_1 _res = {v___y_3035_, v_tag_3037_};
return _res;
}
else
{
uint8_t v_tag_3038_; 
v_tag_3038_ = 1;
struct lean_results_1 _res = {v___y_3035_, v_tag_3038_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1___redArg___boxed(lean_object* v_mvarId_3039_, lean_object* v_x_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_, lean_object* v___y_3045_){
_start:
{
lean_object* v_res_3046_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1___redArg(v_mvarId_3039_, v_x_3040_, v___y_3041_, v___y_3042_, v___y_3043_, v___y_3044_);
v_res_3046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3046_, 0, _res.v0);
}
lean_dec(v___y_3044_);
lean_dec_ref(v___y_3043_);
lean_dec(v___y_3042_);
lean_dec_ref(v___y_3041_);
return v_res_3046_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1(lean_object* v_00_u03b1_3047_, lean_object* v_mvarId_3048_, lean_object* v_x_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1___redArg(v_mvarId_3048_, v_x_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1___boxed(lean_object* v_00_u03b1_3057_, lean_object* v_mvarId_3058_, lean_object* v_x_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_){
_start:
{
lean_object* v_res_3065_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1(v_00_u03b1_3057_, v_mvarId_3058_, v_x_3059_, v___y_3060_, v___y_3061_, v___y_3062_, v___y_3063_);
v_res_3065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3065_, 0, _res.v0);
}
lean_dec(v___y_3063_);
lean_dec_ref(v___y_3062_);
lean_dec(v___y_3061_);
lean_dec_ref(v___y_3060_);
return v_res_3065_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__2(lean_object* v_msg_3066_, lean_object* v___y_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_){
_start:
{
lean_object* v___f_3072_; lean_object* v___x_3199__overap_3073_; lean_object* v___x_3074_; 
v___f_3072_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9___closed__0));
v___x_3199__overap_3073_ = lean_panic_fn_borrowed(v___f_3072_, v_msg_3066_);
lean_inc(v___y_3070_);
lean_inc_ref(v___y_3069_);
lean_inc(v___y_3068_);
lean_inc_ref(v___y_3067_);
v___x_3074_ = lean_apply_5(v___x_3199__overap_3073_, v___y_3067_, v___y_3068_, v___y_3069_, v___y_3070_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3074_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3074_);
lean_dec_ref(v___x_3074_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__2___boxed(lean_object* v_msg_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_, lean_object* v___y_3079_, lean_object* v___y_3080_){
_start:
{
lean_object* v_res_3081_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__2(v_msg_3075_, v___y_3076_, v___y_3077_, v___y_3078_, v___y_3079_);
v_res_3081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3081_, 0, _res.v0);
}
lean_dec(v___y_3079_);
lean_dec_ref(v___y_3078_);
lean_dec(v___y_3077_);
lean_dec_ref(v___y_3076_);
return v_res_3081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5___redArg(lean_object* v_e_3082_, lean_object* v___y_3083_){
_start:
{
uint8_t v___x_3085_; 
v___x_3085_ = l_Lean_Expr_hasMVar(v_e_3082_);
if (v___x_3085_ == 0)
{
uint8_t v_tag_3086_; 
v_tag_3086_ = 0;
struct lean_results_1 _res = {v_e_3082_, v_tag_3086_};
return _res;
}
else
{
lean_object* v___x_3087_; lean_object* v_mctx_3088_; lean_object* v___x_3089_; lean_object* v_fst_3090_; lean_object* v_snd_3091_; lean_object* v___x_3092_; lean_object* v_cache_3093_; lean_object* v_zetaDeltaFVarIds_3094_; lean_object* v_postponed_3095_; lean_object* v_diag_3096_; lean_object* v___x_3098_; uint8_t v_isShared_3099_; uint8_t v_isSharedCheck_3105_; 
v___x_3087_ = lean_st_ref_get(v___y_3083_);
v_mctx_3088_ = lean_ctor_get(v___x_3087_, 0);
lean_inc_ref(v_mctx_3088_);
lean_dec(v___x_3087_);
v___x_3089_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_3082_, v_mctx_3088_);
v_fst_3090_ = lean_ctor_get(v___x_3089_, 0);
lean_inc(v_fst_3090_);
v_snd_3091_ = lean_ctor_get(v___x_3089_, 1);
lean_inc(v_snd_3091_);
lean_dec_ref(v___x_3089_);
v___x_3092_ = lean_st_ref_take(v___y_3083_);
v_cache_3093_ = lean_ctor_get(v___x_3092_, 1);
v_zetaDeltaFVarIds_3094_ = lean_ctor_get(v___x_3092_, 2);
v_postponed_3095_ = lean_ctor_get(v___x_3092_, 3);
v_diag_3096_ = lean_ctor_get(v___x_3092_, 4);
v_isSharedCheck_3105_ = !lean_is_exclusive(v___x_3092_);
if (v_isSharedCheck_3105_ == 0)
{
lean_object* v_unused_3106_; 
v_unused_3106_ = lean_ctor_get(v___x_3092_, 0);
lean_dec(v_unused_3106_);
v___x_3098_ = v___x_3092_;
v_isShared_3099_ = v_isSharedCheck_3105_;
goto v_resetjp_3097_;
}
else
{
lean_inc(v_diag_3096_);
lean_inc(v_postponed_3095_);
lean_inc(v_zetaDeltaFVarIds_3094_);
lean_inc(v_cache_3093_);
lean_dec(v___x_3092_);
v___x_3098_ = lean_box(0);
v_isShared_3099_ = v_isSharedCheck_3105_;
goto v_resetjp_3097_;
}
v_resetjp_3097_:
{
lean_object* v___x_3101_; 
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 0, v_snd_3091_);
v___x_3101_ = v___x_3098_;
goto v_reusejp_3100_;
}
else
{
lean_object* v_reuseFailAlloc_3104_; 
v_reuseFailAlloc_3104_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3104_, 0, v_snd_3091_);
lean_ctor_set(v_reuseFailAlloc_3104_, 1, v_cache_3093_);
lean_ctor_set(v_reuseFailAlloc_3104_, 2, v_zetaDeltaFVarIds_3094_);
lean_ctor_set(v_reuseFailAlloc_3104_, 3, v_postponed_3095_);
lean_ctor_set(v_reuseFailAlloc_3104_, 4, v_diag_3096_);
v___x_3101_ = v_reuseFailAlloc_3104_;
goto v_reusejp_3100_;
}
v_reusejp_3100_:
{
lean_object* v___x_3102_; uint8_t v_tag_3103_; 
v___x_3102_ = lean_st_ref_put(v___y_3083_, v___x_3101_);
v_tag_3103_ = 0;
struct lean_results_1 _res = {v_fst_3090_, v_tag_3103_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5___redArg___boxed(lean_object* v_e_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_){
_start:
{
lean_object* v_res_3110_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5___redArg(v_e_3107_, v___y_3108_);
v_res_3110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3110_, 0, _res.v0);
}
lean_dec(v___y_3108_);
return v_res_3110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5(lean_object* v_e_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5___redArg(v_e_3111_, v___y_3113_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5___boxed(lean_object* v_e_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_){
_start:
{
lean_object* v_res_3125_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5(v_e_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_);
v_res_3125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3125_, 0, _res.v0);
}
lean_dec(v___y_3123_);
lean_dec_ref(v___y_3122_);
lean_dec(v___y_3121_);
lean_dec_ref(v___y_3120_);
return v_res_3125_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0(lean_object* v_cls_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_){
_start:
{
lean_object* v_toCold_3135_; lean_object* v_options_3136_; uint8_t v_hasTrace_3137_; 
v_toCold_3135_ = lean_ctor_get(v___y_3132_, 0);
v_options_3136_ = lean_ctor_get(v_toCold_3135_, 2);
v_hasTrace_3137_ = lean_ctor_get_uint8(v_options_3136_, sizeof(void*)*1);
if (v_hasTrace_3137_ == 0)
{
uint8_t v_tag_3138_; lean_object* v___x_3139_; 
lean_dec(v_cls_3129_);
v_tag_3138_ = 0;
v___x_3139_ = lean_box(v_hasTrace_3137_);
struct lean_results_1 _res = {v___x_3139_, v_tag_3138_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; uint8_t v___x_3143_; uint8_t v_tag_3144_; lean_object* v___x_3145_; 
v_inheritedTraceOptions_3140_ = lean_ctor_get(v_toCold_3135_, 11);
v___x_3141_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___closed__1));
v___x_3142_ = l_Lean_Name_append(v___x_3141_, v_cls_3129_);
v___x_3143_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3140_, v_options_3136_, v___x_3142_);
lean_dec(v___x_3142_);
v_tag_3144_ = 0;
v___x_3145_ = lean_box(v___x_3143_);
struct lean_results_1 _res = {v___x_3145_, v_tag_3144_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___boxed(lean_object* v_cls_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_){
_start:
{
lean_object* v_res_3152_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0(v_cls_3146_, v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_);
v_res_3152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3152_, 0, _res.v0);
}
lean_dec(v___y_3150_);
lean_dec_ref(v___y_3149_);
lean_dec(v___y_3148_);
lean_dec_ref(v___y_3147_);
return v_res_3152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0(lean_object* v_cls_3156_, lean_object* v_msg_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_){
_start:
{
lean_object* v_ref_3163_; lean_object* v___y_3164_; uint8_t v___y_3165_; lean_object* v___x_3166_; lean_object* v_traceState_3167_; lean_object* v_env_3168_; lean_object* v_nextMacroScope_3169_; lean_object* v_ngen_3170_; lean_object* v_auxDeclNGen_3171_; lean_object* v_cache_3172_; lean_object* v_recordedDeps_3173_; lean_object* v_messages_3174_; lean_object* v_infoState_3175_; lean_object* v_snapshotTasks_3176_; lean_object* v___x_3178_; uint8_t v_isShared_3179_; uint8_t v_isSharedCheck_3204_; 
v_ref_3163_ = lean_ctor_get(v___y_3160_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0_spec__4(v_msg_3157_, v___y_3158_, v___y_3159_, v___y_3160_, v___y_3161_);
v___y_3164_ = _res.v0;
v___y_3165_ = _res.v1;
}
v___x_3166_ = lean_st_ref_take(v___y_3161_);
v_traceState_3167_ = lean_ctor_get(v___x_3166_, 4);
v_env_3168_ = lean_ctor_get(v___x_3166_, 0);
v_nextMacroScope_3169_ = lean_ctor_get(v___x_3166_, 1);
v_ngen_3170_ = lean_ctor_get(v___x_3166_, 2);
v_auxDeclNGen_3171_ = lean_ctor_get(v___x_3166_, 3);
v_cache_3172_ = lean_ctor_get(v___x_3166_, 5);
v_recordedDeps_3173_ = lean_ctor_get(v___x_3166_, 6);
v_messages_3174_ = lean_ctor_get(v___x_3166_, 7);
v_infoState_3175_ = lean_ctor_get(v___x_3166_, 8);
v_snapshotTasks_3176_ = lean_ctor_get(v___x_3166_, 9);
v_isSharedCheck_3204_ = !lean_is_exclusive(v___x_3166_);
if (v_isSharedCheck_3204_ == 0)
{
v___x_3178_ = v___x_3166_;
v_isShared_3179_ = v_isSharedCheck_3204_;
goto v_resetjp_3177_;
}
else
{
lean_inc(v_snapshotTasks_3176_);
lean_inc(v_infoState_3175_);
lean_inc(v_messages_3174_);
lean_inc(v_recordedDeps_3173_);
lean_inc(v_cache_3172_);
lean_inc(v_traceState_3167_);
lean_inc(v_auxDeclNGen_3171_);
lean_inc(v_ngen_3170_);
lean_inc(v_nextMacroScope_3169_);
lean_inc(v_env_3168_);
lean_dec(v___x_3166_);
v___x_3178_ = lean_box(0);
v_isShared_3179_ = v_isSharedCheck_3204_;
goto v_resetjp_3177_;
}
v_resetjp_3177_:
{
uint64_t v_tid_3180_; lean_object* v_traces_3181_; lean_object* v___x_3183_; uint8_t v_isShared_3184_; uint8_t v_isSharedCheck_3203_; 
v_tid_3180_ = lean_ctor_get_uint64(v_traceState_3167_, sizeof(void*)*1);
v_traces_3181_ = lean_ctor_get(v_traceState_3167_, 0);
v_isSharedCheck_3203_ = !lean_is_exclusive(v_traceState_3167_);
if (v_isSharedCheck_3203_ == 0)
{
v___x_3183_ = v_traceState_3167_;
v_isShared_3184_ = v_isSharedCheck_3203_;
goto v_resetjp_3182_;
}
else
{
lean_inc(v_traces_3181_);
lean_dec(v_traceState_3167_);
v___x_3183_ = lean_box(0);
v_isShared_3184_ = v_isSharedCheck_3203_;
goto v_resetjp_3182_;
}
v_resetjp_3182_:
{
lean_object* v___x_3185_; lean_object* v___x_3186_; double v___x_3187_; uint8_t v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3196_; 
v___x_3185_ = lean_box(0);
v___x_3186_ = lean_box(0);
v___x_3187_ = lean_float_of_bits(0ULL);
v___x_3188_ = 0;
v___x_3189_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0___closed__0));
v___x_3190_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3190_, 0, v_cls_3156_);
lean_ctor_set(v___x_3190_, 1, v___x_3186_);
lean_ctor_set(v___x_3190_, 2, v___x_3189_);
lean_ctor_set_float(v___x_3190_, sizeof(void*)*3, v___x_3187_);
lean_ctor_set_float(v___x_3190_, sizeof(void*)*3 + 8, v___x_3187_);
lean_ctor_set_uint8(v___x_3190_, sizeof(void*)*3 + 16, v___x_3188_);
v___x_3191_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0___closed__1));
v___x_3192_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3192_, 0, v___x_3190_);
lean_ctor_set(v___x_3192_, 1, v___y_3164_);
lean_ctor_set(v___x_3192_, 2, v___x_3191_);
lean_inc(v_ref_3163_);
v___x_3193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3193_, 0, v_ref_3163_);
lean_ctor_set(v___x_3193_, 1, v___x_3192_);
v___x_3194_ = l_Lean_PersistentArray_push___redArg(v_traces_3181_, v___x_3193_);
if (v_isShared_3184_ == 0)
{
lean_ctor_set(v___x_3183_, 0, v___x_3194_);
v___x_3196_ = v___x_3183_;
goto v_reusejp_3195_;
}
else
{
lean_object* v_reuseFailAlloc_3202_; 
v_reuseFailAlloc_3202_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3202_, 0, v___x_3194_);
lean_ctor_set_uint64(v_reuseFailAlloc_3202_, sizeof(void*)*1, v_tid_3180_);
v___x_3196_ = v_reuseFailAlloc_3202_;
goto v_reusejp_3195_;
}
v_reusejp_3195_:
{
lean_object* v___x_3198_; 
if (v_isShared_3179_ == 0)
{
lean_ctor_set(v___x_3178_, 4, v___x_3196_);
v___x_3198_ = v___x_3178_;
goto v_reusejp_3197_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v_env_3168_);
lean_ctor_set(v_reuseFailAlloc_3201_, 1, v_nextMacroScope_3169_);
lean_ctor_set(v_reuseFailAlloc_3201_, 2, v_ngen_3170_);
lean_ctor_set(v_reuseFailAlloc_3201_, 3, v_auxDeclNGen_3171_);
lean_ctor_set(v_reuseFailAlloc_3201_, 4, v___x_3196_);
lean_ctor_set(v_reuseFailAlloc_3201_, 5, v_cache_3172_);
lean_ctor_set(v_reuseFailAlloc_3201_, 6, v_recordedDeps_3173_);
lean_ctor_set(v_reuseFailAlloc_3201_, 7, v_messages_3174_);
lean_ctor_set(v_reuseFailAlloc_3201_, 8, v_infoState_3175_);
lean_ctor_set(v_reuseFailAlloc_3201_, 9, v_snapshotTasks_3176_);
v___x_3198_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3197_;
}
v_reusejp_3197_:
{
lean_object* v___x_3199_; uint8_t v_tag_3200_; 
v___x_3199_ = lean_st_ref_put(v___y_3161_, v___x_3198_);
v_tag_3200_ = 0;
struct lean_results_1 _res = {v___x_3185_, v_tag_3200_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0___boxed(lean_object* v_cls_3205_, lean_object* v_msg_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_){
_start:
{
lean_object* v_res_3212_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0(v_cls_3205_, v_msg_3206_, v___y_3207_, v___y_3208_, v___y_3209_, v___y_3210_);
v_res_3212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3212_, 0, _res.v0);
}
lean_dec(v___y_3210_);
lean_dec_ref(v___y_3209_);
lean_dec(v___y_3208_);
lean_dec_ref(v___y_3207_);
return v_res_3212_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__1(void){
_start:
{
lean_object* v___x_3214_; lean_object* v___x_3215_; 
v___x_3214_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__0));
v___x_3215_ = l_Lean_stringToMessageData(v___x_3214_);
return v___x_3215_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__3(void){
_start:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; 
v___x_3217_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__2));
v___x_3218_ = l_Lean_stringToMessageData(v___x_3217_);
return v___x_3218_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__5(void){
_start:
{
lean_object* v___x_3220_; lean_object* v___x_3221_; 
v___x_3220_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__4));
v___x_3221_ = l_Lean_stringToMessageData(v___x_3220_);
return v___x_3221_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1(lean_object* v___f_3222_, lean_object* v___x_3223_, lean_object* v_fst_3224_, lean_object* v_cls_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_){
_start:
{
lean_object* v___x_3231_; 
lean_inc(v___y_3229_);
lean_inc_ref(v___y_3228_);
lean_inc(v___y_3227_);
lean_inc_ref(v___y_3226_);
v___x_3231_ = lean_apply_5(v___f_3222_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, lean_box(0));
if (lean_ptr_tag(v___x_3231_) == 0)
{
lean_object* v_a_3232_; uint8_t v___x_3233_; 
v_a_3232_ = lean_ctor_get(v___x_3231_, 0);
lean_inc(v_a_3232_);
lean_dec_ref_known(v___x_3231_, 1);
v___x_3233_ = lean_unbox(v_a_3232_);
lean_dec(v_a_3232_);
if (v___x_3233_ == 0)
{
lean_object* v___x_3234_; uint8_t v_tag_3235_; 
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec_ref(v___y_3226_);
lean_dec(v_cls_3225_);
lean_dec(v_fst_3224_);
lean_dec_ref(v___x_3223_);
v___x_3234_ = lean_box(0);
v_tag_3235_ = 0;
struct lean_results_1 _res = {v___x_3234_, v_tag_3235_};
return _res;
}
else
{
lean_object* v___x_3236_; 
lean_inc_ref(v___x_3223_);
v___x_3236_ = lean_infer_type(v___x_3223_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_);
if (lean_ptr_tag(v___x_3236_) == 0)
{
lean_object* v_a_3237_; lean_object* v___x_3239_; uint8_t v_isShared_3240_; uint8_t v_isSharedCheck_3256_; 
v_a_3237_ = lean_ctor_get(v___x_3236_, 0);
v_isSharedCheck_3256_ = !lean_is_exclusive(v___x_3236_);
if (v_isSharedCheck_3256_ == 0)
{
v___x_3239_ = v___x_3236_;
v_isShared_3240_ = v_isSharedCheck_3256_;
goto v_resetjp_3238_;
}
else
{
lean_inc(v_a_3237_);
lean_dec(v___x_3236_);
v___x_3239_ = lean_box(0);
v_isShared_3240_ = v_isSharedCheck_3256_;
goto v_resetjp_3238_;
}
v_resetjp_3238_:
{
lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3251_; 
v___x_3241_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__1, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__1_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__1);
v___x_3242_ = l_Lean_MessageData_ofExpr(v___x_3223_);
v___x_3243_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3243_, 0, v___x_3241_);
lean_ctor_set(v___x_3243_, 1, v___x_3242_);
v___x_3244_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__3, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__3_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__3);
v___x_3245_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3245_, 0, v___x_3243_);
lean_ctor_set(v___x_3245_, 1, v___x_3244_);
v___x_3246_ = l_Lean_MessageData_ofExpr(v_a_3237_);
v___x_3247_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3247_, 0, v___x_3245_);
lean_ctor_set(v___x_3247_, 1, v___x_3246_);
v___x_3248_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__5, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__5_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___closed__5);
v___x_3249_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3249_, 0, v___x_3247_);
lean_ctor_set(v___x_3249_, 1, v___x_3248_);
if (v_isShared_3240_ == 0)
{
lean_ctor_set_tag(v___x_3239_, 2);
lean_ctor_set(v___x_3239_, 0, v_fst_3224_);
v___x_3251_ = v___x_3239_;
goto v_reusejp_3250_;
}
else
{
lean_object* v_reuseFailAlloc_3255_; 
v_reuseFailAlloc_3255_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3255_, 0, v_fst_3224_);
v___x_3251_ = v_reuseFailAlloc_3255_;
goto v_reusejp_3250_;
}
v_reusejp_3250_:
{
lean_object* v___x_3252_; lean_object* v___y_3253_; uint8_t v___y_3254_; 
v___x_3252_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3252_, 0, v___x_3249_);
lean_ctor_set(v___x_3252_, 1, v___x_3251_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0(v_cls_3225_, v___x_3252_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_);
v___y_3253_ = _res.v0;
v___y_3254_ = _res.v1;
}
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec_ref(v___y_3226_);
struct lean_results_1 _res = {v___y_3253_, v___y_3254_};
return _res;
}
}
}
else
{
lean_object* v_a_3257_; uint8_t v_tag_3258_; 
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec_ref(v___y_3226_);
lean_dec(v_cls_3225_);
lean_dec(v_fst_3224_);
lean_dec_ref(v___x_3223_);
v_a_3257_ = lean_ctor_get(v___x_3236_, 0);
lean_inc(v_a_3257_);
lean_dec_ref_known(v___x_3236_, 1);
v_tag_3258_ = 1;
struct lean_results_1 _res = {v_a_3257_, v_tag_3258_};
return _res;
}
}
}
else
{
lean_object* v_a_3259_; uint8_t v_tag_3260_; 
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec_ref(v___y_3226_);
lean_dec(v_cls_3225_);
lean_dec(v_fst_3224_);
lean_dec_ref(v___x_3223_);
v_a_3259_ = lean_ctor_get(v___x_3231_, 0);
lean_inc(v_a_3259_);
lean_dec_ref_known(v___x_3231_, 1);
v_tag_3260_ = 1;
struct lean_results_1 _res = {v_a_3259_, v_tag_3260_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___boxed(lean_object* v___f_3261_, lean_object* v___x_3262_, lean_object* v_fst_3263_, lean_object* v_cls_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_){
_start:
{
lean_object* v_res_3270_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1(v___f_3261_, v___x_3262_, v_fst_3263_, v_cls_3264_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_);
v_res_3270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3270_, 0, _res.v0);
}
return v_res_3270_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3272_; lean_object* v___x_3273_; 
v___x_3272_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___closed__0));
v___x_3273_ = l_Lean_stringToMessageData(v___x_3272_);
return v___x_3273_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0(lean_object* v_cls_3274_, lean_object* v___x_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_){
_start:
{
lean_object* v_toCold_3284_; lean_object* v_options_3285_; uint8_t v_hasTrace_3286_; 
v_toCold_3284_ = lean_ctor_get(v___y_3278_, 0);
v_options_3285_ = lean_ctor_get(v_toCold_3284_, 2);
v_hasTrace_3286_ = lean_ctor_get_uint8(v_options_3285_, sizeof(void*)*1);
if (v_hasTrace_3286_ == 0)
{
lean_dec_ref(v___x_3275_);
lean_dec(v_cls_3274_);
goto v___jp_3281_;
}
else
{
lean_object* v_inheritedTraceOptions_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; uint8_t v___x_3290_; 
v_inheritedTraceOptions_3287_ = lean_ctor_get(v_toCold_3284_, 11);
v___x_3288_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___closed__1));
lean_inc(v_cls_3274_);
v___x_3289_ = l_Lean_Name_append(v___x_3288_, v_cls_3274_);
v___x_3290_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3287_, v_options_3285_, v___x_3289_);
lean_dec(v___x_3289_);
if (v___x_3290_ == 0)
{
lean_dec_ref(v___x_3275_);
lean_dec(v_cls_3274_);
goto v___jp_3281_;
}
else
{
lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; 
v___x_3291_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___closed__1);
v___x_3292_ = l_Lean_MessageData_ofExpr(v___x_3275_);
v___x_3293_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3293_, 0, v___x_3291_);
lean_ctor_set(v___x_3293_, 1, v___x_3292_);
return l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0(v_cls_3274_, v___x_3293_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_);
}
}
v___jp_3281_:
{
lean_object* v___x_3282_; uint8_t v_tag_3283_; 
v___x_3282_ = lean_box(0);
v_tag_3283_ = 0;
struct lean_results_1 _res = {v___x_3282_, v_tag_3283_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___boxed(lean_object* v_cls_3296_, lean_object* v___x_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_){
_start:
{
lean_object* v_res_3303_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0(v_cls_3296_, v___x_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_);
v_res_3303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3303_, 0, _res.v0);
}
lean_dec(v___y_3301_);
lean_dec_ref(v___y_3300_);
lean_dec(v___y_3299_);
lean_dec_ref(v___y_3298_);
return v_res_3303_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3(lean_object* v_as_3308_, size_t v_sz_3309_, size_t v_i_3310_, lean_object* v_b_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_){
_start:
{
uint8_t v___x_3317_; 
v___x_3317_ = lean_usize_dec_lt(v_i_3310_, v_sz_3309_);
if (v___x_3317_ == 0)
{
uint8_t v_tag_3318_; 
v_tag_3318_ = 0;
struct lean_results_1 _res = {v_b_3311_, v_tag_3318_};
return _res;
}
else
{
lean_object* v_fst_3319_; lean_object* v_snd_3320_; lean_object* v_cls_3321_; lean_object* v_a_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___f_3325_; lean_object* v___y_3326_; uint8_t v___y_3327_; 
v_fst_3319_ = lean_ctor_get(v_b_3311_, 0);
lean_inc_n(v_fst_3319_, 2);
v_snd_3320_ = lean_ctor_get(v_b_3311_, 1);
lean_inc(v_snd_3320_);
lean_dec_ref(v_b_3311_);
v_cls_3321_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1));
v_a_3322_ = lean_array_uget_borrowed(v_as_3308_, v_i_3310_);
v___x_3323_ = l_Lean_Expr_fvarId_x21(v_a_3322_);
v___x_3324_ = l_Lean_Meta_FVarSubst_get(v_snd_3320_, v___x_3323_);
lean_inc_ref(v___x_3324_);
v___f_3325_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3325_, 0, v_cls_3321_);
lean_closure_set(v___f_3325_, 1, v___x_3324_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1___redArg(v_fst_3319_, v___f_3325_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_);
v___y_3326_ = _res.v0;
v___y_3327_ = _res.v1;
}
if (v___y_3327_ == 0)
{
lean_object* v___x_3328_; lean_object* v___y_3329_; uint8_t v___y_3330_; 
lean_dec(v___y_3326_);
v___x_3328_ = l_Lean_Expr_fvarId_x21(v___x_3324_);
lean_dec_ref(v___x_3324_);
{
struct lean_results_1 _res = l_Lean_Meta_substEq(v_fst_3319_, v___x_3328_, v_snd_3320_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_);
v___y_3329_ = _res.v0;
v___y_3330_ = _res.v1;
}
if (v___y_3330_ == 0)
{
lean_object* v_fst_3331_; lean_object* v_snd_3332_; lean_object* v___x_3334_; uint8_t v_isShared_3335_; uint8_t v_isSharedCheck_3343_; 
v_fst_3331_ = lean_ctor_get(v___y_3329_, 0);
v_snd_3332_ = lean_ctor_get(v___y_3329_, 1);
v_isSharedCheck_3343_ = !lean_is_exclusive(v___y_3329_);
if (v_isSharedCheck_3343_ == 0)
{
v___x_3334_ = v___y_3329_;
v_isShared_3335_ = v_isSharedCheck_3343_;
goto v_resetjp_3333_;
}
else
{
lean_inc(v_snd_3332_);
lean_inc(v_fst_3331_);
lean_dec(v___y_3329_);
v___x_3334_ = lean_box(0);
v_isShared_3335_ = v_isSharedCheck_3343_;
goto v_resetjp_3333_;
}
v_resetjp_3333_:
{
lean_object* v___x_3337_; 
if (v_isShared_3335_ == 0)
{
lean_ctor_set(v___x_3334_, 1, v_fst_3331_);
lean_ctor_set(v___x_3334_, 0, v_snd_3332_);
v___x_3337_ = v___x_3334_;
goto v_reusejp_3336_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v_snd_3332_);
lean_ctor_set(v_reuseFailAlloc_3342_, 1, v_fst_3331_);
v___x_3337_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3336_;
}
v_reusejp_3336_:
{
size_t v___x_3338_; size_t v___x_3339_; 
v___x_3338_ = ((size_t)1ULL);
v___x_3339_ = lean_usize_add(v_i_3310_, v___x_3338_);
v_i_3310_ = v___x_3339_;
v_b_3311_ = v___x_3337_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3344_; 
v_tag_3344_ = 1;
struct lean_results_1 _res = {v___y_3329_, v_tag_3344_};
return _res;
}
}
else
{
uint8_t v_tag_3345_; 
lean_dec_ref(v___x_3324_);
lean_dec(v_snd_3320_);
lean_dec(v_fst_3319_);
v_tag_3345_ = 1;
struct lean_results_1 _res = {v___y_3326_, v_tag_3345_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___boxed(lean_object* v_as_3346_, lean_object* v_sz_3347_, lean_object* v_i_3348_, lean_object* v_b_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_){
_start:
{
size_t v_sz_boxed_3355_; size_t v_i_boxed_3356_; lean_object* v_res_3357_; 
v_sz_boxed_3355_ = lean_unbox_usize(v_sz_3347_);
lean_dec(v_sz_3347_);
v_i_boxed_3356_ = lean_unbox_usize(v_i_3348_);
lean_dec(v_i_3348_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3(v_as_3346_, v_sz_boxed_3355_, v_i_boxed_3356_, v_b_3349_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_);
v_res_3357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3357_, 0, _res.v0);
}
lean_dec(v___y_3353_);
lean_dec_ref(v___y_3352_);
lean_dec(v___y_3351_);
lean_dec_ref(v___y_3350_);
lean_dec_ref(v_as_3346_);
return v_res_3357_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8_spec__9___redArg(lean_object* v_x_3358_, lean_object* v_x_3359_, lean_object* v_x_3360_, lean_object* v_x_3361_){
_start:
{
lean_object* v_ks_3362_; lean_object* v_vs_3363_; lean_object* v___x_3365_; uint8_t v_isShared_3366_; uint8_t v_isSharedCheck_3387_; 
v_ks_3362_ = lean_ctor_get(v_x_3358_, 0);
v_vs_3363_ = lean_ctor_get(v_x_3358_, 1);
v_isSharedCheck_3387_ = !lean_is_exclusive(v_x_3358_);
if (v_isSharedCheck_3387_ == 0)
{
v___x_3365_ = v_x_3358_;
v_isShared_3366_ = v_isSharedCheck_3387_;
goto v_resetjp_3364_;
}
else
{
lean_inc(v_vs_3363_);
lean_inc(v_ks_3362_);
lean_dec(v_x_3358_);
v___x_3365_ = lean_box(0);
v_isShared_3366_ = v_isSharedCheck_3387_;
goto v_resetjp_3364_;
}
v_resetjp_3364_:
{
lean_object* v___x_3367_; uint8_t v___x_3368_; 
v___x_3367_ = lean_array_get_size(v_ks_3362_);
v___x_3368_ = lean_nat_dec_lt(v_x_3359_, v___x_3367_);
if (v___x_3368_ == 0)
{
lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3372_; 
lean_dec(v_x_3359_);
v___x_3369_ = lean_array_push(v_ks_3362_, v_x_3360_);
v___x_3370_ = lean_array_push(v_vs_3363_, v_x_3361_);
if (v_isShared_3366_ == 0)
{
lean_ctor_set(v___x_3365_, 1, v___x_3370_);
lean_ctor_set(v___x_3365_, 0, v___x_3369_);
v___x_3372_ = v___x_3365_;
goto v_reusejp_3371_;
}
else
{
lean_object* v_reuseFailAlloc_3373_; 
v_reuseFailAlloc_3373_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3373_, 0, v___x_3369_);
lean_ctor_set(v_reuseFailAlloc_3373_, 1, v___x_3370_);
v___x_3372_ = v_reuseFailAlloc_3373_;
goto v_reusejp_3371_;
}
v_reusejp_3371_:
{
return v___x_3372_;
}
}
else
{
lean_object* v_k_x27_3374_; uint8_t v___x_3375_; 
v_k_x27_3374_ = lean_array_fget_borrowed(v_ks_3362_, v_x_3359_);
v___x_3375_ = l_Lean_instBEqMVarId_beq(v_x_3360_, v_k_x27_3374_);
if (v___x_3375_ == 0)
{
lean_object* v___x_3377_; 
if (v_isShared_3366_ == 0)
{
v___x_3377_ = v___x_3365_;
goto v_reusejp_3376_;
}
else
{
lean_object* v_reuseFailAlloc_3381_; 
v_reuseFailAlloc_3381_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3381_, 0, v_ks_3362_);
lean_ctor_set(v_reuseFailAlloc_3381_, 1, v_vs_3363_);
v___x_3377_ = v_reuseFailAlloc_3381_;
goto v_reusejp_3376_;
}
v_reusejp_3376_:
{
lean_object* v___x_3378_; lean_object* v___x_3379_; 
v___x_3378_ = lean_unsigned_to_nat(1u);
v___x_3379_ = lean_nat_add(v_x_3359_, v___x_3378_);
lean_dec(v_x_3359_);
v_x_3358_ = v___x_3377_;
v_x_3359_ = v___x_3379_;
goto _start;
}
}
else
{
lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3385_; 
v___x_3382_ = lean_array_fset(v_ks_3362_, v_x_3359_, v_x_3360_);
v___x_3383_ = lean_array_fset(v_vs_3363_, v_x_3359_, v_x_3361_);
lean_dec(v_x_3359_);
if (v_isShared_3366_ == 0)
{
lean_ctor_set(v___x_3365_, 1, v___x_3383_);
lean_ctor_set(v___x_3365_, 0, v___x_3382_);
v___x_3385_ = v___x_3365_;
goto v_reusejp_3384_;
}
else
{
lean_object* v_reuseFailAlloc_3386_; 
v_reuseFailAlloc_3386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3386_, 0, v___x_3382_);
lean_ctor_set(v_reuseFailAlloc_3386_, 1, v___x_3383_);
v___x_3385_ = v_reuseFailAlloc_3386_;
goto v_reusejp_3384_;
}
v_reusejp_3384_:
{
return v___x_3385_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8___redArg(lean_object* v_n_3388_, lean_object* v_k_3389_, lean_object* v_v_3390_){
_start:
{
lean_object* v___x_3391_; lean_object* v___x_3392_; 
v___x_3391_ = lean_unsigned_to_nat(0u);
v___x_3392_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8_spec__9___redArg(v_n_3388_, v___x_3391_, v_k_3389_, v_v_3390_);
return v___x_3392_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_3393_; 
v___x_3393_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_3393_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg(lean_object* v_x_3394_, size_t v_x_3395_, size_t v_x_3396_, lean_object* v_x_3397_, lean_object* v_x_3398_){
_start:
{
if (lean_ptr_tag(v_x_3394_) == 0)
{
lean_object* v_es_3399_; size_t v___x_3400_; size_t v___x_3401_; lean_object* v_j_3402_; lean_object* v___x_3403_; uint8_t v___x_3404_; 
v_es_3399_ = lean_ctor_get(v_x_3394_, 0);
v___x_3400_ = ((size_t)31ULL);
v___x_3401_ = lean_usize_land(v_x_3395_, v___x_3400_);
v_j_3402_ = lean_usize_to_nat(v___x_3401_);
v___x_3403_ = lean_array_get_size(v_es_3399_);
v___x_3404_ = lean_nat_dec_lt(v_j_3402_, v___x_3403_);
if (v___x_3404_ == 0)
{
lean_dec(v_j_3402_);
lean_dec(v_x_3398_);
lean_dec(v_x_3397_);
return v_x_3394_;
}
else
{
lean_object* v___x_3406_; uint8_t v_isShared_3407_; uint8_t v_isSharedCheck_3444_; 
lean_inc_ref(v_es_3399_);
v_isSharedCheck_3444_ = !lean_is_exclusive(v_x_3394_);
if (v_isSharedCheck_3444_ == 0)
{
lean_object* v_unused_3445_; 
v_unused_3445_ = lean_ctor_get(v_x_3394_, 0);
lean_dec(v_unused_3445_);
v___x_3406_ = v_x_3394_;
v_isShared_3407_ = v_isSharedCheck_3444_;
goto v_resetjp_3405_;
}
else
{
lean_dec(v_x_3394_);
v___x_3406_ = lean_box(0);
v_isShared_3407_ = v_isSharedCheck_3444_;
goto v_resetjp_3405_;
}
v_resetjp_3405_:
{
lean_object* v_xs_3408_; lean_object* v_v_3409_; lean_object* v___x_3410_; lean_object* v_xs_x27_3411_; lean_object* v___y_3413_; 
v_xs_3408_ = lean_ensure_exclusive_array(v_es_3399_);
v_v_3409_ = lean_array_fget_borrowed(v_xs_3408_, v_j_3402_);
v___x_3410_ = lean_box(0);
v_xs_x27_3411_ = lean_array_fset_exclusive_no_dec(v_xs_3408_, v_j_3402_, v___x_3410_);
switch(lean_obj_tag(v_v_3409_))
{
case 0:
{
lean_object* v_key_3418_; lean_object* v_val_3419_; lean_object* v___x_3421_; uint8_t v_isShared_3422_; uint8_t v_isSharedCheck_3429_; 
v_key_3418_ = lean_ctor_get(v_v_3409_, 0);
v_val_3419_ = lean_ctor_get(v_v_3409_, 1);
v_isSharedCheck_3429_ = !lean_is_exclusive(v_v_3409_);
if (v_isSharedCheck_3429_ == 0)
{
v___x_3421_ = v_v_3409_;
v_isShared_3422_ = v_isSharedCheck_3429_;
goto v_resetjp_3420_;
}
else
{
lean_inc(v_val_3419_);
lean_inc(v_key_3418_);
lean_dec(v_v_3409_);
v___x_3421_ = lean_box(0);
v_isShared_3422_ = v_isSharedCheck_3429_;
goto v_resetjp_3420_;
}
v_resetjp_3420_:
{
uint8_t v___x_3423_; 
v___x_3423_ = l_Lean_instBEqMVarId_beq(v_x_3397_, v_key_3418_);
if (v___x_3423_ == 0)
{
lean_object* v___x_3424_; lean_object* v___x_3425_; 
lean_del_object(v___x_3421_);
v___x_3424_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3418_, v_val_3419_, v_x_3397_, v_x_3398_);
v___x_3425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3425_, 0, v___x_3424_);
v___y_3413_ = v___x_3425_;
goto v___jp_3412_;
}
else
{
lean_object* v___x_3427_; 
lean_dec(v_val_3419_);
lean_dec(v_key_3418_);
if (v_isShared_3422_ == 0)
{
lean_ctor_set(v___x_3421_, 1, v_x_3398_);
lean_ctor_set(v___x_3421_, 0, v_x_3397_);
v___x_3427_ = v___x_3421_;
goto v_reusejp_3426_;
}
else
{
lean_object* v_reuseFailAlloc_3428_; 
v_reuseFailAlloc_3428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3428_, 0, v_x_3397_);
lean_ctor_set(v_reuseFailAlloc_3428_, 1, v_x_3398_);
v___x_3427_ = v_reuseFailAlloc_3428_;
goto v_reusejp_3426_;
}
v_reusejp_3426_:
{
v___y_3413_ = v___x_3427_;
goto v___jp_3412_;
}
}
}
}
case 1:
{
lean_object* v_node_3430_; lean_object* v___x_3432_; uint8_t v_isShared_3433_; uint8_t v_isSharedCheck_3442_; 
v_node_3430_ = lean_ctor_get(v_v_3409_, 0);
v_isSharedCheck_3442_ = !lean_is_exclusive(v_v_3409_);
if (v_isSharedCheck_3442_ == 0)
{
v___x_3432_ = v_v_3409_;
v_isShared_3433_ = v_isSharedCheck_3442_;
goto v_resetjp_3431_;
}
else
{
lean_inc(v_node_3430_);
lean_dec(v_v_3409_);
v___x_3432_ = lean_box(0);
v_isShared_3433_ = v_isSharedCheck_3442_;
goto v_resetjp_3431_;
}
v_resetjp_3431_:
{
size_t v___x_3434_; size_t v___x_3435_; size_t v___x_3436_; size_t v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3440_; 
v___x_3434_ = ((size_t)5ULL);
v___x_3435_ = lean_usize_shift_right(v_x_3395_, v___x_3434_);
v___x_3436_ = ((size_t)1ULL);
v___x_3437_ = lean_usize_add(v_x_3396_, v___x_3436_);
v___x_3438_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg(v_node_3430_, v___x_3435_, v___x_3437_, v_x_3397_, v_x_3398_);
if (v_isShared_3433_ == 0)
{
lean_ctor_set(v___x_3432_, 0, v___x_3438_);
v___x_3440_ = v___x_3432_;
goto v_reusejp_3439_;
}
else
{
lean_object* v_reuseFailAlloc_3441_; 
v_reuseFailAlloc_3441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3441_, 0, v___x_3438_);
v___x_3440_ = v_reuseFailAlloc_3441_;
goto v_reusejp_3439_;
}
v_reusejp_3439_:
{
v___y_3413_ = v___x_3440_;
goto v___jp_3412_;
}
}
}
case 2:
{
lean_object* v___x_3443_; 
v___x_3443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3443_, 0, v_x_3397_);
lean_ctor_set(v___x_3443_, 1, v_x_3398_);
v___y_3413_ = v___x_3443_;
goto v___jp_3412_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3412_:
{
lean_object* v___x_3414_; lean_object* v___x_3416_; 
v___x_3414_ = lean_array_fset(v_xs_x27_3411_, v_j_3402_, v___y_3413_);
lean_dec(v_j_3402_);
if (v_isShared_3407_ == 0)
{
lean_ctor_set(v___x_3406_, 0, v___x_3414_);
v___x_3416_ = v___x_3406_;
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
}
else
{
lean_object* v_ks_3446_; lean_object* v_vs_3447_; lean_object* v___x_3449_; uint8_t v_isShared_3450_; uint8_t v_isSharedCheck_3465_; 
v_ks_3446_ = lean_ctor_get(v_x_3394_, 0);
v_vs_3447_ = lean_ctor_get(v_x_3394_, 1);
v_isSharedCheck_3465_ = !lean_is_exclusive(v_x_3394_);
if (v_isSharedCheck_3465_ == 0)
{
v___x_3449_ = v_x_3394_;
v_isShared_3450_ = v_isSharedCheck_3465_;
goto v_resetjp_3448_;
}
else
{
lean_inc(v_vs_3447_);
lean_inc(v_ks_3446_);
lean_dec(v_x_3394_);
v___x_3449_ = lean_box(0);
v_isShared_3450_ = v_isSharedCheck_3465_;
goto v_resetjp_3448_;
}
v_resetjp_3448_:
{
lean_object* v___x_3452_; 
if (v_isShared_3450_ == 0)
{
v___x_3452_ = v___x_3449_;
goto v_reusejp_3451_;
}
else
{
lean_object* v_reuseFailAlloc_3464_; 
v_reuseFailAlloc_3464_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3464_, 0, v_ks_3446_);
lean_ctor_set(v_reuseFailAlloc_3464_, 1, v_vs_3447_);
v___x_3452_ = v_reuseFailAlloc_3464_;
goto v_reusejp_3451_;
}
v_reusejp_3451_:
{
lean_object* v_newNode_3453_; size_t v___x_3454_; uint8_t v___x_3455_; 
v_newNode_3453_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8___redArg(v___x_3452_, v_x_3397_, v_x_3398_);
v___x_3454_ = ((size_t)7ULL);
v___x_3455_ = lean_usize_dec_le(v___x_3454_, v_x_3396_);
if (v___x_3455_ == 0)
{
lean_object* v___x_3456_; lean_object* v___x_3457_; uint8_t v___x_3458_; 
v___x_3456_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3453_);
v___x_3457_ = lean_unsigned_to_nat(4u);
v___x_3458_ = lean_nat_dec_lt(v___x_3456_, v___x_3457_);
lean_dec(v___x_3456_);
if (v___x_3458_ == 0)
{
lean_object* v_ks_3459_; lean_object* v_vs_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; 
v_ks_3459_ = lean_ctor_get(v_newNode_3453_, 0);
lean_inc_ref(v_ks_3459_);
v_vs_3460_ = lean_ctor_get(v_newNode_3453_, 1);
lean_inc_ref(v_vs_3460_);
lean_dec_ref(v_newNode_3453_);
v___x_3461_ = lean_unsigned_to_nat(0u);
v___x_3462_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg___closed__0);
v___x_3463_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9___redArg(v_x_3396_, v_ks_3459_, v_vs_3460_, v___x_3461_, v___x_3462_);
lean_dec_ref(v_vs_3460_);
lean_dec_ref(v_ks_3459_);
return v___x_3463_;
}
else
{
return v_newNode_3453_;
}
}
else
{
return v_newNode_3453_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9___redArg(size_t v_depth_3466_, lean_object* v_keys_3467_, lean_object* v_vals_3468_, lean_object* v_i_3469_, lean_object* v_entries_3470_){
_start:
{
lean_object* v___x_3471_; uint8_t v___x_3472_; 
v___x_3471_ = lean_array_get_size(v_keys_3467_);
v___x_3472_ = lean_nat_dec_lt(v_i_3469_, v___x_3471_);
if (v___x_3472_ == 0)
{
lean_dec(v_i_3469_);
return v_entries_3470_;
}
else
{
lean_object* v_k_3473_; lean_object* v_v_3474_; uint64_t v___x_3475_; size_t v_h_3476_; size_t v___x_3477_; lean_object* v___x_3478_; size_t v___x_3479_; size_t v___x_3480_; size_t v___x_3481_; size_t v_h_3482_; lean_object* v___x_3483_; lean_object* v___x_3484_; 
v_k_3473_ = lean_array_fget_borrowed(v_keys_3467_, v_i_3469_);
v_v_3474_ = lean_array_fget_borrowed(v_vals_3468_, v_i_3469_);
v___x_3475_ = l_Lean_instHashableMVarId_hash(v_k_3473_);
v_h_3476_ = lean_uint64_to_usize(v___x_3475_);
v___x_3477_ = ((size_t)5ULL);
v___x_3478_ = lean_unsigned_to_nat(1u);
v___x_3479_ = ((size_t)1ULL);
v___x_3480_ = lean_usize_sub(v_depth_3466_, v___x_3479_);
v___x_3481_ = lean_usize_mul(v___x_3477_, v___x_3480_);
v_h_3482_ = lean_usize_shift_right(v_h_3476_, v___x_3481_);
v___x_3483_ = lean_nat_add(v_i_3469_, v___x_3478_);
lean_dec(v_i_3469_);
lean_inc(v_v_3474_);
lean_inc(v_k_3473_);
v___x_3484_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg(v_entries_3470_, v_h_3482_, v_depth_3466_, v_k_3473_, v_v_3474_);
v_i_3469_ = v___x_3483_;
v_entries_3470_ = v___x_3484_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9___redArg___boxed(lean_object* v_depth_3486_, lean_object* v_keys_3487_, lean_object* v_vals_3488_, lean_object* v_i_3489_, lean_object* v_entries_3490_){
_start:
{
size_t v_depth_boxed_3491_; lean_object* v_res_3492_; 
v_depth_boxed_3491_ = lean_unbox_usize(v_depth_3486_);
lean_dec(v_depth_3486_);
v_res_3492_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9___redArg(v_depth_boxed_3491_, v_keys_3487_, v_vals_3488_, v_i_3489_, v_entries_3490_);
lean_dec_ref(v_vals_3488_);
lean_dec_ref(v_keys_3487_);
return v_res_3492_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg___boxed(lean_object* v_x_3493_, lean_object* v_x_3494_, lean_object* v_x_3495_, lean_object* v_x_3496_, lean_object* v_x_3497_){
_start:
{
size_t v_x_4994__boxed_3498_; size_t v_x_4995__boxed_3499_; lean_object* v_res_3500_; 
v_x_4994__boxed_3498_ = lean_unbox_usize(v_x_3494_);
lean_dec(v_x_3494_);
v_x_4995__boxed_3499_ = lean_unbox_usize(v_x_3495_);
lean_dec(v_x_3495_);
v_res_3500_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg(v_x_3493_, v_x_4994__boxed_3498_, v_x_4995__boxed_3499_, v_x_3496_, v_x_3497_);
return v_res_3500_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4___redArg(lean_object* v_x_3501_, lean_object* v_x_3502_, lean_object* v_x_3503_){
_start:
{
uint64_t v___x_3504_; size_t v___x_3505_; size_t v___x_3506_; lean_object* v___x_3507_; 
v___x_3504_ = l_Lean_instHashableMVarId_hash(v_x_3502_);
v___x_3505_ = lean_uint64_to_usize(v___x_3504_);
v___x_3506_ = ((size_t)1ULL);
v___x_3507_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg(v_x_3501_, v___x_3505_, v___x_3506_, v_x_3502_, v_x_3503_);
return v___x_3507_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4___redArg(lean_object* v_mvarId_3508_, lean_object* v_val_3509_, lean_object* v___y_3510_){
_start:
{
lean_object* v___x_3512_; lean_object* v_mctx_3513_; lean_object* v_cache_3514_; lean_object* v_zetaDeltaFVarIds_3515_; lean_object* v_postponed_3516_; lean_object* v_diag_3517_; lean_object* v___x_3519_; uint8_t v_isShared_3520_; uint8_t v_isSharedCheck_3546_; 
v___x_3512_ = lean_st_ref_take(v___y_3510_);
v_mctx_3513_ = lean_ctor_get(v___x_3512_, 0);
v_cache_3514_ = lean_ctor_get(v___x_3512_, 1);
v_zetaDeltaFVarIds_3515_ = lean_ctor_get(v___x_3512_, 2);
v_postponed_3516_ = lean_ctor_get(v___x_3512_, 3);
v_diag_3517_ = lean_ctor_get(v___x_3512_, 4);
v_isSharedCheck_3546_ = !lean_is_exclusive(v___x_3512_);
if (v_isSharedCheck_3546_ == 0)
{
v___x_3519_ = v___x_3512_;
v_isShared_3520_ = v_isSharedCheck_3546_;
goto v_resetjp_3518_;
}
else
{
lean_inc(v_diag_3517_);
lean_inc(v_postponed_3516_);
lean_inc(v_zetaDeltaFVarIds_3515_);
lean_inc(v_cache_3514_);
lean_inc(v_mctx_3513_);
lean_dec(v___x_3512_);
v___x_3519_ = lean_box(0);
v_isShared_3520_ = v_isSharedCheck_3546_;
goto v_resetjp_3518_;
}
v_resetjp_3518_:
{
lean_object* v_depth_3521_; lean_object* v_levelAssignDepth_3522_; lean_object* v_lmvarCounter_3523_; lean_object* v_mvarCounter_3524_; lean_object* v_lDecls_3525_; lean_object* v_decls_3526_; lean_object* v_userNames_3527_; lean_object* v_lAssignment_3528_; lean_object* v_eAssignment_3529_; lean_object* v_dAssignment_3530_; lean_object* v_instanceTypedMVars_3531_; lean_object* v___x_3533_; uint8_t v_isShared_3534_; uint8_t v_isSharedCheck_3545_; 
v_depth_3521_ = lean_ctor_get(v_mctx_3513_, 0);
v_levelAssignDepth_3522_ = lean_ctor_get(v_mctx_3513_, 1);
v_lmvarCounter_3523_ = lean_ctor_get(v_mctx_3513_, 2);
v_mvarCounter_3524_ = lean_ctor_get(v_mctx_3513_, 3);
v_lDecls_3525_ = lean_ctor_get(v_mctx_3513_, 4);
v_decls_3526_ = lean_ctor_get(v_mctx_3513_, 5);
v_userNames_3527_ = lean_ctor_get(v_mctx_3513_, 6);
v_lAssignment_3528_ = lean_ctor_get(v_mctx_3513_, 7);
v_eAssignment_3529_ = lean_ctor_get(v_mctx_3513_, 8);
v_dAssignment_3530_ = lean_ctor_get(v_mctx_3513_, 9);
v_instanceTypedMVars_3531_ = lean_ctor_get(v_mctx_3513_, 10);
v_isSharedCheck_3545_ = !lean_is_exclusive(v_mctx_3513_);
if (v_isSharedCheck_3545_ == 0)
{
v___x_3533_ = v_mctx_3513_;
v_isShared_3534_ = v_isSharedCheck_3545_;
goto v_resetjp_3532_;
}
else
{
lean_inc(v_instanceTypedMVars_3531_);
lean_inc(v_dAssignment_3530_);
lean_inc(v_eAssignment_3529_);
lean_inc(v_lAssignment_3528_);
lean_inc(v_userNames_3527_);
lean_inc(v_decls_3526_);
lean_inc(v_lDecls_3525_);
lean_inc(v_mvarCounter_3524_);
lean_inc(v_lmvarCounter_3523_);
lean_inc(v_levelAssignDepth_3522_);
lean_inc(v_depth_3521_);
lean_dec(v_mctx_3513_);
v___x_3533_ = lean_box(0);
v_isShared_3534_ = v_isSharedCheck_3545_;
goto v_resetjp_3532_;
}
v_resetjp_3532_:
{
lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3538_; 
v___x_3535_ = lean_box(0);
v___x_3536_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4___redArg(v_eAssignment_3529_, v_mvarId_3508_, v_val_3509_);
if (v_isShared_3534_ == 0)
{
lean_ctor_set(v___x_3533_, 8, v___x_3536_);
v___x_3538_ = v___x_3533_;
goto v_reusejp_3537_;
}
else
{
lean_object* v_reuseFailAlloc_3544_; 
v_reuseFailAlloc_3544_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_3544_, 0, v_depth_3521_);
lean_ctor_set(v_reuseFailAlloc_3544_, 1, v_levelAssignDepth_3522_);
lean_ctor_set(v_reuseFailAlloc_3544_, 2, v_lmvarCounter_3523_);
lean_ctor_set(v_reuseFailAlloc_3544_, 3, v_mvarCounter_3524_);
lean_ctor_set(v_reuseFailAlloc_3544_, 4, v_lDecls_3525_);
lean_ctor_set(v_reuseFailAlloc_3544_, 5, v_decls_3526_);
lean_ctor_set(v_reuseFailAlloc_3544_, 6, v_userNames_3527_);
lean_ctor_set(v_reuseFailAlloc_3544_, 7, v_lAssignment_3528_);
lean_ctor_set(v_reuseFailAlloc_3544_, 8, v___x_3536_);
lean_ctor_set(v_reuseFailAlloc_3544_, 9, v_dAssignment_3530_);
lean_ctor_set(v_reuseFailAlloc_3544_, 10, v_instanceTypedMVars_3531_);
v___x_3538_ = v_reuseFailAlloc_3544_;
goto v_reusejp_3537_;
}
v_reusejp_3537_:
{
lean_object* v___x_3540_; 
if (v_isShared_3520_ == 0)
{
lean_ctor_set(v___x_3519_, 0, v___x_3538_);
v___x_3540_ = v___x_3519_;
goto v_reusejp_3539_;
}
else
{
lean_object* v_reuseFailAlloc_3543_; 
v_reuseFailAlloc_3543_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3543_, 0, v___x_3538_);
lean_ctor_set(v_reuseFailAlloc_3543_, 1, v_cache_3514_);
lean_ctor_set(v_reuseFailAlloc_3543_, 2, v_zetaDeltaFVarIds_3515_);
lean_ctor_set(v_reuseFailAlloc_3543_, 3, v_postponed_3516_);
lean_ctor_set(v_reuseFailAlloc_3543_, 4, v_diag_3517_);
v___x_3540_ = v_reuseFailAlloc_3543_;
goto v_reusejp_3539_;
}
v_reusejp_3539_:
{
lean_object* v___x_3541_; uint8_t v_tag_3542_; 
v___x_3541_ = lean_st_ref_put(v___y_3510_, v___x_3540_);
v_tag_3542_ = 0;
struct lean_results_1 _res = {v___x_3535_, v_tag_3542_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4___redArg___boxed(lean_object* v_mvarId_3547_, lean_object* v_val_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_){
_start:
{
lean_object* v_res_3551_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4___redArg(v_mvarId_3547_, v_val_3548_, v___y_3549_);
v_res_3551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3551_, 0, _res.v0);
}
lean_dec(v___y_3549_);
return v_res_3551_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__2(lean_object* v_motive_3552_, lean_object* v_ys_3553_, lean_object* v_e_3554_, lean_object* v___f_3555_, lean_object* v_cls_3556_, uint8_t v___x_3557_, lean_object* v___x_3558_, lean_object* v_eqs_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_){
_start:
{
lean_object* v___x_3565_; lean_object* v___x_3566_; uint8_t v___x_3567_; 
v___x_3565_ = lean_array_get_size(v_eqs_3559_);
v___x_3566_ = lean_unsigned_to_nat(1u);
v___x_3567_ = lean_nat_dec_eq(v___x_3565_, v___x_3566_);
if (v___x_3567_ == 0)
{
lean_object* v___x_3568_; lean_object* v___x_3569_; uint8_t v___x_3570_; lean_object* v___x_3571_; lean_object* v___y_3572_; uint8_t v___y_3573_; 
v___x_3568_ = l_Lean_Expr_beta(v_motive_3552_, v_ys_3553_);
v___x_3569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3569_, 0, v___x_3568_);
v___x_3570_ = 0;
v___x_3571_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_3569_, v___x_3570_, v___x_3571_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_);
v___y_3572_ = _res.v0;
v___y_3573_ = _res.v1;
}
if (v___y_3573_ == 0)
{
lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; size_t v_sz_3577_; size_t v___x_3578_; lean_object* v___y_3579_; uint8_t v___y_3580_; 
v___x_3574_ = l_Lean_Expr_mvarId_x21(v___y_3572_);
v___x_3575_ = lean_box(0);
v___x_3576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3576_, 0, v___x_3574_);
lean_ctor_set(v___x_3576_, 1, v___x_3575_);
v_sz_3577_ = lean_array_size(v_eqs_3559_);
v___x_3578_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3(v_eqs_3559_, v_sz_3577_, v___x_3578_, v___x_3576_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_);
v___y_3579_ = _res.v0;
v___y_3580_ = _res.v1;
}
if (v___y_3580_ == 0)
{
lean_object* v_fst_3581_; lean_object* v_snd_3582_; lean_object* v___x_3583_; lean_object* v___f_3584_; lean_object* v___y_3585_; uint8_t v___y_3586_; 
v_fst_3581_ = lean_ctor_get(v___y_3579_, 0);
lean_inc_n(v_fst_3581_, 3);
v_snd_3582_ = lean_ctor_get(v___y_3579_, 1);
lean_inc(v_snd_3582_);
lean_dec(v___y_3579_);
v___x_3583_ = l_Lean_Meta_FVarSubst_apply(v_snd_3582_, v_e_3554_);
lean_dec_ref(v_e_3554_);
lean_inc_ref(v___x_3583_);
v___f_3584_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__1___boxed), 9, 4);
lean_closure_set(v___f_3584_, 0, v___f_3555_);
lean_closure_set(v___f_3584_, 1, v___x_3583_);
lean_closure_set(v___f_3584_, 2, v_fst_3581_);
lean_closure_set(v___f_3584_, 3, v_cls_3556_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__1___redArg(v_fst_3581_, v___f_3584_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_);
v___y_3585_ = _res.v0;
v___y_3586_ = _res.v1;
}
if (v___y_3586_ == 0)
{
lean_object* v___y_3587_; uint8_t v___y_3588_; lean_object* v___y_3589_; uint8_t v___y_3590_; uint8_t v___x_3591_; 
lean_dec(v___y_3585_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4___redArg(v_fst_3581_, v___x_3583_, v___y_3561_);
v___y_3587_ = _res.v0;
v___y_3588_ = _res.v1;
}
lean_dec(v___y_3587_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__5___redArg(v___y_3572_, v___y_3561_);
v___y_3589_ = _res.v0;
v___y_3590_ = _res.v1;
}
v___x_3591_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_eqs_3559_, v___y_3589_, v___x_3567_, v___x_3557_, v___x_3567_, v___x_3557_, v___x_3591_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_);
}
else
{
uint8_t v_tag_3594_; 
lean_dec_ref(v___x_3583_);
lean_dec(v_fst_3581_);
lean_dec(v___y_3572_);
v_tag_3594_ = 1;
struct lean_results_1 _res = {v___y_3585_, v_tag_3594_};
return _res;
}
}
else
{
uint8_t v_tag_3595_; 
lean_dec(v___y_3572_);
lean_dec(v_cls_3556_);
lean_dec_ref(v___f_3555_);
lean_dec_ref(v_e_3554_);
v_tag_3595_ = 1;
struct lean_results_1 _res = {v___y_3579_, v_tag_3595_};
return _res;
}
}
else
{
lean_dec(v_cls_3556_);
lean_dec_ref(v___f_3555_);
lean_dec_ref(v_e_3554_);
struct lean_results_1 _res = {v___y_3572_, v___y_3573_};
return _res;
}
}
else
{
lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___y_3598_; uint8_t v___y_3599_; 
lean_dec(v_cls_3556_);
lean_dec_ref(v___f_3555_);
lean_dec_ref(v_ys_3553_);
v___x_3596_ = lean_unsigned_to_nat(0u);
v___x_3597_ = lean_array_get_borrowed(v___x_3558_, v_eqs_3559_, v___x_3596_);
lean_inc(v___x_3597_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqNDRec(v_motive_3552_, v_e_3554_, v___x_3597_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_);
v___y_3598_ = _res.v0;
v___y_3599_ = _res.v1;
}
if (v___y_3599_ == 0)
{
uint8_t v___x_3600_; uint8_t v___x_3601_; 
v___x_3600_ = 0;
v___x_3601_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_eqs_3559_, v___y_3598_, v___x_3600_, v___x_3557_, v___x_3600_, v___x_3557_, v___x_3601_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_);
}
else
{
struct lean_results_1 _res = {v___y_3598_, v___y_3599_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__2___boxed(lean_object* v_motive_3604_, lean_object* v_ys_3605_, lean_object* v_e_3606_, lean_object* v___f_3607_, lean_object* v_cls_3608_, lean_object* v___x_3609_, lean_object* v___x_3610_, lean_object* v_eqs_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_){
_start:
{
uint8_t v___x_5226__boxed_3617_; lean_object* v_res_3618_; 
v___x_5226__boxed_3617_ = lean_unbox(v___x_3609_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__2(v_motive_3604_, v_ys_3605_, v_e_3606_, v___f_3607_, v_cls_3608_, v___x_5226__boxed_3617_, v___x_3610_, v_eqs_3611_, v___y_3612_, v___y_3613_, v___y_3614_, v___y_3615_);
v_res_3618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3618_, 0, _res.v0);
}
lean_dec(v___y_3615_);
lean_dec_ref(v___y_3614_);
lean_dec(v___y_3613_);
lean_dec_ref(v___y_3612_);
lean_dec_ref(v_eqs_3611_);
lean_dec_ref(v___x_3610_);
return v_res_3618_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__6(lean_object* v_a_3619_, lean_object* v_a_3620_){
_start:
{
if (!lean_is_scalar(v_a_3619_))
{
lean_object* v_head_3622_; lean_object* v_tail_3623_; lean_object* v___x_3625_; uint8_t v_isShared_3626_; uint8_t v_isSharedCheck_3632_; 
v_head_3622_ = lean_ctor_get(v_a_3619_, 0);
v_tail_3623_ = lean_ctor_get(v_a_3619_, 1);
v_isSharedCheck_3632_ = !lean_is_exclusive(v_a_3619_);
if (v_isSharedCheck_3632_ == 0)
{
v___x_3625_ = v_a_3619_;
v_isShared_3626_ = v_isSharedCheck_3632_;
goto v_resetjp_3624_;
}
else
{
lean_inc(v_tail_3623_);
lean_inc(v_head_3622_);
lean_dec(v_a_3619_);
v___x_3625_ = lean_box(0);
v_isShared_3626_ = v_isSharedCheck_3632_;
goto v_resetjp_3624_;
}
v_resetjp_3624_:
{
lean_object* v___x_3627_; lean_object* v___x_3629_; 
v___x_3627_ = l_Lean_MessageData_ofExpr(v_head_3622_);
if (v_isShared_3626_ == 0)
{
lean_ctor_set(v___x_3625_, 1, v_a_3620_);
lean_ctor_set(v___x_3625_, 0, v___x_3627_);
v___x_3629_ = v___x_3625_;
goto v_reusejp_3628_;
}
else
{
lean_object* v_reuseFailAlloc_3631_; 
v_reuseFailAlloc_3631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3631_, 0, v___x_3627_);
lean_ctor_set(v_reuseFailAlloc_3631_, 1, v_a_3620_);
v___x_3629_ = v_reuseFailAlloc_3631_;
goto v_reusejp_3628_;
}
v_reusejp_3628_:
{
v_a_3619_ = v_tail_3623_;
v_a_3620_ = v___x_3629_;
goto _start;
}
}
}
else
{
lean_object* v___x_3621_; 
v___x_3621_ = l_List_reverse___redArg(v_a_3620_);
return v___x_3621_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__3(void){
_start:
{
lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; 
v___x_3637_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__2));
v___x_3638_ = lean_unsigned_to_nat(2u);
v___x_3639_ = lean_unsigned_to_nat(191u);
v___x_3640_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__1));
v___x_3641_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__2));
v___x_3642_ = l_mkPanicMessageWithDecl(v___x_3641_, v___x_3640_, v___x_3639_, v___x_3638_, v___x_3637_);
return v___x_3642_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__5(void){
_start:
{
lean_object* v___x_3644_; lean_object* v___x_3645_; 
v___x_3644_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__4));
v___x_3645_ = l_Lean_stringToMessageData(v___x_3644_);
return v___x_3645_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__7(void){
_start:
{
lean_object* v___x_3647_; lean_object* v___x_3648_; 
v___x_3647_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__6));
v___x_3648_ = l_Lean_stringToMessageData(v___x_3647_);
return v___x_3648_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__9(void){
_start:
{
lean_object* v___x_3650_; lean_object* v___x_3651_; 
v___x_3650_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__8));
v___x_3651_ = l_Lean_stringToMessageData(v___x_3650_);
return v___x_3651_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope(lean_object* v_motive_3652_, lean_object* v_e_3653_, lean_object* v_xs_3654_, lean_object* v_ys_3655_, lean_object* v_a_3656_, lean_object* v_a_3657_, lean_object* v_a_3658_, lean_object* v_a_3659_){
_start:
{
lean_object* v___x_3661_; lean_object* v_cls_3662_; lean_object* v___f_3663_; lean_object* v___y_3665_; lean_object* v___y_3666_; lean_object* v___y_3667_; lean_object* v___y_3668_; lean_object* v___y_3679_; uint8_t v___y_3680_; uint8_t v___x_3681_; 
v___x_3661_ = l_Lean_instInhabitedExpr;
v_cls_3662_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1));
v___f_3663_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0(v_cls_3662_, v_a_3656_, v_a_3657_, v_a_3658_, v_a_3659_);
v___y_3679_ = _res.v0;
v___y_3680_ = _res.v1;
}
v___x_3681_ = lean_unbox(v___y_3679_);
lean_dec(v___y_3679_);
if (v___x_3681_ == 0)
{
v___y_3665_ = v_a_3656_;
v___y_3666_ = v_a_3657_;
v___y_3667_ = v_a_3658_;
v___y_3668_ = v_a_3659_;
goto v___jp_3664_;
}
else
{
lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___y_3698_; uint8_t v___y_3699_; 
v___x_3682_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__5, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__5_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__5);
lean_inc_ref(v_e_3653_);
v___x_3683_ = l_Lean_MessageData_ofExpr(v_e_3653_);
v___x_3684_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3684_, 0, v___x_3682_);
lean_ctor_set(v___x_3684_, 1, v___x_3683_);
v___x_3685_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__7, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__7_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__7);
v___x_3686_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3686_, 0, v___x_3684_);
lean_ctor_set(v___x_3686_, 1, v___x_3685_);
lean_inc_ref(v_xs_3654_);
v___x_3687_ = lean_array_to_list(v_xs_3654_);
v___x_3688_ = lean_box(0);
v___x_3689_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__6(v___x_3687_, v___x_3688_);
v___x_3690_ = l_Lean_MessageData_ofList(v___x_3689_);
v___x_3691_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3691_, 0, v___x_3686_);
lean_ctor_set(v___x_3691_, 1, v___x_3690_);
v___x_3692_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__9, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__9_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__9);
v___x_3693_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3693_, 0, v___x_3691_);
lean_ctor_set(v___x_3693_, 1, v___x_3692_);
lean_inc_ref(v_ys_3655_);
v___x_3694_ = lean_array_to_list(v_ys_3655_);
v___x_3695_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__6(v___x_3694_, v___x_3688_);
v___x_3696_ = l_Lean_MessageData_ofList(v___x_3695_);
v___x_3697_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3697_, 0, v___x_3693_);
lean_ctor_set(v___x_3697_, 1, v___x_3696_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0(v_cls_3662_, v___x_3697_, v_a_3656_, v_a_3657_, v_a_3658_, v_a_3659_);
v___y_3698_ = _res.v0;
v___y_3699_ = _res.v1;
}
if (v___y_3699_ == 0)
{
lean_dec(v___y_3698_);
v___y_3665_ = v_a_3656_;
v___y_3666_ = v_a_3657_;
v___y_3667_ = v_a_3658_;
v___y_3668_ = v_a_3659_;
goto v___jp_3664_;
}
else
{
uint8_t v_tag_3700_; 
lean_dec_ref(v_ys_3655_);
lean_dec_ref(v_xs_3654_);
lean_dec_ref(v_e_3653_);
lean_dec_ref(v_motive_3652_);
v_tag_3700_ = 1;
struct lean_results_1 _res = {v___y_3698_, v_tag_3700_};
return _res;
}
}
v___jp_3664_:
{
lean_object* v___x_3669_; lean_object* v___x_3670_; uint8_t v___x_3671_; 
v___x_3669_ = lean_array_get_size(v_xs_3654_);
v___x_3670_ = lean_array_get_size(v_ys_3655_);
v___x_3671_ = lean_nat_dec_eq(v___x_3669_, v___x_3670_);
if (v___x_3671_ == 0)
{
lean_object* v___x_3672_; 
lean_dec_ref(v_ys_3655_);
lean_dec_ref(v_xs_3654_);
lean_dec_ref(v_e_3653_);
lean_dec_ref(v_motive_3652_);
v___x_3672_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__3, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__3_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___closed__3);
return l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__2(v___x_3672_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_);
}
else
{
lean_object* v___x_3675_; lean_object* v___f_3676_; 
v___x_3675_ = lean_box(v___x_3671_);
lean_inc_ref(v_ys_3655_);
v___f_3676_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__2___boxed), 13, 7);
lean_closure_set(v___f_3676_, 0, v_motive_3652_);
lean_closure_set(v___f_3676_, 1, v_ys_3655_);
lean_closure_set(v___f_3676_, 2, v_e_3653_);
lean_closure_set(v___f_3676_, 3, v___f_3663_);
lean_closure_set(v___f_3676_, 4, v_cls_3662_);
lean_closure_set(v___f_3676_, 5, v___x_3675_);
lean_closure_set(v___f_3676_, 6, v___x_3661_);
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withEqTelescope___redArg(v_xs_3654_, v_ys_3655_, v___f_3676_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___boxed(lean_object* v_motive_3701_, lean_object* v_e_3702_, lean_object* v_xs_3703_, lean_object* v_ys_3704_, lean_object* v_a_3705_, lean_object* v_a_3706_, lean_object* v_a_3707_, lean_object* v_a_3708_, lean_object* v_a_3709_){
_start:
{
lean_object* v_res_3710_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope(v_motive_3701_, v_e_3702_, v_xs_3703_, v_ys_3704_, v_a_3705_, v_a_3706_, v_a_3707_, v_a_3708_);
v_res_3710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3710_, 0, _res.v0);
}
lean_dec(v_a_3708_);
lean_dec_ref(v_a_3707_);
lean_dec(v_a_3706_);
lean_dec_ref(v_a_3705_);
return v_res_3710_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4(lean_object* v_mvarId_3711_, lean_object* v_val_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4___redArg(v_mvarId_3711_, v_val_3712_, v___y_3714_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4___boxed(lean_object* v_mvarId_3720_, lean_object* v_val_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_){
_start:
{
lean_object* v_res_3727_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4(v_mvarId_3720_, v_val_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_);
v_res_3727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3727_, 0, _res.v0);
}
lean_dec(v___y_3725_);
lean_dec_ref(v___y_3724_);
lean_dec(v___y_3723_);
lean_dec_ref(v___y_3722_);
return v_res_3727_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4(lean_object* v_00_u03b2_3728_, lean_object* v_x_3729_, lean_object* v_x_3730_, lean_object* v_x_3731_){
_start:
{
lean_object* v___x_3732_; 
v___x_3732_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4___redArg(v_x_3729_, v_x_3730_, v_x_3731_);
return v___x_3732_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6(lean_object* v_00_u03b2_3733_, lean_object* v_x_3734_, size_t v_x_3735_, size_t v_x_3736_, lean_object* v_x_3737_, lean_object* v_x_3738_){
_start:
{
lean_object* v___x_3739_; 
v___x_3739_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___redArg(v_x_3734_, v_x_3735_, v_x_3736_, v_x_3737_, v_x_3738_);
return v___x_3739_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6___boxed(lean_object* v_00_u03b2_3740_, lean_object* v_x_3741_, lean_object* v_x_3742_, lean_object* v_x_3743_, lean_object* v_x_3744_, lean_object* v_x_3745_){
_start:
{
size_t v_x_5536__boxed_3746_; size_t v_x_5537__boxed_3747_; lean_object* v_res_3748_; 
v_x_5536__boxed_3746_ = lean_unbox_usize(v_x_3742_);
lean_dec(v_x_3742_);
v_x_5537__boxed_3747_ = lean_unbox_usize(v_x_3743_);
lean_dec(v_x_3743_);
v_res_3748_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6(v_00_u03b2_3740_, v_x_3741_, v_x_5536__boxed_3746_, v_x_5537__boxed_3747_, v_x_3744_, v_x_3745_);
return v_res_3748_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8(lean_object* v_00_u03b2_3749_, lean_object* v_n_3750_, lean_object* v_k_3751_, lean_object* v_v_3752_){
_start:
{
lean_object* v___x_3753_; 
v___x_3753_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8___redArg(v_n_3750_, v_k_3751_, v_v_3752_);
return v___x_3753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9(lean_object* v_00_u03b2_3754_, size_t v_depth_3755_, lean_object* v_keys_3756_, lean_object* v_vals_3757_, lean_object* v_heq_3758_, lean_object* v_i_3759_, lean_object* v_entries_3760_){
_start:
{
lean_object* v___x_3761_; 
v___x_3761_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9___redArg(v_depth_3755_, v_keys_3756_, v_vals_3757_, v_i_3759_, v_entries_3760_);
return v___x_3761_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9___boxed(lean_object* v_00_u03b2_3762_, lean_object* v_depth_3763_, lean_object* v_keys_3764_, lean_object* v_vals_3765_, lean_object* v_heq_3766_, lean_object* v_i_3767_, lean_object* v_entries_3768_){
_start:
{
size_t v_depth_boxed_3769_; lean_object* v_res_3770_; 
v_depth_boxed_3769_ = lean_unbox_usize(v_depth_3763_);
lean_dec(v_depth_3763_);
v_res_3770_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__9(v_00_u03b2_3762_, v_depth_boxed_3769_, v_keys_3764_, v_vals_3765_, v_heq_3766_, v_i_3767_, v_entries_3768_);
lean_dec_ref(v_vals_3765_);
lean_dec_ref(v_keys_3764_);
return v_res_3770_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8_spec__9(lean_object* v_00_u03b2_3771_, lean_object* v_x_3772_, lean_object* v_x_3773_, lean_object* v_x_3774_, lean_object* v_x_3775_){
_start:
{
lean_object* v___x_3776_; 
v___x_3776_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__4_spec__4_spec__6_spec__8_spec__9___redArg(v_x_3772_, v_x_3773_, v_x_3774_, v_x_3775_);
return v___x_3776_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__3(void){
_start:
{
lean_object* v___x_3781_; lean_object* v___x_3782_; 
v___x_3781_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__2));
v___x_3782_ = l_Lean_stringToMessageData(v___x_3781_);
return v___x_3782_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__5(void){
_start:
{
lean_object* v___x_3784_; lean_object* v___x_3785_; 
v___x_3784_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__4));
v___x_3785_ = l_Lean_stringToMessageData(v___x_3784_);
return v___x_3785_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0(lean_object* v_a_3786_, lean_object* v_as_3787_, size_t v_sz_3788_, size_t v_i_3789_, lean_object* v_b_3790_, lean_object* v___y_3791_, lean_object* v___y_3792_, lean_object* v___y_3793_, lean_object* v___y_3794_){
_start:
{
lean_object* v_a_3797_; uint8_t v___x_3802_; 
v___x_3802_ = lean_usize_dec_lt(v_i_3789_, v_sz_3788_);
if (v___x_3802_ == 0)
{
uint8_t v_tag_3803_; 
lean_dec(v_a_3786_);
v_tag_3803_ = 0;
struct lean_results_1 _res = {v_b_3790_, v_tag_3803_};
return _res;
}
else
{
lean_object* v_a_3804_; lean_object* v___x_3805_; lean_object* v___x_3806_; uint8_t v___x_3807_; 
v_a_3804_ = lean_array_uget_borrowed(v_as_3787_, v_i_3789_);
v___x_3805_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__0));
v___x_3806_ = lean_unsigned_to_nat(3u);
v___x_3807_ = l_Lean_Expr_isAppOfArity(v_a_3804_, v___x_3805_, v___x_3806_);
if (v___x_3807_ == 0)
{
lean_object* v___x_3808_; lean_object* v___x_3809_; uint8_t v___x_3810_; 
v___x_3808_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__1));
v___x_3809_ = lean_unsigned_to_nat(4u);
v___x_3810_ = l_Lean_Expr_isAppOfArity(v_a_3804_, v___x_3808_, v___x_3809_);
if (v___x_3810_ == 0)
{
lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; lean_object* v___y_3818_; uint8_t v___y_3819_; 
v___x_3811_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__3);
lean_inc(v_a_3804_);
v___x_3812_ = l_Lean_MessageData_ofExpr(v_a_3804_);
v___x_3813_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3813_, 0, v___x_3811_);
lean_ctor_set(v___x_3813_, 1, v___x_3812_);
v___x_3814_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__5);
v___x_3815_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3815_, 0, v___x_3813_);
lean_ctor_set(v___x_3815_, 1, v___x_3814_);
lean_inc(v_a_3786_);
v___x_3816_ = l_Lean_MessageData_ofName(v_a_3786_);
v___x_3817_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3817_, 0, v___x_3815_);
lean_ctor_set(v___x_3817_, 1, v___x_3816_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg(v___x_3817_, v___y_3791_, v___y_3792_, v___y_3793_, v___y_3794_);
v___y_3818_ = _res.v0;
v___y_3819_ = _res.v1;
}
if (v___y_3819_ == 0)
{
lean_dec(v___y_3818_);
v_a_3797_ = v_b_3790_;
goto v___jp_3796_;
}
else
{
uint8_t v_tag_3820_; 
lean_dec_ref(v_b_3790_);
lean_dec(v_a_3786_);
v_tag_3820_ = 1;
struct lean_results_1 _res = {v___y_3818_, v_tag_3820_};
return _res;
}
}
else
{
lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___y_3824_; uint8_t v___y_3825_; 
v___x_3821_ = l_Lean_Expr_appFn_x21(v_a_3804_);
v___x_3822_ = l_Lean_Expr_appFn_x21(v___x_3821_);
lean_dec_ref(v___x_3821_);
v___x_3823_ = l_Lean_Expr_appArg_x21(v___x_3822_);
lean_dec_ref(v___x_3822_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqRefl(v___x_3823_, v___y_3791_, v___y_3792_, v___y_3793_, v___y_3794_);
v___y_3824_ = _res.v0;
v___y_3825_ = _res.v1;
}
if (v___y_3825_ == 0)
{
lean_object* v___x_3826_; 
v___x_3826_ = l_Lean_Expr_app___override(v_b_3790_, v___y_3824_);
v_a_3797_ = v___x_3826_;
goto v___jp_3796_;
}
else
{
lean_dec_ref(v_b_3790_);
lean_dec(v_a_3786_);
struct lean_results_1 _res = {v___y_3824_, v___y_3825_};
return _res;
}
}
}
else
{
lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___y_3829_; uint8_t v___y_3830_; 
v___x_3827_ = l_Lean_Expr_appFn_x21(v_a_3804_);
v___x_3828_ = l_Lean_Expr_appArg_x21(v___x_3827_);
lean_dec_ref(v___x_3827_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___x_3828_, v___y_3791_, v___y_3792_, v___y_3793_, v___y_3794_);
v___y_3829_ = _res.v0;
v___y_3830_ = _res.v1;
}
if (v___y_3830_ == 0)
{
lean_object* v___x_3831_; 
v___x_3831_ = l_Lean_Expr_app___override(v_b_3790_, v___y_3829_);
v_a_3797_ = v___x_3831_;
goto v___jp_3796_;
}
else
{
lean_dec_ref(v_b_3790_);
lean_dec(v_a_3786_);
struct lean_results_1 _res = {v___y_3829_, v___y_3830_};
return _res;
}
}
}
v___jp_3796_:
{
size_t v___x_3798_; size_t v___x_3799_; 
v___x_3798_ = ((size_t)1ULL);
v___x_3799_ = lean_usize_add(v_i_3789_, v___x_3798_);
v_i_3789_ = v___x_3799_;
v_b_3790_ = v_a_3797_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___boxed(lean_object* v_a_3832_, lean_object* v_as_3833_, lean_object* v_sz_3834_, lean_object* v_i_3835_, lean_object* v_b_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_, lean_object* v___y_3841_){
_start:
{
size_t v_sz_boxed_3842_; size_t v_i_boxed_3843_; lean_object* v_res_3844_; 
v_sz_boxed_3842_ = lean_unbox_usize(v_sz_3834_);
lean_dec(v_sz_3834_);
v_i_boxed_3843_ = lean_unbox_usize(v_i_3835_);
lean_dec(v_i_3835_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0(v_a_3832_, v_as_3833_, v_sz_boxed_3842_, v_i_boxed_3843_, v_b_3836_, v___y_3837_, v___y_3838_, v___y_3839_, v___y_3840_);
v_res_3844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3844_, 0, _res.v0);
}
lean_dec(v___y_3840_);
lean_dec_ref(v___y_3839_);
lean_dec(v___y_3838_);
lean_dec_ref(v___y_3837_);
lean_dec_ref(v_as_3833_);
return v_res_3844_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__0(lean_object* v___x_3845_, lean_object* v_v_3846_, lean_object* v_fs1_3847_, uint8_t v___x_3848_, uint8_t v___x_3849_, uint8_t v___x_3850_, lean_object* v_k_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_){
_start:
{
lean_object* v___x_3857_; lean_object* v___y_3858_; uint8_t v___y_3859_; 
v___x_3857_ = l_Lean_Expr_getNumHeadForalls(v___x_3845_);
{
struct lean_results_1 _res = l_Lean_Meta_arrowDomainsN(v___x_3857_, v___x_3845_, v___y_3852_, v___y_3853_, v___y_3854_, v___y_3855_);
v___y_3858_ = _res.v0;
v___y_3859_ = _res.v1;
}
if (v___y_3859_ == 0)
{
size_t v_sz_3860_; size_t v___x_3861_; lean_object* v___y_3862_; uint8_t v___y_3863_; 
v_sz_3860_ = lean_array_size(v___y_3858_);
v___x_3861_ = ((size_t)0ULL);
lean_inc_ref(v_k_3851_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0(v_v_3846_, v___y_3858_, v_sz_3860_, v___x_3861_, v_k_3851_, v___y_3852_, v___y_3853_, v___y_3854_, v___y_3855_);
v___y_3862_ = _res.v0;
v___y_3863_ = _res.v1;
}
lean_dec(v___y_3858_);
if (v___y_3863_ == 0)
{
lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___y_3868_; uint8_t v___y_3869_; 
v___x_3864_ = lean_unsigned_to_nat(1u);
v___x_3865_ = lean_mk_empty_array_with_capacity(v___x_3864_);
v___x_3866_ = lean_array_push(v___x_3865_, v_k_3851_);
v___x_3867_ = l_Array_append___redArg(v_fs1_3847_, v___x_3866_);
lean_dec_ref(v___x_3866_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3867_, v___y_3862_, v___x_3848_, v___x_3849_, v___x_3848_, v___x_3849_, v___x_3850_, v___y_3852_, v___y_3853_, v___y_3854_, v___y_3855_);
v___y_3868_ = _res.v0;
v___y_3869_ = _res.v1;
}
lean_dec_ref(v___x_3867_);
struct lean_results_1 _res = {v___y_3868_, v___y_3869_};
return _res;
}
else
{
lean_dec_ref(v_k_3851_);
lean_dec_ref(v_fs1_3847_);
struct lean_results_1 _res = {v___y_3862_, v___y_3863_};
return _res;
}
}
else
{
uint8_t v_tag_3870_; 
lean_dec_ref(v_k_3851_);
lean_dec_ref(v_fs1_3847_);
lean_dec(v_v_3846_);
v_tag_3870_ = 1;
struct lean_results_1 _res = {v___y_3858_, v_tag_3870_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__0___boxed(lean_object* v___x_3871_, lean_object* v_v_3872_, lean_object* v_fs1_3873_, lean_object* v___x_3874_, lean_object* v___x_3875_, lean_object* v___x_3876_, lean_object* v_k_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_){
_start:
{
uint8_t v___x_10184__boxed_3883_; uint8_t v___x_10185__boxed_3884_; uint8_t v___x_10186__boxed_3885_; lean_object* v_res_3886_; 
v___x_10184__boxed_3883_ = lean_unbox(v___x_3874_);
v___x_10185__boxed_3884_ = lean_unbox(v___x_3875_);
v___x_10186__boxed_3885_ = lean_unbox(v___x_3876_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__0(v___x_3871_, v_v_3872_, v_fs1_3873_, v___x_10184__boxed_3883_, v___x_10185__boxed_3884_, v___x_10186__boxed_3885_, v_k_3877_, v___y_3878_, v___y_3879_, v___y_3880_, v___y_3881_);
v_res_3886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3886_, 0, _res.v0);
}
lean_dec(v___y_3881_);
lean_dec_ref(v___y_3880_);
lean_dec(v___y_3879_);
lean_dec_ref(v___y_3878_);
return v_res_3886_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1(lean_object* v___x_3890_, lean_object* v_ctorArgs_3891_, lean_object* v___x_3892_, lean_object* v___x_3893_, lean_object* v___x_3894_, lean_object* v_v_3895_, uint8_t v___x_3896_, uint8_t v___x_3897_, uint8_t v___x_3898_, lean_object* v_fs1_3899_, lean_object* v_x_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_){
_start:
{
lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___f_3915_; lean_object* v___x_3916_; 
v___x_3906_ = lean_array_get_borrowed(v___x_3890_, v_ctorArgs_3891_, v___x_3892_);
v___x_3907_ = l_Array_append___redArg(v___x_3893_, v___x_3894_);
v___x_3908_ = l_Array_append___redArg(v___x_3907_, v_fs1_3899_);
v___x_3909_ = l_Array_append___redArg(v___x_3908_, v___x_3894_);
v___x_3910_ = l_Array_append___redArg(v___x_3909_, v_fs1_3899_);
lean_inc(v___x_3906_);
v___x_3911_ = l_Lean_Expr_beta(v___x_3906_, v___x_3910_);
v___x_3912_ = lean_box(v___x_3896_);
v___x_3913_ = lean_box(v___x_3897_);
v___x_3914_ = lean_box(v___x_3898_);
lean_inc_ref(v___x_3911_);
v___f_3915_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__0___boxed), 12, 6);
lean_closure_set(v___f_3915_, 0, v___x_3911_);
lean_closure_set(v___f_3915_, 1, v_v_3895_);
lean_closure_set(v___f_3915_, 2, v_fs1_3899_);
lean_closure_set(v___f_3915_, 3, v___x_3912_);
lean_closure_set(v___f_3915_, 4, v___x_3913_);
lean_closure_set(v___f_3915_, 5, v___x_3914_);
v___x_3916_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_3916_, v___x_3911_, v___f_3915_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___boxed(lean_object* v___x_3919_, lean_object* v_ctorArgs_3920_, lean_object* v___x_3921_, lean_object* v___x_3922_, lean_object* v___x_3923_, lean_object* v_v_3924_, lean_object* v___x_3925_, lean_object* v___x_3926_, lean_object* v___x_3927_, lean_object* v_fs1_3928_, lean_object* v_x_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_){
_start:
{
uint8_t v___x_10248__boxed_3935_; uint8_t v___x_10249__boxed_3936_; uint8_t v___x_10250__boxed_3937_; lean_object* v_res_3938_; 
v___x_10248__boxed_3935_ = lean_unbox(v___x_3925_);
v___x_10249__boxed_3936_ = lean_unbox(v___x_3926_);
v___x_10250__boxed_3937_ = lean_unbox(v___x_3927_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1(v___x_3919_, v_ctorArgs_3920_, v___x_3921_, v___x_3922_, v___x_3923_, v_v_3924_, v___x_10248__boxed_3935_, v___x_10249__boxed_3936_, v___x_10250__boxed_3937_, v_fs1_3928_, v_x_3929_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_);
v_res_3938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3938_, 0, _res.v0);
}
lean_dec(v___y_3933_);
lean_dec_ref(v___y_3932_);
lean_dec(v___y_3931_);
lean_dec_ref(v___y_3930_);
lean_dec_ref(v_x_3929_);
lean_dec_ref(v___x_3923_);
lean_dec(v___x_3921_);
lean_dec_ref(v_ctorArgs_3920_);
lean_dec_ref(v___x_3919_);
return v_res_3938_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg(lean_object* v_ctorArgs_3939_, lean_object* v___x_3940_, lean_object* v___x_3941_, lean_object* v_tail_3942_, size_t v_sz_3943_, size_t v_i_3944_, lean_object* v_bs_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_){
_start:
{
uint8_t v___x_3951_; 
v___x_3951_ = lean_usize_dec_lt(v_i_3944_, v_sz_3943_);
if (v___x_3951_ == 0)
{
uint8_t v_tag_3952_; 
lean_dec(v_tail_3942_);
lean_dec_ref(v___x_3941_);
lean_dec_ref(v___x_3940_);
lean_dec_ref(v_ctorArgs_3939_);
v_tag_3952_ = 0;
struct lean_results_1 _res = {v_bs_3945_, v_tag_3952_};
return _res;
}
else
{
lean_object* v___x_3953_; uint8_t v___x_3954_; uint8_t v___x_3955_; lean_object* v_v_3956_; lean_object* v___x_3957_; lean_object* v_bs_x27_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___f_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; 
v___x_3953_ = l_Lean_instInhabitedExpr;
v___x_3954_ = 0;
v___x_3955_ = 1;
v_v_3956_ = lean_array_uget(v_bs_3945_, v_i_3944_);
v___x_3957_ = lean_unsigned_to_nat(0u);
v_bs_x27_3958_ = lean_array_uset(v_bs_3945_, v_i_3944_, v___x_3957_);
v___x_3959_ = lean_usize_to_nat(v_i_3944_);
v___x_3960_ = lean_box(v___x_3954_);
v___x_3961_ = lean_box(v___x_3951_);
v___x_3962_ = lean_box(v___x_3955_);
lean_inc(v_v_3956_);
lean_inc_ref(v___x_3941_);
lean_inc_ref(v___x_3940_);
lean_inc_ref(v_ctorArgs_3939_);
v___f_3963_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___boxed), 16, 9);
lean_closure_set(v___f_3963_, 0, v___x_3953_);
lean_closure_set(v___f_3963_, 1, v_ctorArgs_3939_);
lean_closure_set(v___f_3963_, 2, v___x_3959_);
lean_closure_set(v___f_3963_, 3, v___x_3940_);
lean_closure_set(v___f_3963_, 4, v___x_3941_);
lean_closure_set(v___f_3963_, 5, v_v_3956_);
lean_closure_set(v___f_3963_, 6, v___x_3960_);
lean_closure_set(v___f_3963_, 7, v___x_3961_);
lean_closure_set(v___f_3963_, 8, v___x_3962_);
lean_inc(v_tail_3942_);
v___x_3964_ = l_Lean_mkConst(v_v_3956_, v_tail_3942_);
v___x_3965_ = l_Lean_mkAppN(v___x_3964_, v___x_3941_);
v___x_3966_ = lean_infer_type(v___x_3965_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_);
if (lean_ptr_tag(v___x_3966_) == 0)
{
lean_object* v_a_3967_; lean_object* v___y_3968_; uint8_t v___y_3969_; 
v_a_3967_ = lean_ctor_get(v___x_3966_, 0);
lean_inc(v_a_3967_);
lean_dec_ref_known(v___x_3966_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__3___redArg(v_a_3967_, v___f_3963_, v___x_3954_, v___x_3954_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_);
v___y_3968_ = _res.v0;
v___y_3969_ = _res.v1;
}
if (v___y_3969_ == 0)
{
size_t v___x_3970_; size_t v___x_3971_; lean_object* v___x_3972_; 
v___x_3970_ = ((size_t)1ULL);
v___x_3971_ = lean_usize_add(v_i_3944_, v___x_3970_);
v___x_3972_ = lean_array_uset(v_bs_x27_3958_, v_i_3944_, v___y_3968_);
v_i_3944_ = v___x_3971_;
v_bs_3945_ = v___x_3972_;
goto _start;
}
else
{
uint8_t v_tag_3975_; 
lean_dec_ref(v_bs_x27_3958_);
lean_dec(v_tail_3942_);
lean_dec_ref(v___x_3941_);
lean_dec_ref(v___x_3940_);
lean_dec_ref(v_ctorArgs_3939_);
v_tag_3975_ = 1;
struct lean_results_1 _res = {v___y_3968_, v_tag_3975_};
return _res;
}
}
else
{
lean_object* v_a_3976_; uint8_t v_tag_3977_; 
lean_dec_ref(v___f_3963_);
lean_dec_ref(v_bs_x27_3958_);
lean_dec(v_tail_3942_);
lean_dec_ref(v___x_3941_);
lean_dec_ref(v___x_3940_);
lean_dec_ref(v_ctorArgs_3939_);
v_a_3976_ = lean_ctor_get(v___x_3966_, 0);
lean_inc(v_a_3976_);
lean_dec_ref_known(v___x_3966_, 1);
v_tag_3977_ = 1;
struct lean_results_1 _res = {v_a_3976_, v_tag_3977_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___boxed(lean_object* v_ctorArgs_3978_, lean_object* v___x_3979_, lean_object* v___x_3980_, lean_object* v_tail_3981_, lean_object* v_sz_3982_, lean_object* v_i_3983_, lean_object* v_bs_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_){
_start:
{
size_t v_sz_boxed_3990_; size_t v_i_boxed_3991_; lean_object* v_res_3992_; 
v_sz_boxed_3990_ = lean_unbox_usize(v_sz_3982_);
lean_dec(v_sz_3982_);
v_i_boxed_3991_ = lean_unbox_usize(v_i_3983_);
lean_dec(v_i_3983_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg(v_ctorArgs_3978_, v___x_3979_, v___x_3980_, v_tail_3981_, v_sz_boxed_3990_, v_i_boxed_3991_, v_bs_3984_, v___y_3985_, v___y_3986_, v___y_3987_, v___y_3988_);
v_res_3992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3992_, 0, _res.v0);
}
lean_dec(v___y_3988_);
lean_dec_ref(v___y_3987_);
lean_dec(v___y_3986_);
lean_dec_ref(v___y_3985_);
return v_res_3992_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__0(lean_object* v___x_3993_, lean_object* v___x_3994_, uint8_t v___x_3995_, uint8_t v___x_3996_, uint8_t v___x_3997_, lean_object* v_ctors_3998_, lean_object* v_ctorArgs_3999_, lean_object* v___x_4000_, lean_object* v___x_4001_, lean_object* v_tail_4002_, lean_object* v_casesOnName_4003_, lean_object* v___x_4004_, lean_object* v___x_4005_, lean_object* v___x_4006_, lean_object* v_xs2_4007_, lean_object* v___x_4008_, lean_object* v_xs1_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_){
_start:
{
lean_object* v___y_4015_; uint8_t v___y_4016_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3993_, v___x_3994_, v___x_3995_, v___x_3996_, v___x_3995_, v___x_3996_, v___x_3997_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_);
v___y_4015_ = _res.v0;
v___y_4016_ = _res.v1;
}
if (v___y_4016_ == 0)
{
lean_object* v___x_4017_; size_t v_sz_4018_; size_t v___x_4019_; lean_object* v___y_4020_; uint8_t v___y_4021_; 
v___x_4017_ = lean_array_mk(v_ctors_3998_);
v_sz_4018_ = lean_array_size(v___x_4017_);
v___x_4019_ = ((size_t)0ULL);
lean_inc_ref(v___x_4001_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg(v_ctorArgs_3999_, v___x_4000_, v___x_4001_, v_tail_4002_, v_sz_4018_, v___x_4019_, v___x_4017_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_);
v___y_4020_ = _res.v0;
v___y_4021_ = _res.v1;
}
if (v___y_4021_ == 0)
{
lean_object* v___x_4022_; lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___y_4030_; uint8_t v___y_4031_; 
v___x_4022_ = l_Lean_mkConst(v_casesOnName_4003_, v___x_4004_);
v___x_4023_ = lean_array_push(v___x_4005_, v___y_4015_);
v___x_4024_ = l_Array_append___redArg(v___x_4001_, v___x_4023_);
lean_dec_ref(v___x_4023_);
v___x_4025_ = l_Array_append___redArg(v___x_4024_, v___x_3993_);
v___x_4026_ = l_Array_append___redArg(v___x_4025_, v___y_4020_);
lean_dec(v___y_4020_);
v___x_4027_ = l_Lean_mkAppN(v___x_4022_, v___x_4026_);
lean_dec_ref(v___x_4026_);
v___x_4028_ = l_Array_append___redArg(v___x_4006_, v_xs2_4007_);
v___x_4029_ = l_Lean_mkAppN(v___x_4008_, v___x_4028_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs2_4007_, v___x_4029_, v___x_3995_, v___x_3996_, v___x_3995_, v___x_3996_, v___x_3997_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_);
v___y_4030_ = _res.v0;
v___y_4031_ = _res.v1;
}
if (v___y_4031_ == 0)
{
lean_object* v___y_4032_; uint8_t v___y_4033_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope(v___y_4030_, v___x_4027_, v_xs1_4009_, v_xs2_4007_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_);
v___y_4032_ = _res.v0;
v___y_4033_ = _res.v1;
}
if (v___y_4033_ == 0)
{
lean_object* v___y_4034_; uint8_t v___y_4035_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_4028_, v___y_4032_, v___x_3995_, v___x_3996_, v___x_3995_, v___x_3996_, v___x_3997_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_);
v___y_4034_ = _res.v0;
v___y_4035_ = _res.v1;
}
lean_dec_ref(v___x_4028_);
struct lean_results_1 _res = {v___y_4034_, v___y_4035_};
return _res;
}
else
{
lean_dec_ref(v___x_4028_);
struct lean_results_1 _res = {v___y_4032_, v___y_4033_};
return _res;
}
}
else
{
lean_dec_ref(v___x_4028_);
lean_dec_ref(v___x_4027_);
lean_dec_ref(v_xs1_4009_);
lean_dec_ref(v_xs2_4007_);
struct lean_results_1 _res = {v___y_4030_, v___y_4031_};
return _res;
}
}
else
{
uint8_t v_tag_4036_; 
lean_dec(v___y_4015_);
lean_dec_ref(v_xs1_4009_);
lean_dec_ref(v___x_4008_);
lean_dec_ref(v_xs2_4007_);
lean_dec_ref(v___x_4006_);
lean_dec_ref(v___x_4005_);
lean_dec(v___x_4004_);
lean_dec(v_casesOnName_4003_);
lean_dec_ref(v___x_4001_);
v_tag_4036_ = 1;
struct lean_results_1 _res = {v___y_4020_, v_tag_4036_};
return _res;
}
}
else
{
lean_dec_ref(v_xs1_4009_);
lean_dec_ref(v___x_4008_);
lean_dec_ref(v_xs2_4007_);
lean_dec_ref(v___x_4006_);
lean_dec_ref(v___x_4005_);
lean_dec(v___x_4004_);
lean_dec(v_casesOnName_4003_);
lean_dec(v_tail_4002_);
lean_dec_ref(v___x_4001_);
lean_dec_ref(v___x_4000_);
lean_dec_ref(v_ctorArgs_3999_);
lean_dec(v_ctors_3998_);
struct lean_results_1 _res = {v___y_4015_, v___y_4016_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__0___boxed(lean_object** _args){
lean_object* v___x_4037_ = _args[0];
lean_object* v___x_4038_ = _args[1];
lean_object* v___x_4039_ = _args[2];
lean_object* v___x_4040_ = _args[3];
lean_object* v___x_4041_ = _args[4];
lean_object* v_ctors_4042_ = _args[5];
lean_object* v_ctorArgs_4043_ = _args[6];
lean_object* v___x_4044_ = _args[7];
lean_object* v___x_4045_ = _args[8];
lean_object* v_tail_4046_ = _args[9];
lean_object* v_casesOnName_4047_ = _args[10];
lean_object* v___x_4048_ = _args[11];
lean_object* v___x_4049_ = _args[12];
lean_object* v___x_4050_ = _args[13];
lean_object* v_xs2_4051_ = _args[14];
lean_object* v___x_4052_ = _args[15];
lean_object* v_xs1_4053_ = _args[16];
lean_object* v___y_4054_ = _args[17];
lean_object* v___y_4055_ = _args[18];
lean_object* v___y_4056_ = _args[19];
lean_object* v___y_4057_ = _args[20];
lean_object* v___y_4058_ = _args[21];
_start:
{
uint8_t v___x_10406__boxed_4059_; uint8_t v___x_10407__boxed_4060_; uint8_t v___x_10408__boxed_4061_; lean_object* v_res_4062_; 
v___x_10406__boxed_4059_ = lean_unbox(v___x_4039_);
v___x_10407__boxed_4060_ = lean_unbox(v___x_4040_);
v___x_10408__boxed_4061_ = lean_unbox(v___x_4041_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__0(v___x_4037_, v___x_4038_, v___x_10406__boxed_4059_, v___x_10407__boxed_4060_, v___x_10408__boxed_4061_, v_ctors_4042_, v_ctorArgs_4043_, v___x_4044_, v___x_4045_, v_tail_4046_, v_casesOnName_4047_, v___x_4048_, v___x_4049_, v___x_4050_, v_xs2_4051_, v___x_4052_, v_xs1_4053_, v___y_4054_, v___y_4055_, v___y_4056_, v___y_4057_);
v_res_4062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4062_, 0, _res.v0);
}
lean_dec(v___y_4057_);
lean_dec_ref(v___y_4056_);
lean_dec(v___y_4055_);
lean_dec_ref(v___y_4054_);
lean_dec_ref(v___x_4037_);
return v_res_4062_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3___redArg(lean_object* v_bs_4063_, lean_object* v_k_4064_, lean_object* v___y_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_){
_start:
{
lean_object* v___y_4070_; uint8_t v___y_4071_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_box(0), v_bs_4063_, v_k_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_);
v___y_4070_ = _res.v0;
v___y_4071_ = _res.v1;
}
if (v___y_4071_ == 0)
{
uint8_t v_tag_4072_; 
v_tag_4072_ = 0;
struct lean_results_1 _res = {v___y_4070_, v_tag_4072_};
return _res;
}
else
{
uint8_t v_tag_4073_; 
v_tag_4073_ = 1;
struct lean_results_1 _res = {v___y_4070_, v_tag_4073_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3___redArg___boxed(lean_object* v_bs_4074_, lean_object* v_k_4075_, lean_object* v___y_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_){
_start:
{
lean_object* v_res_4081_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3___redArg(v_bs_4074_, v_k_4075_, v___y_4076_, v___y_4077_, v___y_4078_, v___y_4079_);
v_res_4081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4081_, 0, _res.v0);
}
lean_dec(v___y_4079_);
lean_dec_ref(v___y_4078_);
lean_dec(v___y_4077_);
lean_dec_ref(v___y_4076_);
lean_dec_ref(v_bs_4074_);
return v_res_4081_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__2(size_t v_sz_4082_, size_t v_i_4083_, lean_object* v_bs_4084_){
_start:
{
uint8_t v___x_4085_; 
v___x_4085_ = lean_usize_dec_lt(v_i_4083_, v_sz_4082_);
if (v___x_4085_ == 0)
{
return v_bs_4084_;
}
else
{
lean_object* v_v_4086_; lean_object* v___x_4087_; lean_object* v_bs_x27_4088_; lean_object* v___x_4089_; uint8_t v___x_4090_; lean_object* v___x_4091_; lean_object* v___x_4092_; size_t v___x_4093_; size_t v___x_4094_; lean_object* v___x_4095_; 
v_v_4086_ = lean_array_uget(v_bs_4084_, v_i_4083_);
v___x_4087_ = lean_unsigned_to_nat(0u);
v_bs_x27_4088_ = lean_array_uset(v_bs_4084_, v_i_4083_, v___x_4087_);
v___x_4089_ = l_Lean_Expr_fvarId_x21(v_v_4086_);
lean_dec(v_v_4086_);
v___x_4090_ = 1;
v___x_4091_ = lean_box(v___x_4090_);
v___x_4092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4092_, 0, v___x_4089_);
lean_ctor_set(v___x_4092_, 1, v___x_4091_);
v___x_4093_ = ((size_t)1ULL);
v___x_4094_ = lean_usize_add(v_i_4083_, v___x_4093_);
v___x_4095_ = lean_array_uset(v_bs_x27_4088_, v_i_4083_, v___x_4092_);
v_i_4083_ = v___x_4094_;
v_bs_4084_ = v___x_4095_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__2___boxed(lean_object* v_sz_4097_, lean_object* v_i_4098_, lean_object* v_bs_4099_){
_start:
{
size_t v_sz_boxed_4100_; size_t v_i_boxed_4101_; lean_object* v_res_4102_; 
v_sz_boxed_4100_ = lean_unbox_usize(v_sz_4097_);
lean_dec(v_sz_4097_);
v_i_boxed_4101_ = lean_unbox_usize(v_i_4098_);
lean_dec(v_i_4098_);
v_res_4102_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__2(v_sz_boxed_4100_, v_i_boxed_4101_, v_bs_4099_);
return v_res_4102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2___redArg(lean_object* v_bs_4103_, lean_object* v_k_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_){
_start:
{
size_t v_sz_4110_; size_t v___x_4111_; lean_object* v___x_4112_; lean_object* v___y_4113_; uint8_t v___y_4114_; 
v_sz_4110_ = lean_array_size(v_bs_4103_);
v___x_4111_ = ((size_t)0ULL);
v___x_4112_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__2(v_sz_4110_, v___x_4111_, v_bs_4103_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3___redArg(v___x_4112_, v_k_4104_, v___y_4105_, v___y_4106_, v___y_4107_, v___y_4108_);
v___y_4113_ = _res.v0;
v___y_4114_ = _res.v1;
}
lean_dec_ref(v___x_4112_);
struct lean_results_1 _res = {v___y_4113_, v___y_4114_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2___redArg___boxed(lean_object* v_bs_4115_, lean_object* v_k_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_){
_start:
{
lean_object* v_res_4122_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2___redArg(v_bs_4115_, v_k_4116_, v___y_4117_, v___y_4118_, v___y_4119_, v___y_4120_);
v_res_4122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4122_, 0, _res.v0);
}
lean_dec(v___y_4120_);
lean_dec_ref(v___y_4119_);
lean_dec(v___y_4118_);
lean_dec_ref(v___y_4117_);
return v_res_4122_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__1(lean_object* v_xs1_4123_, lean_object* v___x_4124_, lean_object* v___x_4125_, lean_object* v_numParams_4126_, lean_object* v___x_4127_, lean_object* v___x_4128_, lean_object* v_ctors_4129_, lean_object* v_ctorArgs_4130_, lean_object* v_tail_4131_, lean_object* v_casesOnName_4132_, lean_object* v___x_4133_, lean_object* v_xs2_4134_, lean_object* v_x_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_, lean_object* v___y_4139_){
_start:
{
lean_object* v___x_4141_; lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; uint8_t v___x_4153_; uint8_t v___x_4154_; uint8_t v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___f_4159_; 
lean_inc_ref_n(v_xs1_4123_, 3);
v___x_4141_ = l_Array_append___redArg(v_xs1_4123_, v_xs2_4134_);
lean_inc_ref(v___x_4124_);
v___x_4142_ = lean_array_push(v___x_4141_, v___x_4124_);
lean_inc(v_numParams_4126_);
v___x_4143_ = l_Array_toSubarray___redArg(v_xs1_4123_, v___x_4125_, v_numParams_4126_);
v___x_4144_ = l_Subarray_copy___redArg(v___x_4143_);
v___x_4145_ = lean_array_get_size(v_xs1_4123_);
v___x_4146_ = l_Array_toSubarray___redArg(v_xs1_4123_, v_numParams_4126_, v___x_4145_);
v___x_4147_ = l_Subarray_copy___redArg(v___x_4146_);
v___x_4148_ = lean_mk_empty_array_with_capacity(v___x_4127_);
lean_inc_ref(v___x_4148_);
v___x_4149_ = lean_array_push(v___x_4148_, v___x_4124_);
lean_inc_ref(v___x_4149_);
v___x_4150_ = l_Array_append___redArg(v___x_4149_, v_xs1_4123_);
lean_inc_ref(v___x_4150_);
v___x_4151_ = l_Array_append___redArg(v___x_4150_, v_xs1_4123_);
lean_inc_ref(v___x_4128_);
v___x_4152_ = l_Lean_mkAppN(v___x_4128_, v___x_4151_);
lean_dec_ref(v___x_4151_);
v___x_4153_ = 0;
v___x_4154_ = 1;
v___x_4155_ = 1;
v___x_4156_ = lean_box(v___x_4153_);
v___x_4157_ = lean_box(v___x_4154_);
v___x_4158_ = lean_box(v___x_4155_);
v___f_4159_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__0___boxed), 22, 17);
lean_closure_set(v___f_4159_, 0, v___x_4147_);
lean_closure_set(v___f_4159_, 1, v___x_4152_);
lean_closure_set(v___f_4159_, 2, v___x_4156_);
lean_closure_set(v___f_4159_, 3, v___x_4157_);
lean_closure_set(v___f_4159_, 4, v___x_4158_);
lean_closure_set(v___f_4159_, 5, v_ctors_4129_);
lean_closure_set(v___f_4159_, 6, v_ctorArgs_4130_);
lean_closure_set(v___f_4159_, 7, v___x_4149_);
lean_closure_set(v___f_4159_, 8, v___x_4144_);
lean_closure_set(v___f_4159_, 9, v_tail_4131_);
lean_closure_set(v___f_4159_, 10, v_casesOnName_4132_);
lean_closure_set(v___f_4159_, 11, v___x_4133_);
lean_closure_set(v___f_4159_, 12, v___x_4148_);
lean_closure_set(v___f_4159_, 13, v___x_4150_);
lean_closure_set(v___f_4159_, 14, v_xs2_4134_);
lean_closure_set(v___f_4159_, 15, v___x_4128_);
lean_closure_set(v___f_4159_, 16, v_xs1_4123_);
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2___redArg(v___x_4142_, v___f_4159_, v___y_4136_, v___y_4137_, v___y_4138_, v___y_4139_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__1___boxed(lean_object** _args){
lean_object* v_xs1_4162_ = _args[0];
lean_object* v___x_4163_ = _args[1];
lean_object* v___x_4164_ = _args[2];
lean_object* v_numParams_4165_ = _args[3];
lean_object* v___x_4166_ = _args[4];
lean_object* v___x_4167_ = _args[5];
lean_object* v_ctors_4168_ = _args[6];
lean_object* v_ctorArgs_4169_ = _args[7];
lean_object* v_tail_4170_ = _args[8];
lean_object* v_casesOnName_4171_ = _args[9];
lean_object* v___x_4172_ = _args[10];
lean_object* v_xs2_4173_ = _args[11];
lean_object* v_x_4174_ = _args[12];
lean_object* v___y_4175_ = _args[13];
lean_object* v___y_4176_ = _args[14];
lean_object* v___y_4177_ = _args[15];
lean_object* v___y_4178_ = _args[16];
lean_object* v___y_4179_ = _args[17];
_start:
{
lean_object* v_res_4180_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__1(v_xs1_4162_, v___x_4163_, v___x_4164_, v_numParams_4165_, v___x_4166_, v___x_4167_, v_ctors_4168_, v_ctorArgs_4169_, v_tail_4170_, v_casesOnName_4171_, v___x_4172_, v_xs2_4173_, v_x_4174_, v___y_4175_, v___y_4176_, v___y_4177_, v___y_4178_);
v_res_4180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4180_, 0, _res.v0);
}
lean_dec(v___y_4178_);
lean_dec_ref(v___y_4177_);
lean_dec(v___y_4176_);
lean_dec_ref(v___y_4175_);
lean_dec_ref(v_x_4174_);
lean_dec(v___x_4166_);
return v_res_4180_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__2(lean_object* v___x_4181_, lean_object* v___x_4182_, lean_object* v_numParams_4183_, lean_object* v___x_4184_, lean_object* v___x_4185_, lean_object* v_ctors_4186_, lean_object* v_ctorArgs_4187_, lean_object* v_tail_4188_, lean_object* v_casesOnName_4189_, lean_object* v___x_4190_, lean_object* v___x_4191_, lean_object* v_xs1_4192_, lean_object* v_t_4193_, lean_object* v___y_4194_, lean_object* v___y_4195_, lean_object* v___y_4196_, lean_object* v___y_4197_){
_start:
{
lean_object* v___f_4199_; uint8_t v___x_4200_; 
v___f_4199_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__1___boxed), 18, 11);
lean_closure_set(v___f_4199_, 0, v_xs1_4192_);
lean_closure_set(v___f_4199_, 1, v___x_4181_);
lean_closure_set(v___f_4199_, 2, v___x_4182_);
lean_closure_set(v___f_4199_, 3, v_numParams_4183_);
lean_closure_set(v___f_4199_, 4, v___x_4184_);
lean_closure_set(v___f_4199_, 5, v___x_4185_);
lean_closure_set(v___f_4199_, 6, v_ctors_4186_);
lean_closure_set(v___f_4199_, 7, v_ctorArgs_4187_);
lean_closure_set(v___f_4199_, 8, v_tail_4188_);
lean_closure_set(v___f_4199_, 9, v_casesOnName_4189_);
lean_closure_set(v___f_4199_, 10, v___x_4190_);
v___x_4200_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_t_4193_, v___x_4191_, v___f_4199_, v___x_4200_, v___x_4200_, v___y_4194_, v___y_4195_, v___y_4196_, v___y_4197_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__2___boxed(lean_object** _args){
lean_object* v___x_4203_ = _args[0];
lean_object* v___x_4204_ = _args[1];
lean_object* v_numParams_4205_ = _args[2];
lean_object* v___x_4206_ = _args[3];
lean_object* v___x_4207_ = _args[4];
lean_object* v_ctors_4208_ = _args[5];
lean_object* v_ctorArgs_4209_ = _args[6];
lean_object* v_tail_4210_ = _args[7];
lean_object* v_casesOnName_4211_ = _args[8];
lean_object* v___x_4212_ = _args[9];
lean_object* v___x_4213_ = _args[10];
lean_object* v_xs1_4214_ = _args[11];
lean_object* v_t_4215_ = _args[12];
lean_object* v___y_4216_ = _args[13];
lean_object* v___y_4217_ = _args[14];
lean_object* v___y_4218_ = _args[15];
lean_object* v___y_4219_ = _args[16];
lean_object* v___y_4220_ = _args[17];
_start:
{
lean_object* v_res_4221_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__2(v___x_4203_, v___x_4204_, v_numParams_4205_, v___x_4206_, v___x_4207_, v_ctors_4208_, v_ctorArgs_4209_, v_tail_4210_, v_casesOnName_4211_, v___x_4212_, v___x_4213_, v_xs1_4214_, v_t_4215_, v___y_4216_, v___y_4217_, v___y_4218_, v___y_4219_);
v_res_4221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4221_, 0, _res.v0);
}
lean_dec(v___y_4219_);
lean_dec_ref(v___y_4218_);
lean_dec(v___y_4217_);
lean_dec_ref(v___y_4216_);
return v_res_4221_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__3(lean_object* v___x_4222_, lean_object* v_numParams_4223_, lean_object* v_numIndices_4224_, lean_object* v___x_4225_, lean_object* v___x_4226_, lean_object* v_ctors_4227_, lean_object* v_ctorArgs_4228_, lean_object* v_tail_4229_, lean_object* v_casesOnName_4230_, lean_object* v___x_4231_, lean_object* v_xs_4232_, lean_object* v_t_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_, lean_object* v___y_4237_){
_start:
{
lean_object* v___x_4239_; lean_object* v___x_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___f_4244_; uint8_t v___x_4245_; 
v___x_4239_ = lean_unsigned_to_nat(0u);
v___x_4240_ = lean_array_get_borrowed(v___x_4222_, v_xs_4232_, v___x_4239_);
v___x_4241_ = lean_nat_add(v_numParams_4223_, v_numIndices_4224_);
v___x_4242_ = lean_nat_add(v___x_4241_, v___x_4225_);
lean_dec(v___x_4241_);
v___x_4243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4243_, 0, v___x_4242_);
lean_inc_ref(v___x_4243_);
lean_inc(v___x_4240_);
v___f_4244_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__2___boxed), 18, 11);
lean_closure_set(v___f_4244_, 0, v___x_4240_);
lean_closure_set(v___f_4244_, 1, v___x_4239_);
lean_closure_set(v___f_4244_, 2, v_numParams_4223_);
lean_closure_set(v___f_4244_, 3, v___x_4225_);
lean_closure_set(v___f_4244_, 4, v___x_4226_);
lean_closure_set(v___f_4244_, 5, v_ctors_4227_);
lean_closure_set(v___f_4244_, 6, v_ctorArgs_4228_);
lean_closure_set(v___f_4244_, 7, v_tail_4229_);
lean_closure_set(v___f_4244_, 8, v_casesOnName_4230_);
lean_closure_set(v___f_4244_, 9, v___x_4231_);
lean_closure_set(v___f_4244_, 10, v___x_4243_);
v___x_4245_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_t_4233_, v___x_4243_, v___f_4244_, v___x_4245_, v___x_4245_, v___y_4234_, v___y_4235_, v___y_4236_, v___y_4237_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__3___boxed(lean_object** _args){
lean_object* v___x_4248_ = _args[0];
lean_object* v_numParams_4249_ = _args[1];
lean_object* v_numIndices_4250_ = _args[2];
lean_object* v___x_4251_ = _args[3];
lean_object* v___x_4252_ = _args[4];
lean_object* v_ctors_4253_ = _args[5];
lean_object* v_ctorArgs_4254_ = _args[6];
lean_object* v_tail_4255_ = _args[7];
lean_object* v_casesOnName_4256_ = _args[8];
lean_object* v___x_4257_ = _args[9];
lean_object* v_xs_4258_ = _args[10];
lean_object* v_t_4259_ = _args[11];
lean_object* v___y_4260_ = _args[12];
lean_object* v___y_4261_ = _args[13];
lean_object* v___y_4262_ = _args[14];
lean_object* v___y_4263_ = _args[15];
lean_object* v___y_4264_ = _args[16];
_start:
{
lean_object* v_res_4265_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__3(v___x_4248_, v_numParams_4249_, v_numIndices_4250_, v___x_4251_, v___x_4252_, v_ctors_4253_, v_ctorArgs_4254_, v_tail_4255_, v_casesOnName_4256_, v___x_4257_, v_xs_4258_, v_t_4259_, v___y_4260_, v___y_4261_, v___y_4262_, v___y_4263_);
v_res_4265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4265_, 0, _res.v0);
}
lean_dec(v___y_4263_);
lean_dec_ref(v___y_4262_);
lean_dec(v___y_4261_);
lean_dec_ref(v___y_4260_);
lean_dec_ref(v_xs_4258_);
lean_dec(v_numIndices_4250_);
lean_dec_ref(v___x_4248_);
return v_res_4265_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__2(void){
_start:
{
lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; 
v___x_4269_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1));
v___x_4270_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope___lam__0___closed__1));
v___x_4271_ = l_Lean_Name_append(v___x_4270_, v___x_4269_);
return v___x_4271_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__4(void){
_start:
{
lean_object* v___x_4273_; lean_object* v___x_4274_; 
v___x_4273_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__3));
v___x_4274_ = l_Lean_stringToMessageData(v___x_4273_);
return v___x_4274_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__6(void){
_start:
{
lean_object* v___x_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; 
v___x_4276_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__4));
v___x_4277_ = lean_unsigned_to_nat(58u);
v___x_4278_ = lean_unsigned_to_nat(217u);
v___x_4279_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__5));
v___x_4280_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__2));
v___x_4281_ = l_mkPanicMessageWithDecl(v___x_4280_, v___x_4279_, v___x_4278_, v___x_4277_, v___x_4276_);
return v___x_4281_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp(lean_object* v_info_4282_, lean_object* v_ctorArgs_4283_, lean_object* v_a_4284_, lean_object* v_a_4285_, lean_object* v_a_4286_, lean_object* v_a_4287_){
_start:
{
lean_object* v_toConstantVal_4289_; lean_object* v_numParams_4290_; lean_object* v_numIndices_4291_; lean_object* v_ctors_4292_; lean_object* v_name_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v_declName_4296_; lean_object* v_noConfusionTypeName_4297_; lean_object* v_casesOnName_4298_; lean_object* v___y_4299_; uint8_t v___y_4300_; 
v_toConstantVal_4289_ = lean_ctor_get(v_info_4282_, 0);
lean_inc_ref(v_toConstantVal_4289_);
v_numParams_4290_ = lean_ctor_get(v_info_4282_, 1);
lean_inc(v_numParams_4290_);
v_numIndices_4291_ = lean_ctor_get(v_info_4282_, 2);
lean_inc(v_numIndices_4291_);
v_ctors_4292_ = lean_ctor_get(v_info_4282_, 4);
lean_inc(v_ctors_4292_);
lean_dec_ref(v_info_4282_);
v_name_4293_ = lean_ctor_get(v_toConstantVal_4289_, 0);
lean_inc_n(v_name_4293_, 3);
lean_dec_ref(v_toConstantVal_4289_);
v___x_4294_ = l_Lean_instInhabitedExpr;
v___x_4295_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__0));
v_declName_4296_ = l_Lean_Name_str___override(v_name_4293_, v___x_4295_);
v_noConfusionTypeName_4297_ = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionTypeName(v_name_4293_);
v_casesOnName_4298_ = l_Lean_mkCasesOnName(v_name_4293_);
lean_inc(v_casesOnName_4298_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0(v_casesOnName_4298_, v_a_4284_, v_a_4285_, v_a_4286_, v_a_4287_);
v___y_4299_ = _res.v0;
v___y_4300_ = _res.v1;
}
if (v___y_4300_ == 0)
{
lean_object* v_levelParams_4301_; lean_object* v___x_4303_; uint8_t v_isShared_4304_; uint8_t v_isSharedCheck_4446_; 
v_levelParams_4301_ = lean_ctor_get(v___y_4299_, 1);
v_isSharedCheck_4446_ = !lean_is_exclusive(v___y_4299_);
if (v_isSharedCheck_4446_ == 0)
{
lean_object* v_unused_4447_; lean_object* v_unused_4448_; 
v_unused_4447_ = lean_ctor_get(v___y_4299_, 2);
lean_dec(v_unused_4447_);
v_unused_4448_ = lean_ctor_get(v___y_4299_, 0);
lean_dec(v_unused_4448_);
v___x_4303_ = v___y_4299_;
v_isShared_4304_ = v_isSharedCheck_4446_;
goto v_resetjp_4302_;
}
else
{
lean_inc(v_levelParams_4301_);
lean_dec(v___y_4299_);
v___x_4303_ = lean_box(0);
v_isShared_4304_ = v_isSharedCheck_4446_;
goto v_resetjp_4302_;
}
v_resetjp_4302_:
{
lean_object* v___x_4305_; lean_object* v___x_4306_; 
v___x_4305_ = lean_box(0);
lean_inc(v_levelParams_4301_);
v___x_4306_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__1(v_levelParams_4301_, v___x_4305_);
if (lean_obj_tag(v___x_4306_) == 1)
{
lean_object* v_tail_4307_; lean_object* v___y_4309_; lean_object* v___y_4310_; lean_object* v___y_4311_; lean_object* v___y_4312_; lean_object* v_toCold_4431_; lean_object* v_options_4432_; uint8_t v_hasTrace_4433_; 
v_tail_4307_ = lean_ctor_get(v___x_4306_, 1);
lean_inc(v_tail_4307_);
v_toCold_4431_ = lean_ctor_get(v_a_4286_, 0);
v_options_4432_ = lean_ctor_get(v_toCold_4431_, 2);
v_hasTrace_4433_ = lean_ctor_get_uint8(v_options_4432_, sizeof(void*)*1);
if (v_hasTrace_4433_ == 0)
{
v___y_4309_ = v_a_4284_;
v___y_4310_ = v_a_4285_;
v___y_4311_ = v_a_4286_;
v___y_4312_ = v_a_4287_;
goto v___jp_4308_;
}
else
{
lean_object* v_inheritedTraceOptions_4434_; lean_object* v___x_4435_; lean_object* v___x_4436_; uint8_t v___x_4437_; 
v_inheritedTraceOptions_4434_ = lean_ctor_get(v_toCold_4431_, 11);
v___x_4435_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1));
v___x_4436_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__2, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__2_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__2);
v___x_4437_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4434_, v_options_4432_, v___x_4436_);
if (v___x_4437_ == 0)
{
v___y_4309_ = v_a_4284_;
v___y_4310_ = v_a_4285_;
v___y_4311_ = v_a_4286_;
v___y_4312_ = v_a_4287_;
goto v___jp_4308_;
}
else
{
lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; lean_object* v___y_4441_; uint8_t v___y_4442_; 
v___x_4438_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__4, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__4_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__4);
lean_inc(v_declName_4296_);
v___x_4439_ = l_Lean_MessageData_ofName(v_declName_4296_);
v___x_4440_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4440_, 0, v___x_4438_);
lean_ctor_set(v___x_4440_, 1, v___x_4439_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0(v___x_4435_, v___x_4440_, v_a_4284_, v_a_4285_, v_a_4286_, v_a_4287_);
v___y_4441_ = _res.v0;
v___y_4442_ = _res.v1;
}
if (v___y_4442_ == 0)
{
lean_dec(v___y_4441_);
v___y_4309_ = v_a_4284_;
v___y_4310_ = v_a_4285_;
v___y_4311_ = v_a_4286_;
v___y_4312_ = v_a_4287_;
goto v___jp_4308_;
}
else
{
lean_dec_ref_known(v___x_4306_, 2);
lean_dec(v_tail_4307_);
lean_del_object(v___x_4303_);
lean_dec(v_levelParams_4301_);
lean_dec(v_casesOnName_4298_);
lean_dec(v_noConfusionTypeName_4297_);
lean_dec(v_declName_4296_);
lean_dec(v_ctors_4292_);
lean_dec(v_numIndices_4291_);
lean_dec(v_numParams_4290_);
lean_dec_ref(v_ctorArgs_4283_);
struct lean_results_1 _res = {v___y_4441_, v___y_4442_};
return _res;
}
}
}
v___jp_4308_:
{
lean_object* v___x_4313_; lean_object* v___x_4314_; 
lean_inc_ref(v___x_4306_);
v___x_4313_ = l_Lean_mkConst(v_noConfusionTypeName_4297_, v___x_4306_);
lean_inc_ref(v___x_4313_);
v___x_4314_ = lean_infer_type(v___x_4313_, v___y_4309_, v___y_4310_, v___y_4311_, v___y_4312_);
if (lean_ptr_tag(v___x_4314_) == 0)
{
lean_object* v_a_4315_; lean_object* v___x_4316_; lean_object* v___f_4317_; lean_object* v___x_4318_; uint8_t v___x_4319_; lean_object* v___y_4320_; uint8_t v___y_4321_; 
v_a_4315_ = lean_ctor_get(v___x_4314_, 0);
lean_inc(v_a_4315_);
lean_dec_ref_known(v___x_4314_, 1);
v___x_4316_ = lean_unsigned_to_nat(1u);
lean_inc(v_numIndices_4291_);
lean_inc(v_numParams_4290_);
v___f_4317_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___lam__3___boxed), 17, 10);
lean_closure_set(v___f_4317_, 0, v___x_4294_);
lean_closure_set(v___f_4317_, 1, v_numParams_4290_);
lean_closure_set(v___f_4317_, 2, v_numIndices_4291_);
lean_closure_set(v___f_4317_, 3, v___x_4316_);
lean_closure_set(v___f_4317_, 4, v___x_4313_);
lean_closure_set(v___f_4317_, 5, v_ctors_4292_);
lean_closure_set(v___f_4317_, 6, v_ctorArgs_4283_);
lean_closure_set(v___f_4317_, 7, v_tail_4307_);
lean_closure_set(v___f_4317_, 8, v_casesOnName_4298_);
lean_closure_set(v___f_4317_, 9, v___x_4306_);
v___x_4318_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__1));
v___x_4319_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_a_4315_, v___x_4318_, v___f_4317_, v___x_4319_, v___x_4319_, v___y_4309_, v___y_4310_, v___y_4311_, v___y_4312_);
v___y_4320_ = _res.v0;
v___y_4321_ = _res.v1;
}
if (v___y_4321_ == 0)
{
lean_object* v___x_4322_; 
lean_inc(v___y_4320_);
v___x_4322_ = lean_infer_type(v___y_4320_, v___y_4309_, v___y_4310_, v___y_4311_, v___y_4312_);
if (lean_ptr_tag(v___x_4322_) == 0)
{
lean_object* v_a_4323_; lean_object* v___x_4325_; uint8_t v_isShared_4326_; uint8_t v_isSharedCheck_4425_; 
v_a_4323_ = lean_ctor_get(v___x_4322_, 0);
v_isSharedCheck_4425_ = !lean_is_exclusive(v___x_4322_);
if (v_isSharedCheck_4425_ == 0)
{
v___x_4325_ = v___x_4322_;
v_isShared_4326_ = v_isSharedCheck_4425_;
goto v_resetjp_4324_;
}
else
{
lean_inc(v_a_4323_);
lean_dec(v___x_4322_);
v___x_4325_ = lean_box(0);
v_isShared_4326_ = v_isSharedCheck_4425_;
goto v_resetjp_4324_;
}
v_resetjp_4324_:
{
lean_object* v___x_4327_; lean_object* v___y_4328_; uint8_t v___y_4329_; lean_object* v___x_4331_; 
v___x_4327_ = lean_box(1);
lean_inc(v_declName_4296_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5___redArg(v_declName_4296_, v_levelParams_4301_, v_a_4323_, v___y_4320_, v___x_4327_, v___y_4312_);
v___y_4328_ = _res.v0;
v___y_4329_ = _res.v1;
}
if (v_isShared_4326_ == 0)
{
lean_ctor_set_tag(v___x_4325_, 1);
lean_ctor_set(v___x_4325_, 0, v___y_4328_);
v___x_4331_ = v___x_4325_;
goto v_reusejp_4330_;
}
else
{
lean_object* v_reuseFailAlloc_4424_; 
v_reuseFailAlloc_4424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4424_, 0, v___y_4328_);
v___x_4331_ = v_reuseFailAlloc_4424_;
goto v_reusejp_4330_;
}
v_reusejp_4330_:
{
lean_object* v___y_4332_; uint8_t v___y_4333_; 
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_4331_, v___x_4319_, v___y_4311_, v___y_4312_);
v___y_4332_ = _res.v0;
v___y_4333_ = _res.v1;
}
if (v___y_4333_ == 0)
{
lean_object* v___y_4334_; uint8_t v___y_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v___x_4338_; lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; lean_object* v_env_4350_; lean_object* v_nextMacroScope_4351_; lean_object* v_ngen_4352_; lean_object* v_auxDeclNGen_4353_; lean_object* v_traceState_4354_; lean_object* v_recordedDeps_4355_; lean_object* v_messages_4356_; lean_object* v_infoState_4357_; lean_object* v_snapshotTasks_4358_; lean_object* v___x_4360_; uint8_t v_isShared_4361_; uint8_t v_isSharedCheck_4422_; 
lean_dec(v___y_4332_);
lean_inc(v_declName_4296_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8(v_declName_4296_, v___y_4309_, v___y_4310_, v___y_4311_, v___y_4312_);
v___y_4334_ = _res.v0;
v___y_4335_ = _res.v1;
}
lean_dec(v___y_4334_);
v___x_4336_ = lean_unsigned_to_nat(3u);
v___x_4337_ = lean_nat_add(v_numParams_4290_, v_numIndices_4291_);
v___x_4338_ = lean_nat_add(v___x_4337_, v___x_4316_);
lean_dec(v___x_4337_);
v___x_4339_ = lean_nat_mul(v___x_4336_, v___x_4338_);
lean_dec(v___x_4338_);
v___x_4340_ = lean_nat_add(v___x_4316_, v___x_4339_);
lean_dec(v___x_4339_);
v___x_4341_ = lean_nat_add(v___x_4316_, v_numParams_4290_);
v___x_4342_ = lean_nat_add(v___x_4341_, v_numIndices_4291_);
lean_dec(v___x_4341_);
v___x_4343_ = lean_unsigned_to_nat(2u);
v___x_4344_ = lean_nat_mul(v___x_4343_, v_numParams_4290_);
lean_dec(v_numParams_4290_);
v___x_4345_ = lean_nat_add(v___x_4316_, v___x_4344_);
lean_dec(v___x_4344_);
v___x_4346_ = lean_nat_mul(v___x_4343_, v_numIndices_4291_);
lean_dec(v_numIndices_4291_);
v___x_4347_ = lean_nat_add(v___x_4345_, v___x_4346_);
lean_dec(v___x_4346_);
lean_dec(v___x_4345_);
v___x_4348_ = lean_nat_add(v___x_4347_, v___x_4316_);
lean_dec(v___x_4347_);
v___x_4349_ = lean_st_ref_take(v___y_4312_);
v_env_4350_ = lean_ctor_get(v___x_4349_, 0);
v_nextMacroScope_4351_ = lean_ctor_get(v___x_4349_, 1);
v_ngen_4352_ = lean_ctor_get(v___x_4349_, 2);
v_auxDeclNGen_4353_ = lean_ctor_get(v___x_4349_, 3);
v_traceState_4354_ = lean_ctor_get(v___x_4349_, 4);
v_recordedDeps_4355_ = lean_ctor_get(v___x_4349_, 6);
v_messages_4356_ = lean_ctor_get(v___x_4349_, 7);
v_infoState_4357_ = lean_ctor_get(v___x_4349_, 8);
v_snapshotTasks_4358_ = lean_ctor_get(v___x_4349_, 9);
v_isSharedCheck_4422_ = !lean_is_exclusive(v___x_4349_);
if (v_isSharedCheck_4422_ == 0)
{
lean_object* v_unused_4423_; 
v_unused_4423_ = lean_ctor_get(v___x_4349_, 5);
lean_dec(v_unused_4423_);
v___x_4360_ = v___x_4349_;
v_isShared_4361_ = v_isSharedCheck_4422_;
goto v_resetjp_4359_;
}
else
{
lean_inc(v_snapshotTasks_4358_);
lean_inc(v_infoState_4357_);
lean_inc(v_messages_4356_);
lean_inc(v_recordedDeps_4355_);
lean_inc(v_traceState_4354_);
lean_inc(v_auxDeclNGen_4353_);
lean_inc(v_ngen_4352_);
lean_inc(v_nextMacroScope_4351_);
lean_inc(v_env_4350_);
lean_dec(v___x_4349_);
v___x_4360_ = lean_box(0);
v_isShared_4361_ = v_isSharedCheck_4422_;
goto v_resetjp_4359_;
}
v_resetjp_4359_:
{
lean_object* v___x_4363_; 
if (v_isShared_4304_ == 0)
{
lean_ctor_set(v___x_4303_, 2, v___x_4348_);
lean_ctor_set(v___x_4303_, 1, v___x_4342_);
lean_ctor_set(v___x_4303_, 0, v___x_4340_);
v___x_4363_ = v___x_4303_;
goto v_reusejp_4362_;
}
else
{
lean_object* v_reuseFailAlloc_4421_; 
v_reuseFailAlloc_4421_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4421_, 0, v___x_4340_);
lean_ctor_set(v_reuseFailAlloc_4421_, 1, v___x_4342_);
lean_ctor_set(v_reuseFailAlloc_4421_, 2, v___x_4348_);
v___x_4363_ = v_reuseFailAlloc_4421_;
goto v_reusejp_4362_;
}
v_reusejp_4362_:
{
lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4367_; 
lean_inc(v_declName_4296_);
v___x_4364_ = l_Lean_markNoConfusion(v_env_4350_, v_declName_4296_, v___x_4363_);
v___x_4365_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1);
if (v_isShared_4361_ == 0)
{
lean_ctor_set(v___x_4360_, 5, v___x_4365_);
lean_ctor_set(v___x_4360_, 0, v___x_4364_);
v___x_4367_ = v___x_4360_;
goto v_reusejp_4366_;
}
else
{
lean_object* v_reuseFailAlloc_4420_; 
v_reuseFailAlloc_4420_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4420_, 0, v___x_4364_);
lean_ctor_set(v_reuseFailAlloc_4420_, 1, v_nextMacroScope_4351_);
lean_ctor_set(v_reuseFailAlloc_4420_, 2, v_ngen_4352_);
lean_ctor_set(v_reuseFailAlloc_4420_, 3, v_auxDeclNGen_4353_);
lean_ctor_set(v_reuseFailAlloc_4420_, 4, v_traceState_4354_);
lean_ctor_set(v_reuseFailAlloc_4420_, 5, v___x_4365_);
lean_ctor_set(v_reuseFailAlloc_4420_, 6, v_recordedDeps_4355_);
lean_ctor_set(v_reuseFailAlloc_4420_, 7, v_messages_4356_);
lean_ctor_set(v_reuseFailAlloc_4420_, 8, v_infoState_4357_);
lean_ctor_set(v_reuseFailAlloc_4420_, 9, v_snapshotTasks_4358_);
v___x_4367_ = v_reuseFailAlloc_4420_;
goto v_reusejp_4366_;
}
v_reusejp_4366_:
{
lean_object* v___x_4368_; lean_object* v___x_4369_; lean_object* v_mctx_4370_; lean_object* v_zetaDeltaFVarIds_4371_; lean_object* v_postponed_4372_; lean_object* v_diag_4373_; lean_object* v___x_4375_; uint8_t v_isShared_4376_; uint8_t v_isSharedCheck_4418_; 
v___x_4368_ = lean_st_ref_put(v___y_4312_, v___x_4367_);
v___x_4369_ = lean_st_ref_take(v___y_4310_);
v_mctx_4370_ = lean_ctor_get(v___x_4369_, 0);
v_zetaDeltaFVarIds_4371_ = lean_ctor_get(v___x_4369_, 2);
v_postponed_4372_ = lean_ctor_get(v___x_4369_, 3);
v_diag_4373_ = lean_ctor_get(v___x_4369_, 4);
v_isSharedCheck_4418_ = !lean_is_exclusive(v___x_4369_);
if (v_isSharedCheck_4418_ == 0)
{
lean_object* v_unused_4419_; 
v_unused_4419_ = lean_ctor_get(v___x_4369_, 1);
lean_dec(v_unused_4419_);
v___x_4375_ = v___x_4369_;
v_isShared_4376_ = v_isSharedCheck_4418_;
goto v_resetjp_4374_;
}
else
{
lean_inc(v_diag_4373_);
lean_inc(v_postponed_4372_);
lean_inc(v_zetaDeltaFVarIds_4371_);
lean_inc(v_mctx_4370_);
lean_dec(v___x_4369_);
v___x_4375_ = lean_box(0);
v_isShared_4376_ = v_isSharedCheck_4418_;
goto v_resetjp_4374_;
}
v_resetjp_4374_:
{
lean_object* v___x_4377_; lean_object* v___x_4379_; 
v___x_4377_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6);
if (v_isShared_4376_ == 0)
{
lean_ctor_set(v___x_4375_, 1, v___x_4377_);
v___x_4379_ = v___x_4375_;
goto v_reusejp_4378_;
}
else
{
lean_object* v_reuseFailAlloc_4417_; 
v_reuseFailAlloc_4417_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4417_, 0, v_mctx_4370_);
lean_ctor_set(v_reuseFailAlloc_4417_, 1, v___x_4377_);
lean_ctor_set(v_reuseFailAlloc_4417_, 2, v_zetaDeltaFVarIds_4371_);
lean_ctor_set(v_reuseFailAlloc_4417_, 3, v_postponed_4372_);
lean_ctor_set(v_reuseFailAlloc_4417_, 4, v_diag_4373_);
v___x_4379_ = v_reuseFailAlloc_4417_;
goto v_reusejp_4378_;
}
v_reusejp_4378_:
{
lean_object* v___x_4380_; lean_object* v___x_4381_; lean_object* v_env_4382_; lean_object* v_nextMacroScope_4383_; lean_object* v_ngen_4384_; lean_object* v_auxDeclNGen_4385_; lean_object* v_traceState_4386_; lean_object* v_recordedDeps_4387_; lean_object* v_messages_4388_; lean_object* v_infoState_4389_; lean_object* v_snapshotTasks_4390_; lean_object* v___x_4392_; uint8_t v_isShared_4393_; uint8_t v_isSharedCheck_4415_; 
v___x_4380_ = lean_st_ref_put(v___y_4310_, v___x_4379_);
v___x_4381_ = lean_st_ref_take(v___y_4312_);
v_env_4382_ = lean_ctor_get(v___x_4381_, 0);
v_nextMacroScope_4383_ = lean_ctor_get(v___x_4381_, 1);
v_ngen_4384_ = lean_ctor_get(v___x_4381_, 2);
v_auxDeclNGen_4385_ = lean_ctor_get(v___x_4381_, 3);
v_traceState_4386_ = lean_ctor_get(v___x_4381_, 4);
v_recordedDeps_4387_ = lean_ctor_get(v___x_4381_, 6);
v_messages_4388_ = lean_ctor_get(v___x_4381_, 7);
v_infoState_4389_ = lean_ctor_get(v___x_4381_, 8);
v_snapshotTasks_4390_ = lean_ctor_get(v___x_4381_, 9);
v_isSharedCheck_4415_ = !lean_is_exclusive(v___x_4381_);
if (v_isSharedCheck_4415_ == 0)
{
lean_object* v_unused_4416_; 
v_unused_4416_ = lean_ctor_get(v___x_4381_, 5);
lean_dec(v_unused_4416_);
v___x_4392_ = v___x_4381_;
v_isShared_4393_ = v_isSharedCheck_4415_;
goto v_resetjp_4391_;
}
else
{
lean_inc(v_snapshotTasks_4390_);
lean_inc(v_infoState_4389_);
lean_inc(v_messages_4388_);
lean_inc(v_recordedDeps_4387_);
lean_inc(v_traceState_4386_);
lean_inc(v_auxDeclNGen_4385_);
lean_inc(v_ngen_4384_);
lean_inc(v_nextMacroScope_4383_);
lean_inc(v_env_4382_);
lean_dec(v___x_4381_);
v___x_4392_ = lean_box(0);
v_isShared_4393_ = v_isSharedCheck_4415_;
goto v_resetjp_4391_;
}
v_resetjp_4391_:
{
lean_object* v___x_4394_; lean_object* v___x_4396_; 
v___x_4394_ = l_Lean_addProtected(v_env_4382_, v_declName_4296_);
if (v_isShared_4393_ == 0)
{
lean_ctor_set(v___x_4392_, 5, v___x_4365_);
lean_ctor_set(v___x_4392_, 0, v___x_4394_);
v___x_4396_ = v___x_4392_;
goto v_reusejp_4395_;
}
else
{
lean_object* v_reuseFailAlloc_4414_; 
v_reuseFailAlloc_4414_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4414_, 0, v___x_4394_);
lean_ctor_set(v_reuseFailAlloc_4414_, 1, v_nextMacroScope_4383_);
lean_ctor_set(v_reuseFailAlloc_4414_, 2, v_ngen_4384_);
lean_ctor_set(v_reuseFailAlloc_4414_, 3, v_auxDeclNGen_4385_);
lean_ctor_set(v_reuseFailAlloc_4414_, 4, v_traceState_4386_);
lean_ctor_set(v_reuseFailAlloc_4414_, 5, v___x_4365_);
lean_ctor_set(v_reuseFailAlloc_4414_, 6, v_recordedDeps_4387_);
lean_ctor_set(v_reuseFailAlloc_4414_, 7, v_messages_4388_);
lean_ctor_set(v_reuseFailAlloc_4414_, 8, v_infoState_4389_);
lean_ctor_set(v_reuseFailAlloc_4414_, 9, v_snapshotTasks_4390_);
v___x_4396_ = v_reuseFailAlloc_4414_;
goto v_reusejp_4395_;
}
v_reusejp_4395_:
{
lean_object* v___x_4397_; lean_object* v___x_4398_; lean_object* v_mctx_4399_; lean_object* v_zetaDeltaFVarIds_4400_; lean_object* v_postponed_4401_; lean_object* v_diag_4402_; lean_object* v___x_4404_; uint8_t v_isShared_4405_; uint8_t v_isSharedCheck_4412_; 
v___x_4397_ = lean_st_ref_put(v___y_4312_, v___x_4396_);
v___x_4398_ = lean_st_ref_take(v___y_4310_);
v_mctx_4399_ = lean_ctor_get(v___x_4398_, 0);
v_zetaDeltaFVarIds_4400_ = lean_ctor_get(v___x_4398_, 2);
v_postponed_4401_ = lean_ctor_get(v___x_4398_, 3);
v_diag_4402_ = lean_ctor_get(v___x_4398_, 4);
v_isSharedCheck_4412_ = !lean_is_exclusive(v___x_4398_);
if (v_isSharedCheck_4412_ == 0)
{
lean_object* v_unused_4413_; 
v_unused_4413_ = lean_ctor_get(v___x_4398_, 1);
lean_dec(v_unused_4413_);
v___x_4404_ = v___x_4398_;
v_isShared_4405_ = v_isSharedCheck_4412_;
goto v_resetjp_4403_;
}
else
{
lean_inc(v_diag_4402_);
lean_inc(v_postponed_4401_);
lean_inc(v_zetaDeltaFVarIds_4400_);
lean_inc(v_mctx_4399_);
lean_dec(v___x_4398_);
v___x_4404_ = lean_box(0);
v_isShared_4405_ = v_isSharedCheck_4412_;
goto v_resetjp_4403_;
}
v_resetjp_4403_:
{
lean_object* v___x_4406_; lean_object* v___x_4408_; 
v___x_4406_ = lean_box(0);
if (v_isShared_4405_ == 0)
{
lean_ctor_set(v___x_4404_, 1, v___x_4377_);
v___x_4408_ = v___x_4404_;
goto v_reusejp_4407_;
}
else
{
lean_object* v_reuseFailAlloc_4411_; 
v_reuseFailAlloc_4411_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4411_, 0, v_mctx_4399_);
lean_ctor_set(v_reuseFailAlloc_4411_, 1, v___x_4377_);
lean_ctor_set(v_reuseFailAlloc_4411_, 2, v_zetaDeltaFVarIds_4400_);
lean_ctor_set(v_reuseFailAlloc_4411_, 3, v_postponed_4401_);
lean_ctor_set(v_reuseFailAlloc_4411_, 4, v_diag_4402_);
v___x_4408_ = v_reuseFailAlloc_4411_;
goto v_reusejp_4407_;
}
v_reusejp_4407_:
{
lean_object* v___x_4409_; uint8_t v_tag_4410_; 
v___x_4409_ = lean_st_ref_put(v___y_4310_, v___x_4408_);
v_tag_4410_ = 0;
struct lean_results_1 _res = {v___x_4406_, v_tag_4410_};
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
else
{
lean_del_object(v___x_4303_);
lean_dec(v_declName_4296_);
lean_dec(v_numIndices_4291_);
lean_dec(v_numParams_4290_);
struct lean_results_1 _res = {v___y_4332_, v___y_4333_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4426_; uint8_t v_tag_4427_; 
lean_dec(v___y_4320_);
lean_del_object(v___x_4303_);
lean_dec(v_levelParams_4301_);
lean_dec(v_declName_4296_);
lean_dec(v_numIndices_4291_);
lean_dec(v_numParams_4290_);
v_a_4426_ = lean_ctor_get(v___x_4322_, 0);
lean_inc(v_a_4426_);
lean_dec_ref_known(v___x_4322_, 1);
v_tag_4427_ = 1;
struct lean_results_1 _res = {v_a_4426_, v_tag_4427_};
return _res;
}
}
else
{
uint8_t v_tag_4428_; 
lean_del_object(v___x_4303_);
lean_dec(v_levelParams_4301_);
lean_dec(v_declName_4296_);
lean_dec(v_numIndices_4291_);
lean_dec(v_numParams_4290_);
v_tag_4428_ = 1;
struct lean_results_1 _res = {v___y_4320_, v_tag_4428_};
return _res;
}
}
else
{
lean_object* v_a_4429_; uint8_t v_tag_4430_; 
lean_dec_ref(v___x_4313_);
lean_dec_ref_known(v___x_4306_, 2);
lean_dec(v_tail_4307_);
lean_del_object(v___x_4303_);
lean_dec(v_levelParams_4301_);
lean_dec(v_casesOnName_4298_);
lean_dec(v_declName_4296_);
lean_dec(v_ctors_4292_);
lean_dec(v_numIndices_4291_);
lean_dec(v_numParams_4290_);
lean_dec_ref(v_ctorArgs_4283_);
v_a_4429_ = lean_ctor_get(v___x_4314_, 0);
lean_inc(v_a_4429_);
lean_dec_ref_known(v___x_4314_, 1);
v_tag_4430_ = 1;
struct lean_results_1 _res = {v_a_4429_, v_tag_4430_};
return _res;
}
}
}
else
{
lean_object* v___x_4443_; 
lean_dec(v___x_4306_);
lean_del_object(v___x_4303_);
lean_dec(v_levelParams_4301_);
lean_dec(v_casesOnName_4298_);
lean_dec(v_noConfusionTypeName_4297_);
lean_dec(v_declName_4296_);
lean_dec(v_ctors_4292_);
lean_dec(v_numIndices_4291_);
lean_dec(v_numParams_4290_);
lean_dec_ref(v_ctorArgs_4283_);
v___x_4443_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__6, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__6_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__6);
return l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9(v___x_4443_, v_a_4284_, v_a_4285_, v_a_4286_, v_a_4287_);
}
}
}
else
{
uint8_t v_tag_4449_; 
lean_dec(v_casesOnName_4298_);
lean_dec(v_noConfusionTypeName_4297_);
lean_dec(v_declName_4296_);
lean_dec(v_ctors_4292_);
lean_dec(v_numIndices_4291_);
lean_dec(v_numParams_4290_);
lean_dec_ref(v_ctorArgs_4283_);
v_tag_4449_ = 1;
struct lean_results_1 _res = {v___y_4299_, v_tag_4449_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___boxed(lean_object* v_info_4450_, lean_object* v_ctorArgs_4451_, lean_object* v_a_4452_, lean_object* v_a_4453_, lean_object* v_a_4454_, lean_object* v_a_4455_, lean_object* v_a_4456_){
_start:
{
lean_object* v_res_4457_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp(v_info_4450_, v_ctorArgs_4451_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v_res_4457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4457_, 0, _res.v0);
}
lean_dec(v_a_4455_);
lean_dec_ref(v_a_4454_);
lean_dec(v_a_4453_);
lean_dec_ref(v_a_4452_);
return v_res_4457_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1(lean_object* v_ctorArgs_4458_, lean_object* v___x_4459_, lean_object* v___x_4460_, lean_object* v_tail_4461_, lean_object* v_as_4462_, size_t v_sz_4463_, size_t v_i_4464_, lean_object* v_bs_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg(v_ctorArgs_4458_, v___x_4459_, v___x_4460_, v_tail_4461_, v_sz_4463_, v_i_4464_, v_bs_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___boxed(lean_object* v_ctorArgs_4473_, lean_object* v___x_4474_, lean_object* v___x_4475_, lean_object* v_tail_4476_, lean_object* v_as_4477_, lean_object* v_sz_4478_, lean_object* v_i_4479_, lean_object* v_bs_4480_, lean_object* v___y_4481_, lean_object* v___y_4482_, lean_object* v___y_4483_, lean_object* v___y_4484_, lean_object* v___y_4485_){
_start:
{
size_t v_sz_boxed_4486_; size_t v_i_boxed_4487_; lean_object* v_res_4488_; 
v_sz_boxed_4486_ = lean_unbox_usize(v_sz_4478_);
lean_dec(v_sz_4478_);
v_i_boxed_4487_ = lean_unbox_usize(v_i_4479_);
lean_dec(v_i_4479_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1(v_ctorArgs_4473_, v___x_4474_, v___x_4475_, v_tail_4476_, v_as_4477_, v_sz_boxed_4486_, v_i_boxed_4487_, v_bs_4480_, v___y_4481_, v___y_4482_, v___y_4483_, v___y_4484_);
v_res_4488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4488_, 0, _res.v0);
}
lean_dec(v___y_4484_);
lean_dec_ref(v___y_4483_);
lean_dec(v___y_4482_);
lean_dec_ref(v___y_4481_);
lean_dec_ref(v_as_4477_);
return v_res_4488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3(lean_object* v_00_u03b1_4489_, lean_object* v_bs_4490_, lean_object* v_k_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_, lean_object* v___y_4494_, lean_object* v___y_4495_){
_start:
{
return l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3___redArg(v_bs_4490_, v_k_4491_, v___y_4492_, v___y_4493_, v___y_4494_, v___y_4495_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3___boxed(lean_object* v_00_u03b1_4499_, lean_object* v_bs_4500_, lean_object* v_k_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_, lean_object* v___y_4505_, lean_object* v___y_4506_){
_start:
{
lean_object* v_res_4507_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2_spec__3(v_00_u03b1_4499_, v_bs_4500_, v_k_4501_, v___y_4502_, v___y_4503_, v___y_4504_, v___y_4505_);
v_res_4507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4507_, 0, _res.v0);
}
lean_dec(v___y_4505_);
lean_dec_ref(v___y_4504_);
lean_dec(v___y_4503_);
lean_dec_ref(v___y_4502_);
lean_dec_ref(v_bs_4500_);
return v_res_4507_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2(lean_object* v_00_u03b1_4508_, lean_object* v_bs_4509_, lean_object* v_k_4510_, lean_object* v___y_4511_, lean_object* v___y_4512_, lean_object* v___y_4513_, lean_object* v___y_4514_){
_start:
{
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2___redArg(v_bs_4509_, v_k_4510_, v___y_4511_, v___y_4512_, v___y_4513_, v___y_4514_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2___boxed(lean_object* v_00_u03b1_4518_, lean_object* v_bs_4519_, lean_object* v_k_4520_, lean_object* v___y_4521_, lean_object* v___y_4522_, lean_object* v___y_4523_, lean_object* v___y_4524_, lean_object* v___y_4525_){
_start:
{
lean_object* v_res_4526_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2(v_00_u03b1_4518_, v_bs_4519_, v_k_4520_, v___y_4521_, v___y_4522_, v___y_4523_, v___y_4524_);
v_res_4526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4526_, 0, _res.v0);
}
lean_dec(v___y_4524_);
lean_dec_ref(v___y_4523_);
lean_dec(v___y_4522_);
lean_dec_ref(v___y_4521_);
return v_res_4526_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__2___closed__0(void){
_start:
{
lean_object* v___x_4527_; 
v___x_4527_ = l_Array_instInhabited___redArg();
return v___x_4527_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__2(lean_object* v_msg_4528_){
_start:
{
lean_object* v___x_4529_; lean_object* v___x_4530_; 
v___x_4529_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__2___closed__0, &l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__2___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__2___closed__0);
v___x_4530_ = lean_panic_fn_borrowed(v___x_4529_, v_msg_4528_);
return v___x_4530_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__1(lean_object* v_as_4531_, size_t v_sz_4532_, size_t v_i_4533_, lean_object* v_b_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_){
_start:
{
lean_object* v_a_4541_; uint8_t v___x_4546_; 
v___x_4546_ = lean_usize_dec_lt(v_i_4533_, v_sz_4532_);
if (v___x_4546_ == 0)
{
uint8_t v_tag_4547_; 
v_tag_4547_ = 0;
struct lean_results_1 _res = {v_b_4534_, v_tag_4547_};
return _res;
}
else
{
lean_object* v_a_4548_; lean_object* v___x_4549_; 
v_a_4548_ = lean_array_uget_borrowed(v_as_4531_, v_i_4533_);
lean_inc_ref(v_b_4534_);
v___x_4549_ = lean_infer_type(v_b_4534_, v___y_4535_, v___y_4536_, v___y_4537_, v___y_4538_);
if (lean_ptr_tag(v___x_4549_) == 0)
{
lean_object* v_a_4550_; lean_object* v___y_4551_; uint8_t v___y_4552_; 
v_a_4550_ = lean_ctor_get(v___x_4549_, 0);
lean_inc(v_a_4550_);
lean_dec_ref_known(v___x_4549_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_a_4550_, v___y_4535_, v___y_4536_, v___y_4537_, v___y_4538_);
v___y_4551_ = _res.v0;
v___y_4552_ = _res.v1;
}
if (v___y_4552_ == 0)
{
lean_object* v___x_4553_; uint8_t v___x_4554_; lean_object* v___x_4555_; 
v___x_4553_ = l_Lean_Expr_bindingDomain_x21(v___y_4551_);
lean_dec(v___y_4551_);
v___x_4554_ = l_Lean_Expr_isHEq(v___x_4553_);
lean_dec_ref(v___x_4553_);
lean_inc(v_a_4548_);
v___x_4555_ = lean_infer_type(v_a_4548_, v___y_4535_, v___y_4536_, v___y_4537_, v___y_4538_);
if (lean_ptr_tag(v___x_4555_) == 0)
{
lean_object* v_a_4556_; 
v_a_4556_ = lean_ctor_get(v___x_4555_, 0);
lean_inc(v_a_4556_);
lean_dec_ref_known(v___x_4555_, 1);
if (v___x_4554_ == 0)
{
lean_dec(v_a_4556_);
goto v___jp_4557_;
}
else
{
uint8_t v___x_4559_; 
v___x_4559_ = l_Lean_Expr_isEq(v_a_4556_);
lean_dec(v_a_4556_);
if (v___x_4559_ == 0)
{
goto v___jp_4557_;
}
else
{
lean_object* v___y_4560_; uint8_t v___y_4561_; 
lean_inc(v_a_4548_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqOfEq(v_a_4548_, v___y_4535_, v___y_4536_, v___y_4537_, v___y_4538_);
v___y_4560_ = _res.v0;
v___y_4561_ = _res.v1;
}
if (v___y_4561_ == 0)
{
lean_object* v___x_4562_; 
v___x_4562_ = l_Lean_Expr_app___override(v_b_4534_, v___y_4560_);
v_a_4541_ = v___x_4562_;
goto v___jp_4540_;
}
else
{
lean_dec_ref(v_b_4534_);
struct lean_results_1 _res = {v___y_4560_, v___y_4561_};
return _res;
}
}
}
v___jp_4557_:
{
lean_object* v___x_4558_; 
lean_inc(v_a_4548_);
v___x_4558_ = l_Lean_Expr_app___override(v_b_4534_, v_a_4548_);
v_a_4541_ = v___x_4558_;
goto v___jp_4540_;
}
}
else
{
lean_dec_ref(v_b_4534_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4555_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4555_);
lean_dec_ref(v___x_4555_);
return _res;
}
}
else
{
lean_dec_ref(v_b_4534_);
struct lean_results_1 _res = {v___y_4551_, v___y_4552_};
return _res;
}
}
else
{
lean_dec_ref(v_b_4534_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4549_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4549_);
lean_dec_ref(v___x_4549_);
return _res;
}
}
v___jp_4540_:
{
size_t v___x_4542_; size_t v___x_4543_; 
v___x_4542_ = ((size_t)1ULL);
v___x_4543_ = lean_usize_add(v_i_4533_, v___x_4542_);
v_i_4533_ = v___x_4543_;
v_b_4534_ = v_a_4541_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__1___boxed(lean_object* v_as_4563_, lean_object* v_sz_4564_, lean_object* v_i_4565_, lean_object* v_b_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_){
_start:
{
size_t v_sz_boxed_4572_; size_t v_i_boxed_4573_; lean_object* v_res_4574_; 
v_sz_boxed_4572_ = lean_unbox_usize(v_sz_4564_);
lean_dec(v_sz_4564_);
v_i_boxed_4573_ = lean_unbox_usize(v_i_4565_);
lean_dec(v_i_4565_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__1(v_as_4563_, v_sz_boxed_4572_, v_i_boxed_4573_, v_b_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_);
v_res_4574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4574_, 0, _res.v0);
}
lean_dec(v___y_4570_);
lean_dec_ref(v___y_4569_);
lean_dec(v___y_4568_);
lean_dec_ref(v___y_4567_);
lean_dec_ref(v_as_4563_);
return v_res_4574_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_4576_; lean_object* v___x_4577_; 
v___x_4576_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__0));
v___x_4577_ = l_Lean_stringToMessageData(v___x_4576_);
return v___x_4577_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_4579_; lean_object* v___x_4580_; 
v___x_4579_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__2));
v___x_4580_ = l_Lean_stringToMessageData(v___x_4579_);
return v___x_4580_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg(lean_object* v_range_4581_, lean_object* v_b_4582_, lean_object* v_i_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_){
_start:
{
lean_object* v_stop_4589_; lean_object* v_step_4590_; lean_object* v_a_4592_; uint8_t v___x_4596_; 
v_stop_4589_ = lean_ctor_get(v_range_4581_, 1);
v_step_4590_ = lean_ctor_get(v_range_4581_, 2);
v___x_4596_ = lean_nat_dec_lt(v_i_4583_, v_stop_4589_);
if (v___x_4596_ == 0)
{
uint8_t v_tag_4597_; 
lean_dec(v_i_4583_);
v_tag_4597_ = 0;
struct lean_results_1 _res = {v_b_4582_, v_tag_4597_};
return _res;
}
else
{
lean_object* v___x_4598_; 
lean_inc_ref(v_b_4582_);
v___x_4598_ = lean_infer_type(v_b_4582_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
if (lean_ptr_tag(v___x_4598_) == 0)
{
lean_object* v_a_4599_; lean_object* v___y_4600_; uint8_t v___y_4601_; 
v_a_4599_ = lean_ctor_get(v___x_4598_, 0);
lean_inc(v_a_4599_);
lean_dec_ref_known(v___x_4598_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_a_4599_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
v___y_4600_ = _res.v0;
v___y_4601_ = _res.v1;
}
if (v___y_4601_ == 0)
{
lean_object* v___x_4602_; lean_object* v___x_4603_; 
v___x_4602_ = l_Lean_Expr_bindingDomain_x21(v___y_4600_);
lean_dec(v___y_4600_);
v___x_4603_ = lean_whnf(v___x_4602_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
if (lean_ptr_tag(v___x_4603_) == 0)
{
lean_object* v_a_4604_; lean_object* v___x_4605_; lean_object* v___x_4606_; uint8_t v___x_4607_; 
v_a_4604_ = lean_ctor_get(v___x_4603_, 0);
lean_inc(v_a_4604_);
lean_dec_ref_known(v___x_4603_, 1);
v___x_4605_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__0___closed__1));
v___x_4606_ = lean_unsigned_to_nat(4u);
v___x_4607_ = l_Lean_Expr_isAppOfArity(v_a_4604_, v___x_4605_, v___x_4606_);
if (v___x_4607_ == 0)
{
lean_object* v___x_4608_; lean_object* v___x_4609_; uint8_t v___x_4610_; 
v___x_4608_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__0));
v___x_4609_ = lean_unsigned_to_nat(3u);
v___x_4610_ = l_Lean_Expr_isAppOfArity(v_a_4604_, v___x_4608_, v___x_4609_);
if (v___x_4610_ == 0)
{
lean_object* v___x_4611_; 
lean_dec(v_i_4583_);
v___x_4611_ = lean_infer_type(v_b_4582_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
if (lean_ptr_tag(v___x_4611_) == 0)
{
lean_object* v_a_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___x_4616_; lean_object* v___x_4617_; lean_object* v___x_4618_; lean_object* v___x_4619_; lean_object* v___x_4620_; lean_object* v___y_4621_; uint8_t v___y_4622_; uint8_t v_tag_4623_; 
v_a_4612_ = lean_ctor_get(v___x_4611_, 0);
lean_inc(v_a_4612_);
lean_dec_ref_known(v___x_4611_, 1);
v___x_4613_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__1, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__1_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__1);
v___x_4614_ = l_Lean_MessageData_ofExpr(v_a_4604_);
v___x_4615_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4615_, 0, v___x_4613_);
lean_ctor_set(v___x_4615_, 1, v___x_4614_);
v___x_4616_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__3, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__3_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___closed__3);
v___x_4617_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4617_, 0, v___x_4615_);
lean_ctor_set(v___x_4617_, 1, v___x_4616_);
v___x_4618_ = lean_unsigned_to_nat(30u);
v___x_4619_ = l_Lean_inlineExpr(v_a_4612_, v___x_4618_);
v___x_4620_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4620_, 0, v___x_4617_);
lean_ctor_set(v___x_4620_, 1, v___x_4619_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg(v___x_4620_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
v___y_4621_ = _res.v0;
v___y_4622_ = _res.v1;
}
v_tag_4623_ = 1;
struct lean_results_1 _res = {v___y_4621_, v_tag_4623_};
return _res;
}
else
{
lean_dec(v_a_4604_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4611_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4611_);
lean_dec_ref(v___x_4611_);
return _res;
}
}
else
{
lean_object* v___x_4624_; lean_object* v___x_4625_; lean_object* v___y_4626_; uint8_t v___y_4627_; 
v___x_4624_ = l_Lean_Expr_appFn_x21(v_a_4604_);
lean_dec(v_a_4604_);
v___x_4625_ = l_Lean_Expr_appArg_x21(v___x_4624_);
lean_dec_ref(v___x_4624_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___x_4625_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
v___y_4626_ = _res.v0;
v___y_4627_ = _res.v1;
}
if (v___y_4627_ == 0)
{
lean_object* v___x_4628_; 
v___x_4628_ = l_Lean_Expr_app___override(v_b_4582_, v___y_4626_);
v_a_4592_ = v___x_4628_;
goto v___jp_4591_;
}
else
{
lean_dec(v_i_4583_);
lean_dec_ref(v_b_4582_);
struct lean_results_1 _res = {v___y_4626_, v___y_4627_};
return _res;
}
}
}
else
{
lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; lean_object* v___y_4632_; uint8_t v___y_4633_; 
v___x_4629_ = l_Lean_Expr_appFn_x21(v_a_4604_);
lean_dec(v_a_4604_);
v___x_4630_ = l_Lean_Expr_appFn_x21(v___x_4629_);
lean_dec_ref(v___x_4629_);
v___x_4631_ = l_Lean_Expr_appArg_x21(v___x_4630_);
lean_dec_ref(v___x_4630_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqRefl(v___x_4631_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
v___y_4632_ = _res.v0;
v___y_4633_ = _res.v1;
}
if (v___y_4633_ == 0)
{
lean_object* v___x_4634_; 
v___x_4634_ = l_Lean_Expr_app___override(v_b_4582_, v___y_4632_);
v_a_4592_ = v___x_4634_;
goto v___jp_4591_;
}
else
{
lean_dec(v_i_4583_);
lean_dec_ref(v_b_4582_);
struct lean_results_1 _res = {v___y_4632_, v___y_4633_};
return _res;
}
}
}
else
{
lean_dec(v_i_4583_);
lean_dec_ref(v_b_4582_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4603_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4603_);
lean_dec_ref(v___x_4603_);
return _res;
}
}
else
{
lean_dec(v_i_4583_);
lean_dec_ref(v_b_4582_);
struct lean_results_1 _res = {v___y_4600_, v___y_4601_};
return _res;
}
}
else
{
lean_dec(v_i_4583_);
lean_dec_ref(v_b_4582_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4598_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4598_);
lean_dec_ref(v___x_4598_);
return _res;
}
}
v___jp_4591_:
{
lean_object* v___x_4593_; 
v___x_4593_ = lean_nat_add(v_i_4583_, v_step_4590_);
lean_dec(v_i_4583_);
v_b_4582_ = v_a_4592_;
v_i_4583_ = v___x_4593_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg___boxed(lean_object* v_range_4635_, lean_object* v_b_4636_, lean_object* v_i_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_){
_start:
{
lean_object* v_res_4643_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg(v_range_4635_, v_b_4636_, v_i_4637_, v___y_4638_, v___y_4639_, v___y_4640_, v___y_4641_);
v_res_4643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4643_, 0, _res.v0);
}
lean_dec(v___y_4641_);
lean_dec_ref(v___y_4640_);
lean_dec(v___y_4639_);
lean_dec_ref(v___y_4638_);
lean_dec_ref(v_range_4635_);
return v_res_4643_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__0(lean_object* v_noConfusionName_4644_, lean_object* v___x_4645_, lean_object* v___x_4646_, lean_object* v___y_4647_, lean_object* v___x_4648_, lean_object* v___x_4649_, lean_object* v_xs_4650_, lean_object* v___y_4651_, lean_object* v___x_4652_, lean_object* v___x_4653_, lean_object* v___x_4654_, lean_object* v_eqs_4655_, lean_object* v_P_4656_, lean_object* v___x_4657_, lean_object* v_eqvs_4658_, uint8_t v___x_4659_, lean_object* v_head_4660_, lean_object* v___x_4661_, lean_object* v_recInfo_4662_, lean_object* v_numParams_4663_, lean_object* v_numFields_4664_, lean_object* v___x_4665_, lean_object* v_k_4666_, lean_object* v___y_4667_, lean_object* v___y_4668_, lean_object* v___y_4669_, lean_object* v___y_4670_){
_start:
{
lean_object* v___x_4672_; lean_object* v___x_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; lean_object* v___x_4678_; lean_object* v___x_4679_; lean_object* v___x_4680_; lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___y_4683_; uint8_t v___y_4684_; 
v___x_4672_ = l_Lean_mkConst(v_noConfusionName_4644_, v___x_4645_);
v___x_4673_ = l_Array_append___redArg(v___x_4646_, v___y_4647_);
lean_inc_ref_n(v___x_4648_, 2);
v___x_4674_ = lean_array_push(v___x_4648_, v___x_4649_);
v___x_4675_ = l_Array_append___redArg(v___x_4673_, v___x_4674_);
lean_dec_ref(v___x_4674_);
v___x_4676_ = l_Array_append___redArg(v___x_4675_, v_xs_4650_);
v___x_4677_ = l_Array_append___redArg(v___x_4676_, v___y_4651_);
v___x_4678_ = lean_array_push(v___x_4648_, v___x_4652_);
v___x_4679_ = l_Array_append___redArg(v___x_4677_, v___x_4678_);
lean_dec_ref(v___x_4678_);
v___x_4680_ = l_Lean_mkAppN(v___x_4672_, v___x_4679_);
lean_dec_ref(v___x_4679_);
v___x_4681_ = lean_array_get_size(v_xs_4650_);
lean_inc(v___x_4654_);
lean_inc_n(v___x_4653_, 2);
v___x_4682_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4682_, 0, v___x_4653_);
lean_ctor_set(v___x_4682_, 1, v___x_4681_);
lean_ctor_set(v___x_4682_, 2, v___x_4654_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg(v___x_4682_, v___x_4680_, v___x_4653_, v___y_4667_, v___y_4668_, v___y_4669_, v___y_4670_);
v___y_4683_ = _res.v0;
v___y_4684_ = _res.v1;
}
lean_dec_ref_known(v___x_4682_, 3);
if (v___y_4684_ == 0)
{
size_t v_sz_4685_; size_t v___x_4686_; lean_object* v___y_4687_; uint8_t v___y_4688_; 
v_sz_4685_ = lean_array_size(v_eqs_4655_);
v___x_4686_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__1(v_eqs_4655_, v_sz_4685_, v___x_4686_, v___y_4683_, v___y_4667_, v___y_4668_, v___y_4669_, v___y_4670_);
v___y_4687_ = _res.v0;
v___y_4688_ = _res.v1;
}
if (v___y_4688_ == 0)
{
lean_object* v___x_4689_; lean_object* v___y_4690_; uint8_t v___y_4691_; 
lean_inc_ref(v_k_4666_);
v___x_4689_ = l_Lean_Expr_app___override(v___y_4687_, v_k_4666_);
{
struct lean_results_1 _res = l_Lean_Meta_mkExpectedTypeHint(v___x_4689_, v_P_4656_, v___y_4667_, v___y_4668_, v___y_4669_, v___y_4670_);
v___y_4690_ = _res.v0;
v___y_4691_ = _res.v1;
}
if (v___y_4691_ == 0)
{
lean_object* v___x_4692_; lean_object* v___x_4693_; lean_object* v___x_4694_; uint8_t v___x_4695_; uint8_t v___x_4696_; lean_object* v___y_4697_; uint8_t v___y_4698_; 
v___x_4692_ = l_Array_append___redArg(v___x_4657_, v_eqvs_4658_);
v___x_4693_ = lean_array_push(v___x_4648_, v_k_4666_);
v___x_4694_ = l_Array_append___redArg(v___x_4692_, v___x_4693_);
lean_dec_ref(v___x_4693_);
v___x_4695_ = 0;
v___x_4696_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_4694_, v___y_4690_, v___x_4695_, v___x_4659_, v___x_4695_, v___x_4659_, v___x_4696_, v___y_4667_, v___y_4668_, v___y_4669_, v___y_4670_);
v___y_4697_ = _res.v0;
v___y_4698_ = _res.v1;
}
lean_dec_ref(v___x_4694_);
if (v___y_4698_ == 0)
{
lean_object* v___x_4699_; lean_object* v___x_4700_; 
v___x_4699_ = l_Lean_Name_str___override(v_head_4660_, v___x_4661_);
lean_inc(v___y_4697_);
v___x_4700_ = lean_infer_type(v___y_4697_, v___y_4667_, v___y_4668_, v___y_4669_, v___y_4670_);
if (lean_ptr_tag(v___x_4700_) == 0)
{
lean_object* v_a_4701_; lean_object* v___x_4703_; uint8_t v_isShared_4704_; uint8_t v_isSharedCheck_4776_; 
v_a_4701_ = lean_ctor_get(v___x_4700_, 0);
v_isSharedCheck_4776_ = !lean_is_exclusive(v___x_4700_);
if (v_isSharedCheck_4776_ == 0)
{
v___x_4703_ = v___x_4700_;
v_isShared_4704_ = v_isSharedCheck_4776_;
goto v_resetjp_4702_;
}
else
{
lean_inc(v_a_4701_);
lean_dec(v___x_4700_);
v___x_4703_ = lean_box(0);
v_isShared_4704_ = v_isSharedCheck_4776_;
goto v_resetjp_4702_;
}
v_resetjp_4702_:
{
lean_object* v_levelParams_4705_; lean_object* v___x_4707_; uint8_t v_isShared_4708_; uint8_t v_isSharedCheck_4773_; 
v_levelParams_4705_ = lean_ctor_get(v_recInfo_4662_, 1);
v_isSharedCheck_4773_ = !lean_is_exclusive(v_recInfo_4662_);
if (v_isSharedCheck_4773_ == 0)
{
lean_object* v_unused_4774_; lean_object* v_unused_4775_; 
v_unused_4774_ = lean_ctor_get(v_recInfo_4662_, 2);
lean_dec(v_unused_4774_);
v_unused_4775_ = lean_ctor_get(v_recInfo_4662_, 0);
lean_dec(v_unused_4775_);
v___x_4707_ = v_recInfo_4662_;
v_isShared_4708_ = v_isSharedCheck_4773_;
goto v_resetjp_4706_;
}
else
{
lean_inc(v_levelParams_4705_);
lean_dec(v_recInfo_4662_);
v___x_4707_ = lean_box(0);
v_isShared_4708_ = v_isSharedCheck_4773_;
goto v_resetjp_4706_;
}
v_resetjp_4706_:
{
lean_object* v___x_4709_; lean_object* v___y_4710_; uint8_t v___y_4711_; lean_object* v___x_4713_; 
v___x_4709_ = lean_box(1);
lean_inc(v___x_4699_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__5___redArg(v___x_4699_, v_levelParams_4705_, v_a_4701_, v___y_4697_, v___x_4709_, v___y_4670_);
v___y_4710_ = _res.v0;
v___y_4711_ = _res.v1;
}
if (v_isShared_4704_ == 0)
{
lean_ctor_set_tag(v___x_4703_, 1);
lean_ctor_set(v___x_4703_, 0, v___y_4710_);
v___x_4713_ = v___x_4703_;
goto v_reusejp_4712_;
}
else
{
lean_object* v_reuseFailAlloc_4772_; 
v_reuseFailAlloc_4772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4772_, 0, v___y_4710_);
v___x_4713_ = v_reuseFailAlloc_4772_;
goto v_reusejp_4712_;
}
v_reusejp_4712_:
{
lean_object* v___y_4714_; uint8_t v___y_4715_; 
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_4713_, v___x_4695_, v___y_4669_, v___y_4670_);
v___y_4714_ = _res.v0;
v___y_4715_ = _res.v1;
}
if (v___y_4715_ == 0)
{
lean_object* v___y_4716_; uint8_t v___y_4717_; lean_object* v___x_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; lean_object* v___x_4721_; lean_object* v___x_4722_; lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v_env_4726_; lean_object* v_nextMacroScope_4727_; lean_object* v_ngen_4728_; lean_object* v_auxDeclNGen_4729_; lean_object* v_traceState_4730_; lean_object* v_recordedDeps_4731_; lean_object* v_messages_4732_; lean_object* v_infoState_4733_; lean_object* v_snapshotTasks_4734_; lean_object* v___x_4736_; uint8_t v_isShared_4737_; uint8_t v_isSharedCheck_4770_; 
lean_dec(v___y_4714_);
lean_inc(v___x_4699_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8(v___x_4699_, v___y_4667_, v___y_4668_, v___y_4669_, v___y_4670_);
v___y_4716_ = _res.v0;
v___y_4717_ = _res.v1;
}
lean_dec(v___y_4716_);
v___x_4718_ = lean_nat_add(v_numParams_4663_, v___x_4654_);
lean_dec(v___x_4654_);
v___x_4719_ = lean_unsigned_to_nat(2u);
v___x_4720_ = lean_nat_mul(v___x_4719_, v_numFields_4664_);
v___x_4721_ = lean_nat_add(v___x_4718_, v___x_4720_);
lean_dec(v___x_4720_);
lean_dec(v___x_4718_);
v___x_4722_ = lean_array_get_size(v_eqvs_4658_);
v___x_4723_ = lean_nat_add(v___x_4721_, v___x_4722_);
lean_dec(v___x_4721_);
v___x_4724_ = l_Lean_Expr_getNumHeadForalls(v___x_4665_);
v___x_4725_ = lean_st_ref_take(v___y_4670_);
v_env_4726_ = lean_ctor_get(v___x_4725_, 0);
v_nextMacroScope_4727_ = lean_ctor_get(v___x_4725_, 1);
v_ngen_4728_ = lean_ctor_get(v___x_4725_, 2);
v_auxDeclNGen_4729_ = lean_ctor_get(v___x_4725_, 3);
v_traceState_4730_ = lean_ctor_get(v___x_4725_, 4);
v_recordedDeps_4731_ = lean_ctor_get(v___x_4725_, 6);
v_messages_4732_ = lean_ctor_get(v___x_4725_, 7);
v_infoState_4733_ = lean_ctor_get(v___x_4725_, 8);
v_snapshotTasks_4734_ = lean_ctor_get(v___x_4725_, 9);
v_isSharedCheck_4770_ = !lean_is_exclusive(v___x_4725_);
if (v_isSharedCheck_4770_ == 0)
{
lean_object* v_unused_4771_; 
v_unused_4771_ = lean_ctor_get(v___x_4725_, 5);
lean_dec(v_unused_4771_);
v___x_4736_ = v___x_4725_;
v_isShared_4737_ = v_isSharedCheck_4770_;
goto v_resetjp_4735_;
}
else
{
lean_inc(v_snapshotTasks_4734_);
lean_inc(v_infoState_4733_);
lean_inc(v_messages_4732_);
lean_inc(v_recordedDeps_4731_);
lean_inc(v_traceState_4730_);
lean_inc(v_auxDeclNGen_4729_);
lean_inc(v_ngen_4728_);
lean_inc(v_nextMacroScope_4727_);
lean_inc(v_env_4726_);
lean_dec(v___x_4725_);
v___x_4736_ = lean_box(0);
v_isShared_4737_ = v_isSharedCheck_4770_;
goto v_resetjp_4735_;
}
v_resetjp_4735_:
{
lean_object* v___x_4738_; lean_object* v___x_4739_; lean_object* v___x_4740_; lean_object* v___x_4741_; lean_object* v___x_4743_; 
v___x_4738_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4738_, 0, v___x_4723_);
lean_ctor_set(v___x_4738_, 1, v___x_4724_);
v___x_4739_ = l_Lean_markNoConfusion(v_env_4726_, v___x_4699_, v___x_4738_);
v___x_4740_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__0);
v___x_4741_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1);
if (v_isShared_4737_ == 0)
{
lean_ctor_set(v___x_4736_, 5, v___x_4741_);
lean_ctor_set(v___x_4736_, 0, v___x_4739_);
v___x_4743_ = v___x_4736_;
goto v_reusejp_4742_;
}
else
{
lean_object* v_reuseFailAlloc_4769_; 
v_reuseFailAlloc_4769_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4769_, 0, v___x_4739_);
lean_ctor_set(v_reuseFailAlloc_4769_, 1, v_nextMacroScope_4727_);
lean_ctor_set(v_reuseFailAlloc_4769_, 2, v_ngen_4728_);
lean_ctor_set(v_reuseFailAlloc_4769_, 3, v_auxDeclNGen_4729_);
lean_ctor_set(v_reuseFailAlloc_4769_, 4, v_traceState_4730_);
lean_ctor_set(v_reuseFailAlloc_4769_, 5, v___x_4741_);
lean_ctor_set(v_reuseFailAlloc_4769_, 6, v_recordedDeps_4731_);
lean_ctor_set(v_reuseFailAlloc_4769_, 7, v_messages_4732_);
lean_ctor_set(v_reuseFailAlloc_4769_, 8, v_infoState_4733_);
lean_ctor_set(v_reuseFailAlloc_4769_, 9, v_snapshotTasks_4734_);
v___x_4743_ = v_reuseFailAlloc_4769_;
goto v_reusejp_4742_;
}
v_reusejp_4742_:
{
lean_object* v___x_4744_; lean_object* v___x_4745_; lean_object* v_mctx_4746_; lean_object* v_zetaDeltaFVarIds_4747_; lean_object* v_postponed_4748_; lean_object* v_diag_4749_; lean_object* v___x_4751_; uint8_t v_isShared_4752_; uint8_t v_isSharedCheck_4767_; 
v___x_4744_ = lean_st_ref_put(v___y_4670_, v___x_4743_);
v___x_4745_ = lean_st_ref_take(v___y_4668_);
v_mctx_4746_ = lean_ctor_get(v___x_4745_, 0);
v_zetaDeltaFVarIds_4747_ = lean_ctor_get(v___x_4745_, 2);
v_postponed_4748_ = lean_ctor_get(v___x_4745_, 3);
v_diag_4749_ = lean_ctor_get(v___x_4745_, 4);
v_isSharedCheck_4767_ = !lean_is_exclusive(v___x_4745_);
if (v_isSharedCheck_4767_ == 0)
{
lean_object* v_unused_4768_; 
v_unused_4768_ = lean_ctor_get(v___x_4745_, 1);
lean_dec(v_unused_4768_);
v___x_4751_ = v___x_4745_;
v_isShared_4752_ = v_isSharedCheck_4767_;
goto v_resetjp_4750_;
}
else
{
lean_inc(v_diag_4749_);
lean_inc(v_postponed_4748_);
lean_inc(v_zetaDeltaFVarIds_4747_);
lean_inc(v_mctx_4746_);
lean_dec(v___x_4745_);
v___x_4751_ = lean_box(0);
v_isShared_4752_ = v_isSharedCheck_4767_;
goto v_resetjp_4750_;
}
v_resetjp_4750_:
{
lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___x_4757_; 
v___x_4753_ = lean_box(0);
v___x_4754_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__2);
v___x_4755_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__3);
if (v_isShared_4708_ == 0)
{
lean_ctor_set(v___x_4707_, 2, v___x_4653_);
lean_ctor_set(v___x_4707_, 1, v___x_4740_);
lean_ctor_set(v___x_4707_, 0, v___x_4740_);
v___x_4757_ = v___x_4707_;
goto v_reusejp_4756_;
}
else
{
lean_object* v_reuseFailAlloc_4766_; 
v_reuseFailAlloc_4766_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4766_, 0, v___x_4740_);
lean_ctor_set(v_reuseFailAlloc_4766_, 1, v___x_4740_);
lean_ctor_set(v_reuseFailAlloc_4766_, 2, v___x_4653_);
v___x_4757_ = v_reuseFailAlloc_4766_;
goto v_reusejp_4756_;
}
v_reusejp_4756_:
{
lean_object* v___x_4758_; lean_object* v___x_4759_; lean_object* v___x_4760_; lean_object* v___x_4762_; 
v___x_4758_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__7___closed__0);
v___x_4759_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__5);
v___x_4760_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_4760_, 0, v___x_4754_);
lean_ctor_set(v___x_4760_, 1, v___x_4740_);
lean_ctor_set(v___x_4760_, 2, v___x_4755_);
lean_ctor_set(v___x_4760_, 3, v___x_4740_);
lean_ctor_set(v___x_4760_, 4, v___x_4740_);
lean_ctor_set(v___x_4760_, 5, v___x_4740_);
lean_ctor_set(v___x_4760_, 6, v___x_4757_);
lean_ctor_set(v___x_4760_, 7, v___x_4759_);
lean_ctor_set(v___x_4760_, 8, v___x_4758_);
if (v_isShared_4752_ == 0)
{
lean_ctor_set(v___x_4751_, 1, v___x_4760_);
v___x_4762_ = v___x_4751_;
goto v_reusejp_4761_;
}
else
{
lean_object* v_reuseFailAlloc_4765_; 
v_reuseFailAlloc_4765_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4765_, 0, v_mctx_4746_);
lean_ctor_set(v_reuseFailAlloc_4765_, 1, v___x_4760_);
lean_ctor_set(v_reuseFailAlloc_4765_, 2, v_zetaDeltaFVarIds_4747_);
lean_ctor_set(v_reuseFailAlloc_4765_, 3, v_postponed_4748_);
lean_ctor_set(v_reuseFailAlloc_4765_, 4, v_diag_4749_);
v___x_4762_ = v_reuseFailAlloc_4765_;
goto v_reusejp_4761_;
}
v_reusejp_4761_:
{
lean_object* v___x_4763_; uint8_t v_tag_4764_; 
v___x_4763_ = lean_st_ref_put(v___y_4668_, v___x_4762_);
v_tag_4764_ = 0;
struct lean_results_1 _res = {v___x_4753_, v_tag_4764_};
return _res;
}
}
}
}
}
}
else
{
lean_del_object(v___x_4707_);
lean_dec(v___x_4699_);
lean_dec(v___x_4654_);
lean_dec(v___x_4653_);
struct lean_results_1 _res = {v___y_4714_, v___y_4715_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_4777_; uint8_t v_tag_4778_; 
lean_dec(v___x_4699_);
lean_dec(v___y_4697_);
lean_dec_ref(v_recInfo_4662_);
lean_dec(v___x_4654_);
lean_dec(v___x_4653_);
v_a_4777_ = lean_ctor_get(v___x_4700_, 0);
lean_inc(v_a_4777_);
lean_dec_ref_known(v___x_4700_, 1);
v_tag_4778_ = 1;
struct lean_results_1 _res = {v_a_4777_, v_tag_4778_};
return _res;
}
}
else
{
uint8_t v_tag_4779_; 
lean_dec_ref(v_recInfo_4662_);
lean_dec_ref(v___x_4661_);
lean_dec(v_head_4660_);
lean_dec(v___x_4654_);
lean_dec(v___x_4653_);
v_tag_4779_ = 1;
struct lean_results_1 _res = {v___y_4697_, v_tag_4779_};
return _res;
}
}
else
{
uint8_t v_tag_4780_; 
lean_dec_ref(v_k_4666_);
lean_dec_ref(v_recInfo_4662_);
lean_dec_ref(v___x_4661_);
lean_dec(v_head_4660_);
lean_dec_ref(v___x_4657_);
lean_dec(v___x_4654_);
lean_dec(v___x_4653_);
lean_dec_ref(v___x_4648_);
v_tag_4780_ = 1;
struct lean_results_1 _res = {v___y_4690_, v_tag_4780_};
return _res;
}
}
else
{
uint8_t v_tag_4781_; 
lean_dec_ref(v_k_4666_);
lean_dec_ref(v_recInfo_4662_);
lean_dec_ref(v___x_4661_);
lean_dec(v_head_4660_);
lean_dec_ref(v___x_4657_);
lean_dec_ref(v_P_4656_);
lean_dec(v___x_4654_);
lean_dec(v___x_4653_);
lean_dec_ref(v___x_4648_);
v_tag_4781_ = 1;
struct lean_results_1 _res = {v___y_4687_, v_tag_4781_};
return _res;
}
}
else
{
uint8_t v_tag_4782_; 
lean_dec_ref(v_k_4666_);
lean_dec_ref(v_recInfo_4662_);
lean_dec_ref(v___x_4661_);
lean_dec(v_head_4660_);
lean_dec_ref(v___x_4657_);
lean_dec_ref(v_P_4656_);
lean_dec(v___x_4654_);
lean_dec(v___x_4653_);
lean_dec_ref(v___x_4648_);
v_tag_4782_ = 1;
struct lean_results_1 _res = {v___y_4683_, v_tag_4782_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_noConfusionName_4783_ = _args[0];
lean_object* v___x_4784_ = _args[1];
lean_object* v___x_4785_ = _args[2];
lean_object* v___y_4786_ = _args[3];
lean_object* v___x_4787_ = _args[4];
lean_object* v___x_4788_ = _args[5];
lean_object* v_xs_4789_ = _args[6];
lean_object* v___y_4790_ = _args[7];
lean_object* v___x_4791_ = _args[8];
lean_object* v___x_4792_ = _args[9];
lean_object* v___x_4793_ = _args[10];
lean_object* v_eqs_4794_ = _args[11];
lean_object* v_P_4795_ = _args[12];
lean_object* v___x_4796_ = _args[13];
lean_object* v_eqvs_4797_ = _args[14];
lean_object* v___x_4798_ = _args[15];
lean_object* v_head_4799_ = _args[16];
lean_object* v___x_4800_ = _args[17];
lean_object* v_recInfo_4801_ = _args[18];
lean_object* v_numParams_4802_ = _args[19];
lean_object* v_numFields_4803_ = _args[20];
lean_object* v___x_4804_ = _args[21];
lean_object* v_k_4805_ = _args[22];
lean_object* v___y_4806_ = _args[23];
lean_object* v___y_4807_ = _args[24];
lean_object* v___y_4808_ = _args[25];
lean_object* v___y_4809_ = _args[26];
lean_object* v___y_4810_ = _args[27];
_start:
{
uint8_t v___x_14798__boxed_4811_; lean_object* v_res_4812_; 
v___x_14798__boxed_4811_ = lean_unbox(v___x_4798_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__0(v_noConfusionName_4783_, v___x_4784_, v___x_4785_, v___y_4786_, v___x_4787_, v___x_4788_, v_xs_4789_, v___y_4790_, v___x_4791_, v___x_4792_, v___x_4793_, v_eqs_4794_, v_P_4795_, v___x_4796_, v_eqvs_4797_, v___x_14798__boxed_4811_, v_head_4799_, v___x_4800_, v_recInfo_4801_, v_numParams_4802_, v_numFields_4803_, v___x_4804_, v_k_4805_, v___y_4806_, v___y_4807_, v___y_4808_, v___y_4809_);
v_res_4812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4812_, 0, _res.v0);
}
lean_dec(v___y_4809_);
lean_dec_ref(v___y_4808_);
lean_dec(v___y_4807_);
lean_dec_ref(v___y_4806_);
lean_dec_ref(v___x_4804_);
lean_dec(v_numFields_4803_);
lean_dec(v_numParams_4802_);
lean_dec_ref(v_eqvs_4797_);
lean_dec_ref(v_eqs_4794_);
lean_dec_ref(v___y_4790_);
lean_dec_ref(v_xs_4789_);
lean_dec_ref(v___y_4786_);
return v_res_4812_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__1(lean_object* v___x_4813_, lean_object* v_xs_4814_, lean_object* v_fields1_4815_, lean_object* v_fields2_4816_, lean_object* v___x_4817_, lean_object* v_noConfusionName_4818_, lean_object* v___x_4819_, lean_object* v___y_4820_, lean_object* v___x_4821_, lean_object* v___x_4822_, lean_object* v___y_4823_, lean_object* v___x_4824_, lean_object* v___x_4825_, lean_object* v___x_4826_, lean_object* v_P_4827_, lean_object* v___x_4828_, uint8_t v___x_4829_, lean_object* v_head_4830_, lean_object* v___x_4831_, lean_object* v_recInfo_4832_, lean_object* v_numParams_4833_, lean_object* v_numFields_4834_, lean_object* v_eqvs_4835_, lean_object* v_eqs_4836_, lean_object* v___y_4837_, lean_object* v___y_4838_, lean_object* v___y_4839_, lean_object* v___y_4840_){
_start:
{
lean_object* v___x_4842_; lean_object* v___x_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; lean_object* v___x_4847_; lean_object* v___f_4848_; lean_object* v___x_4849_; 
v___x_4842_ = l_Array_append___redArg(v___x_4813_, v_xs_4814_);
lean_inc_ref(v___x_4842_);
v___x_4843_ = l_Array_append___redArg(v___x_4842_, v_fields1_4815_);
v___x_4844_ = l_Array_append___redArg(v___x_4843_, v_xs_4814_);
v___x_4845_ = l_Array_append___redArg(v___x_4844_, v_fields2_4816_);
v___x_4846_ = l_Lean_Expr_beta(v___x_4817_, v___x_4845_);
v___x_4847_ = lean_box(v___x_4829_);
lean_inc_ref(v___x_4846_);
v___f_4848_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__0___boxed), 28, 22);
lean_closure_set(v___f_4848_, 0, v_noConfusionName_4818_);
lean_closure_set(v___f_4848_, 1, v___x_4819_);
lean_closure_set(v___f_4848_, 2, v___x_4842_);
lean_closure_set(v___f_4848_, 3, v___y_4820_);
lean_closure_set(v___f_4848_, 4, v___x_4821_);
lean_closure_set(v___f_4848_, 5, v___x_4822_);
lean_closure_set(v___f_4848_, 6, v_xs_4814_);
lean_closure_set(v___f_4848_, 7, v___y_4823_);
lean_closure_set(v___f_4848_, 8, v___x_4824_);
lean_closure_set(v___f_4848_, 9, v___x_4825_);
lean_closure_set(v___f_4848_, 10, v___x_4826_);
lean_closure_set(v___f_4848_, 11, v_eqs_4836_);
lean_closure_set(v___f_4848_, 12, v_P_4827_);
lean_closure_set(v___f_4848_, 13, v___x_4828_);
lean_closure_set(v___f_4848_, 14, v_eqvs_4835_);
lean_closure_set(v___f_4848_, 15, v___x_4847_);
lean_closure_set(v___f_4848_, 16, v_head_4830_);
lean_closure_set(v___f_4848_, 17, v___x_4831_);
lean_closure_set(v___f_4848_, 18, v_recInfo_4832_);
lean_closure_set(v___f_4848_, 19, v_numParams_4833_);
lean_closure_set(v___f_4848_, 20, v_numFields_4834_);
lean_closure_set(v___f_4848_, 21, v___x_4846_);
v___x_4849_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__1___redArg___lam__1___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_4849_, v___x_4846_, v___f_4848_, v___y_4837_, v___y_4838_, v___y_4839_, v___y_4840_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_4852_ = _args[0];
lean_object* v_xs_4853_ = _args[1];
lean_object* v_fields1_4854_ = _args[2];
lean_object* v_fields2_4855_ = _args[3];
lean_object* v___x_4856_ = _args[4];
lean_object* v_noConfusionName_4857_ = _args[5];
lean_object* v___x_4858_ = _args[6];
lean_object* v___y_4859_ = _args[7];
lean_object* v___x_4860_ = _args[8];
lean_object* v___x_4861_ = _args[9];
lean_object* v___y_4862_ = _args[10];
lean_object* v___x_4863_ = _args[11];
lean_object* v___x_4864_ = _args[12];
lean_object* v___x_4865_ = _args[13];
lean_object* v_P_4866_ = _args[14];
lean_object* v___x_4867_ = _args[15];
lean_object* v___x_4868_ = _args[16];
lean_object* v_head_4869_ = _args[17];
lean_object* v___x_4870_ = _args[18];
lean_object* v_recInfo_4871_ = _args[19];
lean_object* v_numParams_4872_ = _args[20];
lean_object* v_numFields_4873_ = _args[21];
lean_object* v_eqvs_4874_ = _args[22];
lean_object* v_eqs_4875_ = _args[23];
lean_object* v___y_4876_ = _args[24];
lean_object* v___y_4877_ = _args[25];
lean_object* v___y_4878_ = _args[26];
lean_object* v___y_4879_ = _args[27];
lean_object* v___y_4880_ = _args[28];
_start:
{
uint8_t v___x_15054__boxed_4881_; lean_object* v_res_4882_; 
v___x_15054__boxed_4881_ = lean_unbox(v___x_4868_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__1(v___x_4852_, v_xs_4853_, v_fields1_4854_, v_fields2_4855_, v___x_4856_, v_noConfusionName_4857_, v___x_4858_, v___y_4859_, v___x_4860_, v___x_4861_, v___y_4862_, v___x_4863_, v___x_4864_, v___x_4865_, v_P_4866_, v___x_4867_, v___x_15054__boxed_4881_, v_head_4869_, v___x_4870_, v_recInfo_4871_, v_numParams_4872_, v_numFields_4873_, v_eqvs_4874_, v_eqs_4875_, v___y_4876_, v___y_4877_, v___y_4878_, v___y_4879_);
v_res_4882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4882_, 0, _res.v0);
}
lean_dec(v___y_4879_);
lean_dec_ref(v___y_4878_);
lean_dec(v___y_4877_);
lean_dec_ref(v___y_4876_);
lean_dec_ref(v_fields2_4855_);
lean_dec_ref(v_fields1_4854_);
return v_res_4882_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__0(void){
_start:
{
lean_object* v___x_4883_; 
v___x_4883_ = lean_cstr_to_nat("18446744073709551616");
return v___x_4883_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__4(void){
_start:
{
lean_object* v___x_4887_; lean_object* v___x_4888_; lean_object* v___x_4889_; lean_object* v___x_4890_; lean_object* v___x_4891_; lean_object* v___x_4892_; 
v___x_4887_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__3));
v___x_4888_ = lean_unsigned_to_nat(4u);
v___x_4889_ = lean_unsigned_to_nat(1290u);
v___x_4890_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__2));
v___x_4891_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__1));
v___x_4892_ = l_mkPanicMessageWithDecl(v___x_4891_, v___x_4890_, v___x_4889_, v___x_4888_, v___x_4887_);
return v___x_4892_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2(lean_object* v___x_4893_, lean_object* v_indVal_4894_, lean_object* v___x_4895_, lean_object* v_xs_4896_, lean_object* v_fields1_4897_, lean_object* v_fields2_4898_, lean_object* v___x_4899_, lean_object* v_noConfusionName_4900_, lean_object* v___x_4901_, lean_object* v___x_4902_, lean_object* v___x_4903_, lean_object* v___x_4904_, lean_object* v___x_4905_, lean_object* v_P_4906_, lean_object* v___x_4907_, uint8_t v___x_4908_, lean_object* v_head_4909_, lean_object* v___x_4910_, lean_object* v_recInfo_4911_, lean_object* v_numParams_4912_, lean_object* v_numFields_4913_, lean_object* v___y_4914_, lean_object* v___y_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_){
_start:
{
lean_object* v___y_4920_; lean_object* v___y_4921_; lean_object* v___x_4928_; 
lean_inc_ref(v___x_4893_);
v___x_4928_ = lean_infer_type(v___x_4893_, v___y_4914_, v___y_4915_, v___y_4916_, v___y_4917_);
if (lean_ptr_tag(v___x_4928_) == 0)
{
lean_object* v_a_4929_; lean_object* v___x_4930_; 
v_a_4929_ = lean_ctor_get(v___x_4928_, 0);
lean_inc(v_a_4929_);
lean_dec_ref_known(v___x_4928_, 1);
v___x_4930_ = lean_whnf(v_a_4929_, v___y_4914_, v___y_4915_, v___y_4916_, v___y_4917_);
if (lean_ptr_tag(v___x_4930_) == 0)
{
lean_object* v_a_4931_; lean_object* v_numIndices_4932_; lean_object* v___y_4934_; uint8_t v___x_4951_; 
v_a_4931_ = lean_ctor_get(v___x_4930_, 0);
lean_inc(v_a_4931_);
lean_dec_ref_known(v___x_4930_, 1);
v_numIndices_4932_ = lean_ctor_get(v_indVal_4894_, 2);
v___x_4951_ = lean_nat_dec_eq(v_numIndices_4932_, v___x_4904_);
if (v___x_4951_ == 0)
{
lean_object* v___x_4952_; uint8_t v___x_4953_; 
v___x_4952_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__0, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__0_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__0);
v___x_4953_ = lean_nat_dec_lt(v_numIndices_4932_, v___x_4952_);
if (v___x_4953_ == 0)
{
lean_object* v___x_4954_; lean_object* v___x_4955_; 
lean_dec(v_a_4931_);
v___x_4954_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__4, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__4_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__4);
v___x_4955_ = l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__2(v___x_4954_);
v___y_4934_ = v___x_4955_;
goto v___jp_4933_;
}
else
{
uint64_t v_n_4956_; lean_object* v___x_4957_; 
v_n_4956_ = lean_uint64_of_nat(v_numIndices_4932_);
v___x_4957_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_4956_, v_n_4956_, v_a_4931_);
lean_dec(v_a_4931_);
v___y_4934_ = v___x_4957_;
goto v___jp_4933_;
}
}
else
{
lean_object* v___x_4958_; 
lean_dec(v_a_4931_);
v___x_4958_ = lean_mk_empty_array_with_capacity(v___x_4904_);
v___y_4934_ = v___x_4958_;
goto v___jp_4933_;
}
v___jp_4933_:
{
lean_object* v___x_4935_; 
lean_inc_ref(v___x_4903_);
v___x_4935_ = lean_infer_type(v___x_4903_, v___y_4914_, v___y_4915_, v___y_4916_, v___y_4917_);
if (lean_ptr_tag(v___x_4935_) == 0)
{
lean_object* v_a_4936_; lean_object* v___x_4937_; 
v_a_4936_ = lean_ctor_get(v___x_4935_, 0);
lean_inc(v_a_4936_);
lean_dec_ref_known(v___x_4935_, 1);
v___x_4937_ = lean_whnf(v_a_4936_, v___y_4914_, v___y_4915_, v___y_4916_, v___y_4917_);
if (lean_ptr_tag(v___x_4937_) == 0)
{
lean_object* v_a_4938_; uint8_t v___x_4939_; 
v_a_4938_ = lean_ctor_get(v___x_4937_, 0);
lean_inc(v_a_4938_);
lean_dec_ref_known(v___x_4937_, 1);
v___x_4939_ = lean_nat_dec_eq(v_numIndices_4932_, v___x_4904_);
if (v___x_4939_ == 0)
{
lean_object* v___x_4940_; uint8_t v___x_4941_; 
v___x_4940_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__0, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__0_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__0);
v___x_4941_ = lean_nat_dec_lt(v_numIndices_4932_, v___x_4940_);
if (v___x_4941_ == 0)
{
lean_object* v___x_4942_; lean_object* v___x_4943_; 
lean_dec(v_a_4938_);
v___x_4942_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__4, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__4_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___closed__4);
v___x_4943_ = l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__2(v___x_4942_);
v___y_4920_ = v___y_4934_;
v___y_4921_ = v___x_4943_;
goto v___jp_4919_;
}
else
{
uint64_t v_n_4944_; lean_object* v___x_4945_; 
v_n_4944_ = lean_uint64_of_nat(v_numIndices_4932_);
v___x_4945_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_4944_, v_n_4944_, v_a_4938_);
lean_dec(v_a_4938_);
v___y_4920_ = v___y_4934_;
v___y_4921_ = v___x_4945_;
goto v___jp_4919_;
}
}
else
{
lean_object* v___x_4946_; 
lean_dec(v_a_4938_);
v___x_4946_ = lean_mk_empty_array_with_capacity(v___x_4904_);
v___y_4920_ = v___y_4934_;
v___y_4921_ = v___x_4946_;
goto v___jp_4919_;
}
}
else
{
lean_object* v_a_4947_; uint8_t v_tag_4948_; 
lean_dec_ref(v___y_4934_);
lean_dec(v_numFields_4913_);
lean_dec(v_numParams_4912_);
lean_dec_ref(v_recInfo_4911_);
lean_dec_ref(v___x_4910_);
lean_dec(v_head_4909_);
lean_dec_ref(v___x_4907_);
lean_dec_ref(v_P_4906_);
lean_dec(v___x_4905_);
lean_dec(v___x_4904_);
lean_dec_ref(v___x_4903_);
lean_dec_ref(v___x_4902_);
lean_dec(v___x_4901_);
lean_dec(v_noConfusionName_4900_);
lean_dec_ref(v___x_4899_);
lean_dec_ref(v_fields2_4898_);
lean_dec_ref(v_fields1_4897_);
lean_dec_ref(v_xs_4896_);
lean_dec_ref(v___x_4895_);
lean_dec_ref(v___x_4893_);
v_a_4947_ = lean_ctor_get(v___x_4937_, 0);
lean_inc(v_a_4947_);
lean_dec_ref_known(v___x_4937_, 1);
v_tag_4948_ = 1;
struct lean_results_1 _res = {v_a_4947_, v_tag_4948_};
return _res;
}
}
else
{
lean_object* v_a_4949_; uint8_t v_tag_4950_; 
lean_dec_ref(v___y_4934_);
lean_dec(v_numFields_4913_);
lean_dec(v_numParams_4912_);
lean_dec_ref(v_recInfo_4911_);
lean_dec_ref(v___x_4910_);
lean_dec(v_head_4909_);
lean_dec_ref(v___x_4907_);
lean_dec_ref(v_P_4906_);
lean_dec(v___x_4905_);
lean_dec(v___x_4904_);
lean_dec_ref(v___x_4903_);
lean_dec_ref(v___x_4902_);
lean_dec(v___x_4901_);
lean_dec(v_noConfusionName_4900_);
lean_dec_ref(v___x_4899_);
lean_dec_ref(v_fields2_4898_);
lean_dec_ref(v_fields1_4897_);
lean_dec_ref(v_xs_4896_);
lean_dec_ref(v___x_4895_);
lean_dec_ref(v___x_4893_);
v_a_4949_ = lean_ctor_get(v___x_4935_, 0);
lean_inc(v_a_4949_);
lean_dec_ref_known(v___x_4935_, 1);
v_tag_4950_ = 1;
struct lean_results_1 _res = {v_a_4949_, v_tag_4950_};
return _res;
}
}
}
else
{
lean_object* v_a_4959_; uint8_t v_tag_4960_; 
lean_dec(v_numFields_4913_);
lean_dec(v_numParams_4912_);
lean_dec_ref(v_recInfo_4911_);
lean_dec_ref(v___x_4910_);
lean_dec(v_head_4909_);
lean_dec_ref(v___x_4907_);
lean_dec_ref(v_P_4906_);
lean_dec(v___x_4905_);
lean_dec(v___x_4904_);
lean_dec_ref(v___x_4903_);
lean_dec_ref(v___x_4902_);
lean_dec(v___x_4901_);
lean_dec(v_noConfusionName_4900_);
lean_dec_ref(v___x_4899_);
lean_dec_ref(v_fields2_4898_);
lean_dec_ref(v_fields1_4897_);
lean_dec_ref(v_xs_4896_);
lean_dec_ref(v___x_4895_);
lean_dec_ref(v___x_4893_);
v_a_4959_ = lean_ctor_get(v___x_4930_, 0);
lean_inc(v_a_4959_);
lean_dec_ref_known(v___x_4930_, 1);
v_tag_4960_ = 1;
struct lean_results_1 _res = {v_a_4959_, v_tag_4960_};
return _res;
}
}
else
{
lean_object* v_a_4961_; uint8_t v_tag_4962_; 
lean_dec(v_numFields_4913_);
lean_dec(v_numParams_4912_);
lean_dec_ref(v_recInfo_4911_);
lean_dec_ref(v___x_4910_);
lean_dec(v_head_4909_);
lean_dec_ref(v___x_4907_);
lean_dec_ref(v_P_4906_);
lean_dec(v___x_4905_);
lean_dec(v___x_4904_);
lean_dec_ref(v___x_4903_);
lean_dec_ref(v___x_4902_);
lean_dec(v___x_4901_);
lean_dec(v_noConfusionName_4900_);
lean_dec_ref(v___x_4899_);
lean_dec_ref(v_fields2_4898_);
lean_dec_ref(v_fields1_4897_);
lean_dec_ref(v_xs_4896_);
lean_dec_ref(v___x_4895_);
lean_dec_ref(v___x_4893_);
v_a_4961_ = lean_ctor_get(v___x_4928_, 0);
lean_inc(v_a_4961_);
lean_dec_ref_known(v___x_4928_, 1);
v_tag_4962_ = 1;
struct lean_results_1 _res = {v_a_4961_, v_tag_4962_};
return _res;
}
v___jp_4919_:
{
lean_object* v___x_4922_; lean_object* v___f_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; 
v___x_4922_ = lean_box(v___x_4908_);
lean_inc_ref(v___x_4903_);
lean_inc_ref(v___y_4921_);
lean_inc_ref(v___x_4893_);
lean_inc_ref(v___y_4920_);
v___f_4923_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__1___boxed), 29, 22);
lean_closure_set(v___f_4923_, 0, v___x_4895_);
lean_closure_set(v___f_4923_, 1, v_xs_4896_);
lean_closure_set(v___f_4923_, 2, v_fields1_4897_);
lean_closure_set(v___f_4923_, 3, v_fields2_4898_);
lean_closure_set(v___f_4923_, 4, v___x_4899_);
lean_closure_set(v___f_4923_, 5, v_noConfusionName_4900_);
lean_closure_set(v___f_4923_, 6, v___x_4901_);
lean_closure_set(v___f_4923_, 7, v___y_4920_);
lean_closure_set(v___f_4923_, 8, v___x_4902_);
lean_closure_set(v___f_4923_, 9, v___x_4893_);
lean_closure_set(v___f_4923_, 10, v___y_4921_);
lean_closure_set(v___f_4923_, 11, v___x_4903_);
lean_closure_set(v___f_4923_, 12, v___x_4904_);
lean_closure_set(v___f_4923_, 13, v___x_4905_);
lean_closure_set(v___f_4923_, 14, v_P_4906_);
lean_closure_set(v___f_4923_, 15, v___x_4907_);
lean_closure_set(v___f_4923_, 16, v___x_4922_);
lean_closure_set(v___f_4923_, 17, v_head_4909_);
lean_closure_set(v___f_4923_, 18, v___x_4910_);
lean_closure_set(v___f_4923_, 19, v_recInfo_4911_);
lean_closure_set(v___f_4923_, 20, v_numParams_4912_);
lean_closure_set(v___f_4923_, 21, v_numFields_4913_);
v___x_4924_ = lean_array_push(v___y_4920_, v___x_4893_);
v___x_4925_ = lean_array_push(v___y_4921_, v___x_4903_);
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_withNeededEqTelescope___redArg(v___x_4924_, v___x_4925_, v___f_4923_, v___y_4914_, v___y_4915_, v___y_4916_, v___y_4917_);
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_4963_ = _args[0];
lean_object* v_indVal_4964_ = _args[1];
lean_object* v___x_4965_ = _args[2];
lean_object* v_xs_4966_ = _args[3];
lean_object* v_fields1_4967_ = _args[4];
lean_object* v_fields2_4968_ = _args[5];
lean_object* v___x_4969_ = _args[6];
lean_object* v_noConfusionName_4970_ = _args[7];
lean_object* v___x_4971_ = _args[8];
lean_object* v___x_4972_ = _args[9];
lean_object* v___x_4973_ = _args[10];
lean_object* v___x_4974_ = _args[11];
lean_object* v___x_4975_ = _args[12];
lean_object* v_P_4976_ = _args[13];
lean_object* v___x_4977_ = _args[14];
lean_object* v___x_4978_ = _args[15];
lean_object* v_head_4979_ = _args[16];
lean_object* v___x_4980_ = _args[17];
lean_object* v_recInfo_4981_ = _args[18];
lean_object* v_numParams_4982_ = _args[19];
lean_object* v_numFields_4983_ = _args[20];
lean_object* v___y_4984_ = _args[21];
lean_object* v___y_4985_ = _args[22];
lean_object* v___y_4986_ = _args[23];
lean_object* v___y_4987_ = _args[24];
lean_object* v___y_4988_ = _args[25];
_start:
{
uint8_t v___x_15167__boxed_4989_; lean_object* v_res_4990_; 
v___x_15167__boxed_4989_ = lean_unbox(v___x_4978_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2(v___x_4963_, v_indVal_4964_, v___x_4965_, v_xs_4966_, v_fields1_4967_, v_fields2_4968_, v___x_4969_, v_noConfusionName_4970_, v___x_4971_, v___x_4972_, v___x_4973_, v___x_4974_, v___x_4975_, v_P_4976_, v___x_4977_, v___x_15167__boxed_4989_, v_head_4979_, v___x_4980_, v_recInfo_4981_, v_numParams_4982_, v_numFields_4983_, v___y_4984_, v___y_4985_, v___y_4986_, v___y_4987_);
v_res_4990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4990_, 0, _res.v0);
}
lean_dec(v___y_4987_);
lean_dec_ref(v___y_4986_);
lean_dec(v___y_4985_);
lean_dec_ref(v___y_4984_);
lean_dec_ref(v_indVal_4964_);
return v_res_4990_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__3(lean_object* v___x_4991_, lean_object* v_P_4992_, lean_object* v_xs_4993_, lean_object* v_fields1_4994_, lean_object* v_head_4995_, lean_object* v_tail_4996_, lean_object* v_indVal_4997_, lean_object* v___x_4998_, lean_object* v_noConfusionName_4999_, lean_object* v___x_5000_, lean_object* v___x_5001_, uint8_t v___x_5002_, lean_object* v___x_5003_, lean_object* v_recInfo_5004_, lean_object* v_numParams_5005_, lean_object* v_numFields_5006_, lean_object* v_fields2_5007_, lean_object* v_x_5008_, lean_object* v___y_5009_, lean_object* v___y_5010_, lean_object* v___y_5011_, lean_object* v___y_5012_){
_start:
{
lean_object* v___x_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; lean_object* v___x_5024_; lean_object* v___f_5025_; lean_object* v___x_5026_; 
v___x_5014_ = lean_mk_empty_array_with_capacity(v___x_4991_);
lean_inc_ref(v_P_4992_);
lean_inc_ref(v___x_5014_);
v___x_5015_ = lean_array_push(v___x_5014_, v_P_4992_);
lean_inc_ref_n(v_xs_4993_, 3);
v___x_5016_ = l_Array_append___redArg(v_xs_4993_, v___x_5015_);
v___x_5017_ = l_Array_append___redArg(v___x_5016_, v_fields1_4994_);
v___x_5018_ = l_Array_append___redArg(v___x_5017_, v_fields2_5007_);
lean_inc(v_head_4995_);
v___x_5019_ = l_Lean_mkConst(v_head_4995_, v_tail_4996_);
v___x_5020_ = l_Array_append___redArg(v_xs_4993_, v_fields1_4994_);
lean_inc_ref(v___x_5019_);
v___x_5021_ = l_Lean_mkAppN(v___x_5019_, v___x_5020_);
lean_dec_ref(v___x_5020_);
v___x_5022_ = l_Array_append___redArg(v_xs_4993_, v_fields2_5007_);
v___x_5023_ = l_Lean_mkAppN(v___x_5019_, v___x_5022_);
lean_dec_ref(v___x_5022_);
v___x_5024_ = lean_box(v___x_5002_);
lean_inc_ref(v___x_5018_);
lean_inc_ref(v_fields2_5007_);
v___f_5025_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__2___boxed), 26, 21);
lean_closure_set(v___f_5025_, 0, v___x_5021_);
lean_closure_set(v___f_5025_, 1, v_indVal_4997_);
lean_closure_set(v___f_5025_, 2, v___x_5015_);
lean_closure_set(v___f_5025_, 3, v_xs_4993_);
lean_closure_set(v___f_5025_, 4, v_fields1_4994_);
lean_closure_set(v___f_5025_, 5, v_fields2_5007_);
lean_closure_set(v___f_5025_, 6, v___x_4998_);
lean_closure_set(v___f_5025_, 7, v_noConfusionName_4999_);
lean_closure_set(v___f_5025_, 8, v___x_5000_);
lean_closure_set(v___f_5025_, 9, v___x_5014_);
lean_closure_set(v___f_5025_, 10, v___x_5023_);
lean_closure_set(v___f_5025_, 11, v___x_5001_);
lean_closure_set(v___f_5025_, 12, v___x_4991_);
lean_closure_set(v___f_5025_, 13, v_P_4992_);
lean_closure_set(v___f_5025_, 14, v___x_5018_);
lean_closure_set(v___f_5025_, 15, v___x_5024_);
lean_closure_set(v___f_5025_, 16, v_head_4995_);
lean_closure_set(v___f_5025_, 17, v___x_5003_);
lean_closure_set(v___f_5025_, 18, v_recInfo_5004_);
lean_closure_set(v___f_5025_, 19, v_numParams_5005_);
lean_closure_set(v___f_5025_, 20, v_numFields_5006_);
v___x_5026_ = lean_alloc_closure((void*)(l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp_spec__2___boxed), 8, 3);
lean_closure_set(v___x_5026_, 0, lean_box(0));
lean_closure_set(v___x_5026_, 1, v___x_5018_);
lean_closure_set(v___x_5026_, 2, v___f_5025_);
return l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__2___redArg(v_fields2_5007_, v___x_5026_, v___y_5009_, v___y_5010_, v___y_5011_, v___y_5012_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_5029_ = _args[0];
lean_object* v_P_5030_ = _args[1];
lean_object* v_xs_5031_ = _args[2];
lean_object* v_fields1_5032_ = _args[3];
lean_object* v_head_5033_ = _args[4];
lean_object* v_tail_5034_ = _args[5];
lean_object* v_indVal_5035_ = _args[6];
lean_object* v___x_5036_ = _args[7];
lean_object* v_noConfusionName_5037_ = _args[8];
lean_object* v___x_5038_ = _args[9];
lean_object* v___x_5039_ = _args[10];
lean_object* v___x_5040_ = _args[11];
lean_object* v___x_5041_ = _args[12];
lean_object* v_recInfo_5042_ = _args[13];
lean_object* v_numParams_5043_ = _args[14];
lean_object* v_numFields_5044_ = _args[15];
lean_object* v_fields2_5045_ = _args[16];
lean_object* v_x_5046_ = _args[17];
lean_object* v___y_5047_ = _args[18];
lean_object* v___y_5048_ = _args[19];
lean_object* v___y_5049_ = _args[20];
lean_object* v___y_5050_ = _args[21];
lean_object* v___y_5051_ = _args[22];
_start:
{
uint8_t v___x_15309__boxed_5052_; lean_object* v_res_5053_; 
v___x_15309__boxed_5052_ = lean_unbox(v___x_5040_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__3(v___x_5029_, v_P_5030_, v_xs_5031_, v_fields1_5032_, v_head_5033_, v_tail_5034_, v_indVal_5035_, v___x_5036_, v_noConfusionName_5037_, v___x_5038_, v___x_5039_, v___x_15309__boxed_5052_, v___x_5041_, v_recInfo_5042_, v_numParams_5043_, v_numFields_5044_, v_fields2_5045_, v_x_5046_, v___y_5047_, v___y_5048_, v___y_5049_, v___y_5050_);
v_res_5053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5053_, 0, _res.v0);
}
lean_dec(v___y_5050_);
lean_dec_ref(v___y_5049_);
lean_dec(v___y_5048_);
lean_dec_ref(v___y_5047_);
lean_dec_ref(v_x_5046_);
return v_res_5053_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__4(lean_object* v___x_5054_, lean_object* v_P_5055_, lean_object* v_xs_5056_, lean_object* v_head_5057_, lean_object* v_tail_5058_, lean_object* v_indVal_5059_, lean_object* v___x_5060_, lean_object* v_noConfusionName_5061_, lean_object* v___x_5062_, lean_object* v___x_5063_, uint8_t v___x_5064_, lean_object* v___x_5065_, lean_object* v_recInfo_5066_, lean_object* v_numParams_5067_, lean_object* v_numFields_5068_, lean_object* v_t_5069_, lean_object* v___x_5070_, lean_object* v_fields1_5071_, lean_object* v_x_5072_, lean_object* v___y_5073_, lean_object* v___y_5074_, lean_object* v___y_5075_, lean_object* v___y_5076_){
_start:
{
lean_object* v___x_5078_; lean_object* v___f_5079_; uint8_t v___x_5080_; 
v___x_5078_ = lean_box(v___x_5064_);
v___f_5079_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__3___boxed), 23, 16);
lean_closure_set(v___f_5079_, 0, v___x_5054_);
lean_closure_set(v___f_5079_, 1, v_P_5055_);
lean_closure_set(v___f_5079_, 2, v_xs_5056_);
lean_closure_set(v___f_5079_, 3, v_fields1_5071_);
lean_closure_set(v___f_5079_, 4, v_head_5057_);
lean_closure_set(v___f_5079_, 5, v_tail_5058_);
lean_closure_set(v___f_5079_, 6, v_indVal_5059_);
lean_closure_set(v___f_5079_, 7, v___x_5060_);
lean_closure_set(v___f_5079_, 8, v_noConfusionName_5061_);
lean_closure_set(v___f_5079_, 9, v___x_5062_);
lean_closure_set(v___f_5079_, 10, v___x_5063_);
lean_closure_set(v___f_5079_, 11, v___x_5078_);
lean_closure_set(v___f_5079_, 12, v___x_5065_);
lean_closure_set(v___f_5079_, 13, v_recInfo_5066_);
lean_closure_set(v___f_5079_, 14, v_numParams_5067_);
lean_closure_set(v___f_5079_, 15, v_numFields_5068_);
v___x_5080_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_t_5069_, v___x_5070_, v___f_5079_, v___x_5080_, v___x_5080_, v___y_5073_, v___y_5074_, v___y_5075_, v___y_5076_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__4___boxed(lean_object** _args){
lean_object* v___x_5083_ = _args[0];
lean_object* v_P_5084_ = _args[1];
lean_object* v_xs_5085_ = _args[2];
lean_object* v_head_5086_ = _args[3];
lean_object* v_tail_5087_ = _args[4];
lean_object* v_indVal_5088_ = _args[5];
lean_object* v___x_5089_ = _args[6];
lean_object* v_noConfusionName_5090_ = _args[7];
lean_object* v___x_5091_ = _args[8];
lean_object* v___x_5092_ = _args[9];
lean_object* v___x_5093_ = _args[10];
lean_object* v___x_5094_ = _args[11];
lean_object* v_recInfo_5095_ = _args[12];
lean_object* v_numParams_5096_ = _args[13];
lean_object* v_numFields_5097_ = _args[14];
lean_object* v_t_5098_ = _args[15];
lean_object* v___x_5099_ = _args[16];
lean_object* v_fields1_5100_ = _args[17];
lean_object* v_x_5101_ = _args[18];
lean_object* v___y_5102_ = _args[19];
lean_object* v___y_5103_ = _args[20];
lean_object* v___y_5104_ = _args[21];
lean_object* v___y_5105_ = _args[22];
lean_object* v___y_5106_ = _args[23];
_start:
{
uint8_t v___x_15383__boxed_5107_; lean_object* v_res_5108_; 
v___x_15383__boxed_5107_ = lean_unbox(v___x_5093_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__4(v___x_5083_, v_P_5084_, v_xs_5085_, v_head_5086_, v_tail_5087_, v_indVal_5088_, v___x_5089_, v_noConfusionName_5090_, v___x_5091_, v___x_5092_, v___x_15383__boxed_5107_, v___x_5094_, v_recInfo_5095_, v_numParams_5096_, v_numFields_5097_, v_t_5098_, v___x_5099_, v_fields1_5100_, v_x_5101_, v___y_5102_, v___y_5103_, v___y_5104_, v___y_5105_);
v_res_5108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5108_, 0, _res.v0);
}
lean_dec(v___y_5105_);
lean_dec_ref(v___y_5104_);
lean_dec(v___y_5103_);
lean_dec_ref(v___y_5102_);
lean_dec_ref(v_x_5101_);
return v_res_5108_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__5(lean_object* v_numFields_5109_, lean_object* v___x_5110_, lean_object* v_xs_5111_, lean_object* v_head_5112_, lean_object* v_tail_5113_, lean_object* v_indVal_5114_, lean_object* v___x_5115_, lean_object* v_noConfusionName_5116_, lean_object* v___x_5117_, lean_object* v___x_5118_, uint8_t v___x_5119_, lean_object* v___x_5120_, lean_object* v_recInfo_5121_, lean_object* v_numParams_5122_, lean_object* v_t_5123_, lean_object* v_P_5124_, lean_object* v___y_5125_, lean_object* v___y_5126_, lean_object* v___y_5127_, lean_object* v___y_5128_){
_start:
{
lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v___f_5132_; uint8_t v___x_5133_; 
lean_inc(v_numFields_5109_);
v___x_5130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5130_, 0, v_numFields_5109_);
v___x_5131_ = lean_box(v___x_5119_);
lean_inc_ref(v___x_5130_);
lean_inc_ref(v_t_5123_);
v___f_5132_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__4___boxed), 24, 17);
lean_closure_set(v___f_5132_, 0, v___x_5110_);
lean_closure_set(v___f_5132_, 1, v_P_5124_);
lean_closure_set(v___f_5132_, 2, v_xs_5111_);
lean_closure_set(v___f_5132_, 3, v_head_5112_);
lean_closure_set(v___f_5132_, 4, v_tail_5113_);
lean_closure_set(v___f_5132_, 5, v_indVal_5114_);
lean_closure_set(v___f_5132_, 6, v___x_5115_);
lean_closure_set(v___f_5132_, 7, v_noConfusionName_5116_);
lean_closure_set(v___f_5132_, 8, v___x_5117_);
lean_closure_set(v___f_5132_, 9, v___x_5118_);
lean_closure_set(v___f_5132_, 10, v___x_5131_);
lean_closure_set(v___f_5132_, 11, v___x_5120_);
lean_closure_set(v___f_5132_, 12, v_recInfo_5121_);
lean_closure_set(v___f_5132_, 13, v_numParams_5122_);
lean_closure_set(v___f_5132_, 14, v_numFields_5109_);
lean_closure_set(v___f_5132_, 15, v_t_5123_);
lean_closure_set(v___f_5132_, 16, v___x_5130_);
v___x_5133_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_t_5123_, v___x_5130_, v___f_5132_, v___x_5133_, v___x_5133_, v___y_5125_, v___y_5126_, v___y_5127_, v___y_5128_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__5___boxed(lean_object** _args){
lean_object* v_numFields_5136_ = _args[0];
lean_object* v___x_5137_ = _args[1];
lean_object* v_xs_5138_ = _args[2];
lean_object* v_head_5139_ = _args[3];
lean_object* v_tail_5140_ = _args[4];
lean_object* v_indVal_5141_ = _args[5];
lean_object* v___x_5142_ = _args[6];
lean_object* v_noConfusionName_5143_ = _args[7];
lean_object* v___x_5144_ = _args[8];
lean_object* v___x_5145_ = _args[9];
lean_object* v___x_5146_ = _args[10];
lean_object* v___x_5147_ = _args[11];
lean_object* v_recInfo_5148_ = _args[12];
lean_object* v_numParams_5149_ = _args[13];
lean_object* v_t_5150_ = _args[14];
lean_object* v_P_5151_ = _args[15];
lean_object* v___y_5152_ = _args[16];
lean_object* v___y_5153_ = _args[17];
lean_object* v___y_5154_ = _args[18];
lean_object* v___y_5155_ = _args[19];
lean_object* v___y_5156_ = _args[20];
_start:
{
uint8_t v___x_15440__boxed_5157_; lean_object* v_res_5158_; 
v___x_15440__boxed_5157_ = lean_unbox(v___x_5146_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__5(v_numFields_5136_, v___x_5137_, v_xs_5138_, v_head_5139_, v_tail_5140_, v_indVal_5141_, v___x_5142_, v_noConfusionName_5143_, v___x_5144_, v___x_5145_, v___x_15440__boxed_5157_, v___x_5147_, v_recInfo_5148_, v_numParams_5149_, v_t_5150_, v_P_5151_, v___y_5152_, v___y_5153_, v___y_5154_, v___y_5155_);
v_res_5158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5158_, 0, _res.v0);
}
lean_dec(v___y_5155_);
lean_dec_ref(v___y_5154_);
lean_dec(v___y_5153_);
lean_dec_ref(v___y_5152_);
return v_res_5158_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__6(lean_object* v_numFields_5159_, lean_object* v___x_5160_, lean_object* v_head_5161_, lean_object* v_tail_5162_, lean_object* v_indVal_5163_, lean_object* v___x_5164_, lean_object* v_noConfusionName_5165_, lean_object* v___x_5166_, lean_object* v___x_5167_, uint8_t v___x_5168_, lean_object* v___x_5169_, lean_object* v_recInfo_5170_, lean_object* v_numParams_5171_, lean_object* v_head_5172_, lean_object* v_xs_5173_, lean_object* v_t_5174_, lean_object* v___y_5175_, lean_object* v___y_5176_, lean_object* v___y_5177_, lean_object* v___y_5178_){
_start:
{
lean_object* v___x_5180_; lean_object* v___f_5181_; lean_object* v___x_5182_; lean_object* v___x_5183_; 
v___x_5180_ = lean_box(v___x_5168_);
v___f_5181_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__5___boxed), 21, 15);
lean_closure_set(v___f_5181_, 0, v_numFields_5159_);
lean_closure_set(v___f_5181_, 1, v___x_5160_);
lean_closure_set(v___f_5181_, 2, v_xs_5173_);
lean_closure_set(v___f_5181_, 3, v_head_5161_);
lean_closure_set(v___f_5181_, 4, v_tail_5162_);
lean_closure_set(v___f_5181_, 5, v_indVal_5163_);
lean_closure_set(v___f_5181_, 6, v___x_5164_);
lean_closure_set(v___f_5181_, 7, v_noConfusionName_5165_);
lean_closure_set(v___f_5181_, 8, v___x_5166_);
lean_closure_set(v___f_5181_, 9, v___x_5167_);
lean_closure_set(v___f_5181_, 10, v___x_5180_);
lean_closure_set(v___f_5181_, 11, v___x_5169_);
lean_closure_set(v___f_5181_, 12, v_recInfo_5170_);
lean_closure_set(v___f_5181_, 13, v_numParams_5171_);
lean_closure_set(v___f_5181_, 14, v_t_5174_);
v___x_5182_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__1));
v___x_5183_ = l_Lean_Expr_sort___override(v_head_5172_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_5182_, v___x_5183_, v___f_5181_, v___y_5175_, v___y_5176_, v___y_5177_, v___y_5178_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_numFields_5186_ = _args[0];
lean_object* v___x_5187_ = _args[1];
lean_object* v_head_5188_ = _args[2];
lean_object* v_tail_5189_ = _args[3];
lean_object* v_indVal_5190_ = _args[4];
lean_object* v___x_5191_ = _args[5];
lean_object* v_noConfusionName_5192_ = _args[6];
lean_object* v___x_5193_ = _args[7];
lean_object* v___x_5194_ = _args[8];
lean_object* v___x_5195_ = _args[9];
lean_object* v___x_5196_ = _args[10];
lean_object* v_recInfo_5197_ = _args[11];
lean_object* v_numParams_5198_ = _args[12];
lean_object* v_head_5199_ = _args[13];
lean_object* v_xs_5200_ = _args[14];
lean_object* v_t_5201_ = _args[15];
lean_object* v___y_5202_ = _args[16];
lean_object* v___y_5203_ = _args[17];
lean_object* v___y_5204_ = _args[18];
lean_object* v___y_5205_ = _args[19];
lean_object* v___y_5206_ = _args[20];
_start:
{
uint8_t v___x_15496__boxed_5207_; lean_object* v_res_5208_; 
v___x_15496__boxed_5207_ = lean_unbox(v___x_5195_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__6(v_numFields_5186_, v___x_5187_, v_head_5188_, v_tail_5189_, v_indVal_5190_, v___x_5191_, v_noConfusionName_5192_, v___x_5193_, v___x_5194_, v___x_15496__boxed_5207_, v___x_5196_, v_recInfo_5197_, v_numParams_5198_, v_head_5199_, v_xs_5200_, v_t_5201_, v___y_5202_, v___y_5203_, v___y_5204_, v___y_5205_);
v_res_5208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5208_, 0, _res.v0);
}
lean_dec(v___y_5205_);
lean_dec_ref(v___y_5204_);
lean_dec(v___y_5203_);
lean_dec_ref(v___y_5202_);
return v_res_5208_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg(lean_object* v_tail_5209_, lean_object* v_indVal_5210_, lean_object* v_noConfusionName_5211_, lean_object* v___x_5212_, lean_object* v_recInfo_5213_, lean_object* v_head_5214_, lean_object* v_as_x27_5215_, lean_object* v_b_5216_, lean_object* v___y_5217_, lean_object* v___y_5218_, lean_object* v___y_5219_, lean_object* v___y_5220_){
_start:
{
if (!lean_is_scalar(v_as_x27_5215_))
{
lean_object* v_head_5223_; lean_object* v_tail_5224_; lean_object* v_array_5225_; lean_object* v_start_5226_; lean_object* v_stop_5227_; uint8_t v___x_5228_; 
v_head_5223_ = lean_ctor_get(v_as_x27_5215_, 0);
v_tail_5224_ = lean_ctor_get(v_as_x27_5215_, 1);
v_array_5225_ = lean_ctor_get(v_b_5216_, 0);
v_start_5226_ = lean_ctor_get(v_b_5216_, 1);
v_stop_5227_ = lean_ctor_get(v_b_5216_, 2);
v___x_5228_ = lean_nat_dec_lt(v_start_5226_, v_stop_5227_);
if (v___x_5228_ == 0)
{
uint8_t v_tag_5229_; 
lean_dec(v_head_5214_);
lean_dec_ref(v_recInfo_5213_);
lean_dec(v___x_5212_);
lean_dec(v_noConfusionName_5211_);
lean_dec_ref(v_indVal_5210_);
lean_dec(v_tail_5209_);
v_tag_5229_ = 0;
struct lean_results_1 _res = {v_b_5216_, v_tag_5229_};
return _res;
}
else
{
lean_object* v___x_5231_; uint8_t v_isShared_5232_; uint8_t v_isSharedCheck_5260_; 
lean_inc(v_stop_5227_);
lean_inc(v_start_5226_);
lean_inc_ref(v_array_5225_);
v_isSharedCheck_5260_ = !lean_is_exclusive(v_b_5216_);
if (v_isSharedCheck_5260_ == 0)
{
lean_object* v_unused_5261_; lean_object* v_unused_5262_; lean_object* v_unused_5263_; 
v_unused_5261_ = lean_ctor_get(v_b_5216_, 2);
lean_dec(v_unused_5261_);
v_unused_5262_ = lean_ctor_get(v_b_5216_, 1);
lean_dec(v_unused_5262_);
v_unused_5263_ = lean_ctor_get(v_b_5216_, 0);
lean_dec(v_unused_5263_);
v___x_5231_ = v_b_5216_;
v_isShared_5232_ = v_isSharedCheck_5260_;
goto v_resetjp_5230_;
}
else
{
lean_dec(v_b_5216_);
v___x_5231_ = lean_box(0);
v_isShared_5232_ = v_isSharedCheck_5260_;
goto v_resetjp_5230_;
}
v_resetjp_5230_:
{
lean_object* v___x_5233_; lean_object* v___x_5234_; lean_object* v___x_5235_; lean_object* v___x_5236_; lean_object* v___x_5238_; 
v___x_5233_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__0));
v___x_5234_ = lean_array_fget(v_array_5225_, v_start_5226_);
v___x_5235_ = lean_unsigned_to_nat(1u);
v___x_5236_ = lean_nat_add(v_start_5226_, v___x_5235_);
lean_dec(v_start_5226_);
if (v_isShared_5232_ == 0)
{
lean_ctor_set(v___x_5231_, 1, v___x_5236_);
v___x_5238_ = v___x_5231_;
goto v_reusejp_5237_;
}
else
{
lean_object* v_reuseFailAlloc_5259_; 
v_reuseFailAlloc_5259_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5259_, 0, v_array_5225_);
lean_ctor_set(v_reuseFailAlloc_5259_, 1, v___x_5236_);
lean_ctor_set(v_reuseFailAlloc_5259_, 2, v_stop_5227_);
v___x_5238_ = v_reuseFailAlloc_5259_;
goto v_reusejp_5237_;
}
v_reusejp_5237_:
{
lean_object* v___y_5239_; uint8_t v___y_5240_; 
lean_inc(v_head_5223_);
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0(v_head_5223_, v___y_5217_, v___y_5218_, v___y_5219_, v___y_5220_);
v___y_5239_ = _res.v0;
v___y_5240_ = _res.v1;
}
if (v___y_5240_ == 0)
{
lean_object* v_toConstantVal_5241_; lean_object* v_numParams_5242_; lean_object* v_numFields_5243_; lean_object* v___x_5244_; uint8_t v___x_5245_; 
v_toConstantVal_5241_ = lean_ctor_get(v___y_5239_, 0);
lean_inc_ref(v_toConstantVal_5241_);
v_numParams_5242_ = lean_ctor_get(v___y_5239_, 3);
lean_inc(v_numParams_5242_);
v_numFields_5243_ = lean_ctor_get(v___y_5239_, 4);
lean_inc(v_numFields_5243_);
lean_dec(v___y_5239_);
v___x_5244_ = lean_unsigned_to_nat(0u);
v___x_5245_ = lean_nat_dec_lt(v___x_5244_, v_numFields_5243_);
if (v___x_5245_ == 0)
{
lean_dec(v_numFields_5243_);
lean_dec(v_numParams_5242_);
lean_dec_ref(v_toConstantVal_5241_);
lean_dec(v___x_5234_);
v_as_x27_5215_ = v_tail_5224_;
v_b_5216_ = v___x_5238_;
goto _start;
}
else
{
lean_object* v_type_5248_; lean_object* v___x_5249_; lean_object* v___f_5250_; lean_object* v___x_5251_; uint8_t v___x_5252_; lean_object* v___y_5253_; uint8_t v___y_5254_; 
v_type_5248_ = lean_ctor_get(v_toConstantVal_5241_, 2);
lean_inc_ref(v_type_5248_);
lean_dec_ref(v_toConstantVal_5241_);
v___x_5249_ = lean_box(v___x_5245_);
lean_inc(v_head_5214_);
lean_inc(v_numParams_5242_);
lean_inc_ref(v_recInfo_5213_);
lean_inc(v___x_5212_);
lean_inc(v_noConfusionName_5211_);
lean_inc_ref(v_indVal_5210_);
lean_inc(v_tail_5209_);
lean_inc(v_head_5223_);
v___f_5250_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___lam__6___boxed), 21, 14);
lean_closure_set(v___f_5250_, 0, v_numFields_5243_);
lean_closure_set(v___f_5250_, 1, v___x_5235_);
lean_closure_set(v___f_5250_, 2, v_head_5223_);
lean_closure_set(v___f_5250_, 3, v_tail_5209_);
lean_closure_set(v___f_5250_, 4, v_indVal_5210_);
lean_closure_set(v___f_5250_, 5, v___x_5234_);
lean_closure_set(v___f_5250_, 6, v_noConfusionName_5211_);
lean_closure_set(v___f_5250_, 7, v___x_5212_);
lean_closure_set(v___f_5250_, 8, v___x_5244_);
lean_closure_set(v___f_5250_, 9, v___x_5249_);
lean_closure_set(v___f_5250_, 10, v___x_5233_);
lean_closure_set(v___f_5250_, 11, v_recInfo_5213_);
lean_closure_set(v___f_5250_, 12, v_numParams_5242_);
lean_closure_set(v___f_5250_, 13, v_head_5214_);
v___x_5251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5251_, 0, v_numParams_5242_);
v___x_5252_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__4___redArg(v_type_5248_, v___x_5251_, v___f_5250_, v___x_5252_, v___x_5252_, v___y_5217_, v___y_5218_, v___y_5219_, v___y_5220_);
v___y_5253_ = _res.v0;
v___y_5254_ = _res.v1;
}
if (v___y_5254_ == 0)
{
lean_dec(v___y_5253_);
v_as_x27_5215_ = v_tail_5224_;
v_b_5216_ = v___x_5238_;
goto _start;
}
else
{
uint8_t v_tag_5257_; 
lean_dec_ref(v___x_5238_);
lean_dec(v_head_5214_);
lean_dec_ref(v_recInfo_5213_);
lean_dec(v___x_5212_);
lean_dec(v_noConfusionName_5211_);
lean_dec_ref(v_indVal_5210_);
lean_dec(v_tail_5209_);
v_tag_5257_ = 1;
struct lean_results_1 _res = {v___y_5253_, v_tag_5257_};
return _res;
}
}
}
else
{
uint8_t v_tag_5258_; 
lean_dec_ref(v___x_5238_);
lean_dec(v___x_5234_);
lean_dec(v_head_5214_);
lean_dec_ref(v_recInfo_5213_);
lean_dec(v___x_5212_);
lean_dec(v_noConfusionName_5211_);
lean_dec_ref(v_indVal_5210_);
lean_dec(v_tail_5209_);
v_tag_5258_ = 1;
struct lean_results_1 _res = {v___y_5239_, v_tag_5258_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_5222_; 
lean_dec(v_head_5214_);
lean_dec_ref(v_recInfo_5213_);
lean_dec(v___x_5212_);
lean_dec(v_noConfusionName_5211_);
lean_dec_ref(v_indVal_5210_);
lean_dec(v_tail_5209_);
v_tag_5222_ = 0;
struct lean_results_1 _res = {v_b_5216_, v_tag_5222_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg___boxed(lean_object* v_tail_5264_, lean_object* v_indVal_5265_, lean_object* v_noConfusionName_5266_, lean_object* v___x_5267_, lean_object* v_recInfo_5268_, lean_object* v_head_5269_, lean_object* v_as_x27_5270_, lean_object* v_b_5271_, lean_object* v___y_5272_, lean_object* v___y_5273_, lean_object* v___y_5274_, lean_object* v___y_5275_, lean_object* v___y_5276_){
_start:
{
lean_object* v_res_5277_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg(v_tail_5264_, v_indVal_5265_, v_noConfusionName_5266_, v___x_5267_, v_recInfo_5268_, v_head_5269_, v_as_x27_5270_, v_b_5271_, v___y_5272_, v___y_5273_, v___y_5274_, v___y_5275_);
v_res_5277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5277_, 0, _res.v0);
}
lean_dec(v___y_5275_);
lean_dec_ref(v___y_5274_);
lean_dec(v___y_5273_);
lean_dec_ref(v___y_5272_);
lean_dec(v_as_x27_5270_);
return v_res_5277_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__1(void){
_start:
{
lean_object* v___x_5279_; lean_object* v___x_5280_; 
v___x_5279_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__0));
v___x_5280_ = l_Lean_stringToMessageData(v___x_5279_);
return v___x_5280_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors(lean_object* v_indVal_5281_, lean_object* v_recInfo_5282_, lean_object* v_ctorArgs_5283_, lean_object* v_a_5284_, lean_object* v_a_5285_, lean_object* v_a_5286_, lean_object* v_a_5287_){
_start:
{
lean_object* v_name_5289_; lean_object* v_levelParams_5290_; lean_object* v___x_5291_; lean_object* v___x_5292_; 
v_name_5289_ = lean_ctor_get(v_recInfo_5282_, 0);
v_levelParams_5290_ = lean_ctor_get(v_recInfo_5282_, 1);
v___x_5291_ = lean_box(0);
lean_inc(v_levelParams_5290_);
v___x_5292_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__1(v_levelParams_5290_, v___x_5291_);
if (lean_obj_tag(v___x_5292_) == 1)
{
lean_object* v_toConstantVal_5293_; lean_object* v_head_5294_; lean_object* v_tail_5295_; lean_object* v_ctors_5296_; lean_object* v_name_5297_; lean_object* v___x_5298_; lean_object* v_noConfusionName_5299_; lean_object* v___x_5300_; lean_object* v___x_5301_; lean_object* v___x_5302_; lean_object* v___y_5303_; uint8_t v___y_5304_; 
v_toConstantVal_5293_ = lean_ctor_get(v_indVal_5281_, 0);
v_head_5294_ = lean_ctor_get(v___x_5292_, 0);
lean_inc(v_head_5294_);
v_tail_5295_ = lean_ctor_get(v___x_5292_, 1);
lean_inc(v_tail_5295_);
v_ctors_5296_ = lean_ctor_get(v_indVal_5281_, 4);
lean_inc(v_ctors_5296_);
v_name_5297_ = lean_ctor_get(v_toConstantVal_5293_, 0);
v___x_5298_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__0));
lean_inc(v_name_5297_);
v_noConfusionName_5299_ = l_Lean_Name_str___override(v_name_5297_, v___x_5298_);
v___x_5300_ = lean_unsigned_to_nat(0u);
v___x_5301_ = lean_array_get_size(v_ctorArgs_5283_);
v___x_5302_ = l_Array_toSubarray___redArg(v_ctorArgs_5283_, v___x_5300_, v___x_5301_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg(v_tail_5295_, v_indVal_5281_, v_noConfusionName_5299_, v___x_5292_, v_recInfo_5282_, v_head_5294_, v_ctors_5296_, v___x_5302_, v_a_5284_, v_a_5285_, v_a_5286_, v_a_5287_);
v___y_5303_ = _res.v0;
v___y_5304_ = _res.v1;
}
lean_dec(v_ctors_5296_);
if (v___y_5304_ == 0)
{
lean_object* v___x_5305_; uint8_t v_tag_5306_; 
lean_dec(v___y_5303_);
v___x_5305_ = lean_box(0);
v_tag_5306_ = 0;
struct lean_results_1 _res = {v___x_5305_, v_tag_5306_};
return _res;
}
else
{
uint8_t v_tag_5307_; 
v_tag_5307_ = 1;
struct lean_results_1 _res = {v___y_5303_, v_tag_5307_};
return _res;
}
}
else
{
lean_object* v___x_5308_; lean_object* v___x_5309_; lean_object* v___x_5310_; 
lean_inc(v_name_5289_);
lean_dec(v___x_5292_);
lean_dec_ref(v_ctorArgs_5283_);
lean_dec_ref(v_recInfo_5282_);
lean_dec_ref(v_indVal_5281_);
v___x_5308_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__1, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__1_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__1);
v___x_5309_ = l_Lean_MessageData_ofName(v_name_5289_);
v___x_5310_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5310_, 0, v___x_5308_);
lean_ctor_set(v___x_5310_, 1, v___x_5309_);
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg(v___x_5310_, v_a_5284_, v_a_5285_, v_a_5286_, v_a_5287_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___boxed(lean_object* v_indVal_5313_, lean_object* v_recInfo_5314_, lean_object* v_ctorArgs_5315_, lean_object* v_a_5316_, lean_object* v_a_5317_, lean_object* v_a_5318_, lean_object* v_a_5319_, lean_object* v_a_5320_){
_start:
{
lean_object* v_res_5321_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors(v_indVal_5313_, v_recInfo_5314_, v_ctorArgs_5315_, v_a_5316_, v_a_5317_, v_a_5318_, v_a_5319_);
v_res_5321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5321_, 0, _res.v0);
}
lean_dec(v_a_5319_);
lean_dec_ref(v_a_5318_);
lean_dec(v_a_5317_);
lean_dec_ref(v_a_5316_);
return v_res_5321_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0(lean_object* v_range_5322_, lean_object* v_b_5323_, lean_object* v_i_5324_, lean_object* v_hs_5325_, lean_object* v_hl_5326_, lean_object* v___y_5327_, lean_object* v___y_5328_, lean_object* v___y_5329_, lean_object* v___y_5330_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___redArg(v_range_5322_, v_b_5323_, v_i_5324_, v___y_5327_, v___y_5328_, v___y_5329_, v___y_5330_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0___boxed(lean_object* v_range_5334_, lean_object* v_b_5335_, lean_object* v_i_5336_, lean_object* v_hs_5337_, lean_object* v_hl_5338_, lean_object* v___y_5339_, lean_object* v___y_5340_, lean_object* v___y_5341_, lean_object* v___y_5342_, lean_object* v___y_5343_){
_start:
{
lean_object* v_res_5344_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__0(v_range_5334_, v_b_5335_, v_i_5336_, v_hs_5337_, v_hl_5338_, v___y_5339_, v___y_5340_, v___y_5341_, v___y_5342_);
v_res_5344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5344_, 0, _res.v0);
}
lean_dec(v___y_5342_);
lean_dec_ref(v___y_5341_);
lean_dec(v___y_5340_);
lean_dec_ref(v___y_5339_);
lean_dec_ref(v_range_5334_);
return v_res_5344_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3(lean_object* v_tail_5345_, lean_object* v_indVal_5346_, lean_object* v_noConfusionName_5347_, lean_object* v___x_5348_, lean_object* v_recInfo_5349_, lean_object* v_head_5350_, lean_object* v_as_5351_, lean_object* v_as_x27_5352_, lean_object* v_b_5353_, lean_object* v_a_5354_, lean_object* v___y_5355_, lean_object* v___y_5356_, lean_object* v___y_5357_, lean_object* v___y_5358_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___redArg(v_tail_5345_, v_indVal_5346_, v_noConfusionName_5347_, v___x_5348_, v_recInfo_5349_, v_head_5350_, v_as_x27_5352_, v_b_5353_, v___y_5355_, v___y_5356_, v___y_5357_, v___y_5358_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3___boxed(lean_object* v_tail_5362_, lean_object* v_indVal_5363_, lean_object* v_noConfusionName_5364_, lean_object* v___x_5365_, lean_object* v_recInfo_5366_, lean_object* v_head_5367_, lean_object* v_as_5368_, lean_object* v_as_x27_5369_, lean_object* v_b_5370_, lean_object* v_a_5371_, lean_object* v___y_5372_, lean_object* v___y_5373_, lean_object* v___y_5374_, lean_object* v___y_5375_, lean_object* v___y_5376_){
_start:
{
lean_object* v_res_5377_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors_spec__3(v_tail_5362_, v_indVal_5363_, v_noConfusionName_5364_, v___x_5365_, v_recInfo_5366_, v_head_5367_, v_as_5368_, v_as_x27_5369_, v_b_5370_, v_a_5371_, v___y_5372_, v___y_5373_, v___y_5374_, v___y_5375_);
v_res_5377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5377_, 0, _res.v0);
}
lean_dec(v___y_5375_);
lean_dec_ref(v___y_5374_);
lean_dec(v___y_5373_);
lean_dec_ref(v___y_5372_);
lean_dec(v_as_x27_5369_);
lean_dec(v_as_5368_);
return v_res_5377_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__1(lean_object* v_P_5378_, size_t v_sz_5379_, size_t v_i_5380_, lean_object* v_bs_5381_, lean_object* v___y_5382_, lean_object* v___y_5383_, lean_object* v___y_5384_, lean_object* v___y_5385_){
_start:
{
uint8_t v___x_5387_; 
v___x_5387_ = lean_usize_dec_lt(v_i_5380_, v_sz_5379_);
if (v___x_5387_ == 0)
{
uint8_t v_tag_5388_; 
lean_dec_ref(v_P_5378_);
v_tag_5388_ = 0;
struct lean_results_1 _res = {v_bs_5381_, v_tag_5388_};
return _res;
}
else
{
lean_object* v_v_5389_; lean_object* v___x_5390_; lean_object* v_bs_x27_5391_; lean_object* v___y_5392_; uint8_t v___y_5393_; 
v_v_5389_ = lean_array_uget(v_bs_5381_, v_i_5380_);
v___x_5390_ = lean_unsigned_to_nat(0u);
v_bs_x27_5391_ = lean_array_uset(v_bs_5381_, v_i_5380_, v___x_5390_);
lean_inc_ref(v_P_5378_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg(v_P_5378_, v_v_5389_, v___y_5382_, v___y_5383_, v___y_5384_, v___y_5385_);
v___y_5392_ = _res.v0;
v___y_5393_ = _res.v1;
}
if (v___y_5393_ == 0)
{
size_t v___x_5394_; size_t v___x_5395_; lean_object* v___x_5396_; 
v___x_5394_ = ((size_t)1ULL);
v___x_5395_ = lean_usize_add(v_i_5380_, v___x_5394_);
v___x_5396_ = lean_array_uset(v_bs_x27_5391_, v_i_5380_, v___y_5392_);
v_i_5380_ = v___x_5395_;
v_bs_5381_ = v___x_5396_;
goto _start;
}
else
{
uint8_t v_tag_5399_; 
lean_dec_ref(v_bs_x27_5391_);
lean_dec_ref(v_P_5378_);
v_tag_5399_ = 1;
struct lean_results_1 _res = {v___y_5392_, v_tag_5399_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__1___boxed(lean_object* v_P_5400_, lean_object* v_sz_5401_, lean_object* v_i_5402_, lean_object* v_bs_5403_, lean_object* v___y_5404_, lean_object* v___y_5405_, lean_object* v___y_5406_, lean_object* v___y_5407_, lean_object* v___y_5408_){
_start:
{
size_t v_sz_boxed_5409_; size_t v_i_boxed_5410_; lean_object* v_res_5411_; 
v_sz_boxed_5409_ = lean_unbox_usize(v_sz_5401_);
lean_dec(v_sz_5401_);
v_i_boxed_5410_ = lean_unbox_usize(v_i_5402_);
lean_dec(v_i_5402_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__1(v_P_5400_, v_sz_boxed_5409_, v_i_boxed_5410_, v_bs_5403_, v___y_5404_, v___y_5405_, v___y_5406_, v___y_5407_);
v_res_5411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5411_, 0, _res.v0);
}
lean_dec(v___y_5407_);
lean_dec_ref(v___y_5406_);
lean_dec(v___y_5405_);
lean_dec_ref(v___y_5404_);
return v_res_5411_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore___lam__0(lean_object* v_val_5412_, lean_object* v_P_5413_, lean_object* v___y_5414_, lean_object* v___y_5415_, lean_object* v___y_5416_, lean_object* v___y_5417_){
_start:
{
lean_object* v_ctors_5419_; lean_object* v___x_5420_; size_t v_sz_5421_; size_t v___x_5422_; 
v_ctors_5419_ = lean_ctor_get(v_val_5412_, 4);
lean_inc(v_ctors_5419_);
lean_dec_ref(v_val_5412_);
v___x_5420_ = lean_array_mk(v_ctors_5419_);
v_sz_5421_ = lean_array_size(v___x_5420_);
v___x_5422_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__1(v_P_5413_, v_sz_5421_, v___x_5422_, v___x_5420_, v___y_5414_, v___y_5415_, v___y_5416_, v___y_5417_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore___lam__0___boxed(lean_object* v_val_5425_, lean_object* v_P_5426_, lean_object* v___y_5427_, lean_object* v___y_5428_, lean_object* v___y_5429_, lean_object* v___y_5430_, lean_object* v___y_5431_){
_start:
{
lean_object* v_res_5432_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore___lam__0(v_val_5425_, v_P_5426_, v___y_5427_, v___y_5428_, v___y_5429_, v___y_5430_);
v_res_5432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5432_, 0, _res.v0);
}
lean_dec(v___y_5430_);
lean_dec_ref(v___y_5429_);
lean_dec(v___y_5428_);
lean_dec_ref(v___y_5427_);
return v_res_5432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__0(lean_object* v_constName_5433_, lean_object* v___y_5434_, lean_object* v___y_5435_, lean_object* v___y_5436_, lean_object* v___y_5437_){
_start:
{
lean_object* v___x_5439_; lean_object* v_env_5440_; uint8_t v___x_5441_; lean_object* v___x_5442_; 
v___x_5439_ = lean_st_ref_get(v___y_5437_);
v_env_5440_ = lean_ctor_get(v___x_5439_, 0);
lean_inc_ref(v_env_5440_);
lean_dec(v___x_5439_);
v___x_5441_ = 0;
v___x_5442_ = l_Lean_Environment_find_x3f(v_env_5440_, v_constName_5433_, v___x_5441_);
lean_dec_ref(v_env_5440_);
if (!lean_is_scalar(v___x_5442_))
{
lean_object* v_val_5445_; uint8_t v_tag_5446_; 
lean_dec(v_constName_5433_);
v_val_5445_ = lean_ctor_get(v___x_5442_, 0);
lean_inc(v_val_5445_);
lean_dec_ref_known(v___x_5442_, 1);
v_tag_5446_ = 0;
struct lean_results_1 _res = {v_val_5445_, v_tag_5446_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0_spec__0___redArg(v_constName_5433_, v___y_5434_, v___y_5435_, v___y_5436_, v___y_5437_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__0___boxed(lean_object* v_constName_5447_, lean_object* v___y_5448_, lean_object* v___y_5449_, lean_object* v___y_5450_, lean_object* v___y_5451_, lean_object* v___y_5452_){
_start:
{
lean_object* v_res_5453_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__0(v_constName_5447_, v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_);
v_res_5453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5453_, 0, _res.v0);
}
lean_dec(v___y_5451_);
lean_dec_ref(v___y_5450_);
lean_dec(v___y_5449_);
lean_dec_ref(v___y_5448_);
return v_res_5453_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__2(lean_object* v_declName_5454_, lean_object* v___y_5455_, lean_object* v___y_5456_, lean_object* v___y_5457_, lean_object* v___y_5458_){
_start:
{
lean_object* v___y_5460_; uint8_t v___y_5461_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__0(v_declName_5454_, v___y_5455_, v___y_5456_, v___y_5457_, v___y_5458_);
v___y_5460_ = _res.v0;
v___y_5461_ = _res.v1;
}
if (v___y_5461_ == 0)
{
if (lean_obj_tag(v___y_5460_) == 5)
{
lean_object* v_val_5462_; uint8_t v_hasLargeElim_5463_; uint8_t v_tag_5464_; lean_object* v___x_5465_; 
v_val_5462_ = lean_ctor_get(v___y_5460_, 0);
lean_inc_ref(v_val_5462_);
lean_dec_ref_known(v___y_5460_, 1);
v_hasLargeElim_5463_ = lean_ctor_get_uint8(v_val_5462_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_5462_);
v_tag_5464_ = 0;
v___x_5465_ = lean_box(v_hasLargeElim_5463_);
struct lean_results_1 _res = {v___x_5465_, v_tag_5464_};
return _res;
}
else
{
uint8_t v___x_5466_; uint8_t v_tag_5467_; lean_object* v___x_5468_; 
lean_dec(v___y_5460_);
v___x_5466_ = 0;
v_tag_5467_ = 0;
v___x_5468_ = lean_box(v___x_5466_);
struct lean_results_1 _res = {v___x_5468_, v_tag_5467_};
return _res;
}
}
else
{
uint8_t v_tag_5469_; 
v_tag_5469_ = 1;
struct lean_results_1 _res = {v___y_5460_, v_tag_5469_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__2___boxed(lean_object* v_declName_5470_, lean_object* v___y_5471_, lean_object* v___y_5472_, lean_object* v___y_5473_, lean_object* v___y_5474_, lean_object* v___y_5475_){
_start:
{
lean_object* v_res_5476_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__2(v_declName_5470_, v___y_5471_, v___y_5472_, v___y_5473_, v___y_5474_);
v_res_5476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5476_, 0, _res.v0);
}
lean_dec(v___y_5474_);
lean_dec_ref(v___y_5473_);
lean_dec(v___y_5472_);
lean_dec_ref(v___y_5471_);
return v_res_5476_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore(lean_object* v_declName_5477_, lean_object* v_a_5478_, lean_object* v_a_5479_, lean_object* v_a_5480_, lean_object* v_a_5481_){
_start:
{
lean_object* v___y_5483_; uint8_t v___y_5484_; 
lean_inc(v_declName_5477_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__0(v_declName_5477_, v_a_5478_, v_a_5479_, v_a_5480_, v_a_5481_);
v___y_5483_ = _res.v0;
v___y_5484_ = _res.v1;
}
if (v___y_5484_ == 0)
{
if (lean_obj_tag(v___y_5483_) == 5)
{
lean_object* v_val_5485_; lean_object* v___f_5486_; lean_object* v___y_5487_; uint8_t v___y_5488_; 
v_val_5485_ = lean_ctor_get(v___y_5483_, 0);
lean_inc_ref_n(v_val_5485_, 2);
lean_dec_ref_known(v___y_5483_, 1);
v___f_5486_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore___lam__0___boxed), 7, 1);
lean_closure_set(v___f_5486_, 0, v_val_5485_);
lean_inc(v_declName_5477_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__2(v_declName_5477_, v_a_5478_, v_a_5479_, v_a_5480_, v_a_5481_);
v___y_5487_ = _res.v0;
v___y_5488_ = _res.v1;
}
if (v___y_5488_ == 0)
{
uint8_t v___x_5489_; 
v___x_5489_ = lean_unbox(v___y_5487_);
lean_dec(v___y_5487_);
if (v___x_5489_ == 0)
{
lean_object* v___x_5490_; uint8_t v_tag_5491_; 
lean_dec_ref(v___f_5486_);
lean_dec_ref(v_val_5485_);
lean_dec(v_declName_5477_);
v___x_5490_ = lean_box(0);
v_tag_5491_ = 0;
struct lean_results_1 _res = {v___x_5490_, v_tag_5491_};
return _res;
}
else
{
lean_object* v_toConstantVal_5492_; lean_object* v_type_5493_; lean_object* v___y_5494_; uint8_t v___y_5495_; 
v_toConstantVal_5492_ = lean_ctor_get(v_val_5485_, 0);
v_type_5493_ = lean_ctor_get(v_toConstantVal_5492_, 2);
lean_inc_ref(v_type_5493_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_5493_, v_a_5478_, v_a_5479_, v_a_5480_, v_a_5481_);
v___y_5494_ = _res.v0;
v___y_5495_ = _res.v1;
}
if (v___y_5495_ == 0)
{
uint8_t v___x_5496_; 
v___x_5496_ = lean_unbox(v___y_5494_);
lean_dec(v___y_5494_);
if (v___x_5496_ == 0)
{
lean_object* v___x_5497_; lean_object* v___y_5498_; uint8_t v___y_5499_; 
v___x_5497_ = l_Lean_mkRecName(v_declName_5477_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__0(v___x_5497_, v_a_5478_, v_a_5479_, v_a_5480_, v_a_5481_);
v___y_5498_ = _res.v0;
v___y_5499_ = _res.v1;
}
if (v___y_5499_ == 0)
{
lean_object* v_levelParams_5500_; 
v_levelParams_5500_ = lean_ctor_get(v___y_5498_, 1);
if (lean_obj_tag(v_levelParams_5500_) == 1)
{
lean_object* v_head_5501_; lean_object* v___x_5502_; lean_object* v___x_5503_; lean_object* v___x_5504_; lean_object* v___y_5505_; uint8_t v___y_5506_; 
v_head_5501_ = lean_ctor_get(v_levelParams_5500_, 0);
v___x_5502_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__1));
lean_inc(v_head_5501_);
v___x_5503_ = l_Lean_mkLevelParam(v_head_5501_);
v___x_5504_ = l_Lean_mkSort(v___x_5503_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_5502_, v___x_5504_, v___f_5486_, v_a_5478_, v_a_5479_, v_a_5480_, v_a_5481_);
v___y_5505_ = _res.v0;
v___y_5506_ = _res.v1;
}
if (v___y_5506_ == 0)
{
lean_object* v___y_5507_; uint8_t v___y_5508_; 
lean_inc(v___y_5505_);
lean_inc_ref(v_val_5485_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType(v_val_5485_, v___y_5505_, v_a_5478_, v_a_5479_, v_a_5480_, v_a_5481_);
v___y_5507_ = _res.v0;
v___y_5508_ = _res.v1;
}
if (v___y_5508_ == 0)
{
lean_object* v___y_5509_; uint8_t v___y_5510_; 
lean_dec(v___y_5507_);
lean_inc(v___y_5505_);
lean_inc_ref(v_val_5485_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp(v_val_5485_, v___y_5505_, v_a_5478_, v_a_5479_, v_a_5480_, v_a_5481_);
v___y_5509_ = _res.v0;
v___y_5510_ = _res.v1;
}
if (v___y_5510_ == 0)
{
lean_dec(v___y_5509_);
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors(v_val_5485_, v___y_5498_, v___y_5505_, v_a_5478_, v_a_5479_, v_a_5480_, v_a_5481_);
}
else
{
lean_dec(v___y_5505_);
lean_dec(v___y_5498_);
lean_dec_ref(v_val_5485_);
struct lean_results_1 _res = {v___y_5509_, v___y_5510_};
return _res;
}
}
else
{
lean_dec(v___y_5505_);
lean_dec(v___y_5498_);
lean_dec_ref(v_val_5485_);
struct lean_results_1 _res = {v___y_5507_, v___y_5508_};
return _res;
}
}
else
{
uint8_t v_tag_5513_; 
lean_dec(v___y_5498_);
lean_dec_ref(v_val_5485_);
v_tag_5513_ = 1;
struct lean_results_1 _res = {v___y_5505_, v_tag_5513_};
return _res;
}
}
else
{
lean_object* v_name_5514_; lean_object* v___x_5515_; lean_object* v___x_5516_; lean_object* v___x_5517_; 
lean_dec_ref(v___f_5486_);
lean_dec_ref(v_val_5485_);
v_name_5514_ = lean_ctor_get(v___y_5498_, 0);
lean_inc(v_name_5514_);
lean_dec(v___y_5498_);
v___x_5515_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__1, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__1_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtors___closed__1);
v___x_5516_ = l_Lean_MessageData_ofName(v_name_5514_);
v___x_5517_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5517_, 0, v___x_5515_);
lean_ctor_set(v___x_5517_, 1, v___x_5516_);
return l_Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0___redArg(v___x_5517_, v_a_5478_, v_a_5479_, v_a_5480_, v_a_5481_);
}
}
else
{
uint8_t v_tag_5520_; 
lean_dec_ref(v___f_5486_);
lean_dec_ref(v_val_5485_);
v_tag_5520_ = 1;
struct lean_results_1 _res = {v___y_5498_, v_tag_5520_};
return _res;
}
}
else
{
lean_object* v___x_5521_; uint8_t v_tag_5522_; 
lean_dec_ref(v___f_5486_);
lean_dec_ref(v_val_5485_);
lean_dec(v_declName_5477_);
v___x_5521_ = lean_box(0);
v_tag_5522_ = 0;
struct lean_results_1 _res = {v___x_5521_, v_tag_5522_};
return _res;
}
}
else
{
uint8_t v_tag_5523_; 
lean_dec_ref(v___f_5486_);
lean_dec_ref(v_val_5485_);
lean_dec(v_declName_5477_);
v_tag_5523_ = 1;
struct lean_results_1 _res = {v___y_5494_, v_tag_5523_};
return _res;
}
}
}
else
{
uint8_t v_tag_5524_; 
lean_dec_ref(v___f_5486_);
lean_dec_ref(v_val_5485_);
lean_dec(v_declName_5477_);
v_tag_5524_ = 1;
struct lean_results_1 _res = {v___y_5487_, v_tag_5524_};
return _res;
}
}
else
{
lean_object* v___x_5525_; uint8_t v_tag_5526_; 
lean_dec(v___y_5483_);
lean_dec(v_declName_5477_);
v___x_5525_ = lean_box(0);
v_tag_5526_ = 0;
struct lean_results_1 _res = {v___x_5525_, v_tag_5526_};
return _res;
}
}
else
{
uint8_t v_tag_5527_; 
lean_dec(v_declName_5477_);
v_tag_5527_ = 1;
struct lean_results_1 _res = {v___y_5483_, v_tag_5527_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore___boxed(lean_object* v_declName_5528_, lean_object* v_a_5529_, lean_object* v_a_5530_, lean_object* v_a_5531_, lean_object* v_a_5532_, lean_object* v_a_5533_){
_start:
{
lean_object* v_res_5534_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore(v_declName_5528_, v_a_5529_, v_a_5530_, v_a_5531_, v_a_5532_);
v_res_5534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5534_, 0, _res.v0);
}
lean_dec(v_a_5532_);
lean_dec_ref(v_a_5531_);
lean_dec(v_a_5530_);
lean_dec_ref(v_a_5529_);
return v_res_5534_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0(lean_object* v_P_5538_, lean_object* v_x_5539_, lean_object* v___x_5540_, lean_object* v_enumName_5541_, lean_object* v_a_5542_, lean_object* v_levelParams_5543_, lean_object* v_val_5544_, lean_object* v___x_5545_, lean_object* v_y_5546_, lean_object* v___y_5547_, lean_object* v___y_5548_, lean_object* v___y_5549_, lean_object* v___y_5550_){
_start:
{
lean_object* v___x_5552_; lean_object* v___x_5553_; lean_object* v___x_5554_; lean_object* v___x_5555_; lean_object* v___x_5556_; uint8_t v___x_5557_; uint8_t v___x_5558_; uint8_t v___x_5559_; lean_object* v___y_5560_; uint8_t v___y_5561_; 
v___x_5552_ = lean_unsigned_to_nat(3u);
v___x_5553_ = lean_mk_empty_array_with_capacity(v___x_5552_);
lean_inc_ref(v_P_5538_);
v___x_5554_ = lean_array_push(v___x_5553_, v_P_5538_);
lean_inc_ref(v_x_5539_);
v___x_5555_ = lean_array_push(v___x_5554_, v_x_5539_);
lean_inc_ref(v_y_5546_);
v___x_5556_ = lean_array_push(v___x_5555_, v_y_5546_);
v___x_5557_ = 0;
v___x_5558_ = 1;
v___x_5559_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_5556_, v___x_5540_, v___x_5557_, v___x_5558_, v___x_5558_, v___x_5559_, v___y_5547_, v___y_5548_, v___y_5549_, v___y_5550_);
v___y_5560_ = _res.v0;
v___y_5561_ = _res.v1;
}
if (v___y_5561_ == 0)
{
lean_object* v_declValue_5563_; lean_object* v___y_5564_; lean_object* v___y_5565_; lean_object* v___y_5566_; lean_object* v___y_5567_; lean_object* v___x_5582_; lean_object* v___x_5583_; uint8_t v___x_5584_; 
v___x_5582_ = l_Lean_InductiveVal_numCtors(v_val_5544_);
v___x_5583_ = lean_unsigned_to_nat(1u);
v___x_5584_ = lean_nat_dec_eq(v___x_5582_, v___x_5583_);
lean_dec(v___x_5582_);
if (v___x_5584_ == 0)
{
lean_object* v___x_5585_; lean_object* v___x_5586_; lean_object* v___x_5587_; lean_object* v___x_5588_; lean_object* v___x_5589_; lean_object* v___x_5590_; lean_object* v___x_5591_; lean_object* v___x_5592_; lean_object* v___x_5593_; lean_object* v___y_5594_; uint8_t v___y_5595_; 
lean_inc(v_enumName_5541_);
v___x_5585_ = l_Lean_mkCtorIdxName(v_enumName_5541_);
v___x_5586_ = l_Lean_mkConst(v___x_5585_, v___x_5545_);
v___x_5587_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0___closed__1));
v___x_5588_ = lean_unsigned_to_nat(4u);
v___x_5589_ = lean_mk_empty_array_with_capacity(v___x_5588_);
v___x_5590_ = lean_array_push(v___x_5589_, v___x_5586_);
v___x_5591_ = lean_array_push(v___x_5590_, v_P_5538_);
v___x_5592_ = lean_array_push(v___x_5591_, v_x_5539_);
v___x_5593_ = lean_array_push(v___x_5592_, v_y_5546_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_5587_, v___x_5593_, v___y_5547_, v___y_5548_, v___y_5549_, v___y_5550_);
v___y_5594_ = _res.v0;
v___y_5595_ = _res.v1;
}
if (v___y_5595_ == 0)
{
lean_object* v___y_5596_; uint8_t v___y_5597_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_5556_, v___y_5594_, v___x_5557_, v___x_5558_, v___x_5557_, v___x_5558_, v___x_5559_, v___y_5547_, v___y_5548_, v___y_5549_, v___y_5550_);
v___y_5596_ = _res.v0;
v___y_5597_ = _res.v1;
}
lean_dec_ref(v___x_5556_);
if (v___y_5597_ == 0)
{
v_declValue_5563_ = v___y_5596_;
v___y_5564_ = v___y_5547_;
v___y_5565_ = v___y_5548_;
v___y_5566_ = v___y_5549_;
v___y_5567_ = v___y_5550_;
goto v___jp_5562_;
}
else
{
uint8_t v_tag_5598_; 
lean_dec(v___y_5560_);
lean_dec(v_levelParams_5543_);
lean_dec(v_a_5542_);
lean_dec(v_enumName_5541_);
v_tag_5598_ = 1;
struct lean_results_1 _res = {v___y_5596_, v_tag_5598_};
return _res;
}
}
else
{
uint8_t v_tag_5599_; 
lean_dec(v___y_5560_);
lean_dec_ref(v___x_5556_);
lean_dec(v_levelParams_5543_);
lean_dec(v_a_5542_);
lean_dec(v_enumName_5541_);
v_tag_5599_ = 1;
struct lean_results_1 _res = {v___y_5594_, v_tag_5599_};
return _res;
}
}
else
{
lean_object* v___y_5600_; uint8_t v___y_5601_; 
lean_dec_ref(v_y_5546_);
lean_dec(v___x_5545_);
lean_dec_ref(v_x_5539_);
lean_inc_ref(v_P_5538_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v_P_5538_, v_P_5538_, v___y_5549_, v___y_5550_);
v___y_5600_ = _res.v0;
v___y_5601_ = _res.v1;
}
if (v___y_5601_ == 0)
{
lean_object* v___y_5602_; uint8_t v___y_5603_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_5556_, v___y_5600_, v___x_5557_, v___x_5558_, v___x_5557_, v___x_5558_, v___x_5559_, v___y_5547_, v___y_5548_, v___y_5549_, v___y_5550_);
v___y_5602_ = _res.v0;
v___y_5603_ = _res.v1;
}
lean_dec_ref(v___x_5556_);
if (v___y_5603_ == 0)
{
v_declValue_5563_ = v___y_5602_;
v___y_5564_ = v___y_5547_;
v___y_5565_ = v___y_5548_;
v___y_5566_ = v___y_5549_;
v___y_5567_ = v___y_5550_;
goto v___jp_5562_;
}
else
{
uint8_t v_tag_5604_; 
lean_dec(v___y_5560_);
lean_dec(v_levelParams_5543_);
lean_dec(v_a_5542_);
lean_dec(v_enumName_5541_);
v_tag_5604_ = 1;
struct lean_results_1 _res = {v___y_5602_, v_tag_5604_};
return _res;
}
}
else
{
uint8_t v_tag_5605_; 
lean_dec(v___y_5560_);
lean_dec_ref(v___x_5556_);
lean_dec(v_levelParams_5543_);
lean_dec(v_a_5542_);
lean_dec(v_enumName_5541_);
v_tag_5605_ = 1;
struct lean_results_1 _res = {v___y_5600_, v_tag_5605_};
return _res;
}
}
v___jp_5562_:
{
lean_object* v___x_5568_; lean_object* v___x_5569_; lean_object* v___x_5570_; lean_object* v___x_5571_; lean_object* v___x_5572_; uint8_t v___x_5573_; lean_object* v___x_5574_; lean_object* v___x_5575_; lean_object* v___x_5576_; lean_object* v___x_5577_; lean_object* v___y_5578_; uint8_t v___y_5579_; 
v___x_5568_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionTypeName___closed__0));
v___x_5569_ = l_Lean_Name_str___override(v_enumName_5541_, v___x_5568_);
v___x_5570_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5570_, 0, v_a_5542_);
lean_ctor_set(v___x_5570_, 1, v_levelParams_5543_);
lean_inc_n(v___x_5569_, 2);
v___x_5571_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5571_, 0, v___x_5569_);
lean_ctor_set(v___x_5571_, 1, v___x_5570_);
lean_ctor_set(v___x_5571_, 2, v___y_5560_);
v___x_5572_ = lean_box(1);
v___x_5573_ = 1;
v___x_5574_ = lean_box(0);
v___x_5575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5575_, 0, v___x_5569_);
lean_ctor_set(v___x_5575_, 1, v___x_5574_);
v___x_5576_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_5576_, 0, v___x_5571_);
lean_ctor_set(v___x_5576_, 1, v_declValue_5563_);
lean_ctor_set(v___x_5576_, 2, v___x_5572_);
lean_ctor_set(v___x_5576_, 3, v___x_5575_);
lean_ctor_set_uint8(v___x_5576_, sizeof(void*)*4, v___x_5573_);
v___x_5577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5577_, 0, v___x_5576_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_5577_, v___x_5557_, v___y_5566_, v___y_5567_);
v___y_5578_ = _res.v0;
v___y_5579_ = _res.v1;
}
if (v___y_5579_ == 0)
{
lean_dec(v___y_5578_);
return l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8(v___x_5569_, v___y_5564_, v___y_5565_, v___y_5566_, v___y_5567_);
}
else
{
lean_dec(v___x_5569_);
struct lean_results_1 _res = {v___y_5578_, v___y_5579_};
return _res;
}
}
}
else
{
uint8_t v_tag_5606_; 
lean_dec_ref(v___x_5556_);
lean_dec_ref(v_y_5546_);
lean_dec(v___x_5545_);
lean_dec(v_levelParams_5543_);
lean_dec(v_a_5542_);
lean_dec(v_enumName_5541_);
lean_dec_ref(v_x_5539_);
lean_dec_ref(v_P_5538_);
v_tag_5606_ = 1;
struct lean_results_1 _res = {v___y_5560_, v_tag_5606_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0___boxed(lean_object* v_P_5607_, lean_object* v_x_5608_, lean_object* v___x_5609_, lean_object* v_enumName_5610_, lean_object* v_a_5611_, lean_object* v_levelParams_5612_, lean_object* v_val_5613_, lean_object* v___x_5614_, lean_object* v_y_5615_, lean_object* v___y_5616_, lean_object* v___y_5617_, lean_object* v___y_5618_, lean_object* v___y_5619_, lean_object* v___y_5620_){
_start:
{
lean_object* v_res_5621_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0(v_P_5607_, v_x_5608_, v___x_5609_, v_enumName_5610_, v_a_5611_, v_levelParams_5612_, v_val_5613_, v___x_5614_, v_y_5615_, v___y_5616_, v___y_5617_, v___y_5618_, v___y_5619_);
v_res_5621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5621_, 0, _res.v0);
}
lean_dec(v___y_5619_);
lean_dec_ref(v___y_5618_);
lean_dec(v___y_5617_);
lean_dec_ref(v___y_5616_);
lean_dec_ref(v_val_5613_);
return v_res_5621_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1(lean_object* v_P_5625_, lean_object* v___x_5626_, lean_object* v_enumName_5627_, lean_object* v_a_5628_, lean_object* v_levelParams_5629_, lean_object* v_val_5630_, lean_object* v___x_5631_, lean_object* v___x_5632_, lean_object* v_x_5633_, lean_object* v___y_5634_, lean_object* v___y_5635_, lean_object* v___y_5636_, lean_object* v___y_5637_){
_start:
{
lean_object* v___f_5639_; lean_object* v___x_5640_; 
v___f_5639_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__0___boxed), 14, 8);
lean_closure_set(v___f_5639_, 0, v_P_5625_);
lean_closure_set(v___f_5639_, 1, v_x_5633_);
lean_closure_set(v___f_5639_, 2, v___x_5626_);
lean_closure_set(v___f_5639_, 3, v_enumName_5627_);
lean_closure_set(v___f_5639_, 4, v_a_5628_);
lean_closure_set(v___f_5639_, 5, v_levelParams_5629_);
lean_closure_set(v___f_5639_, 6, v_val_5630_);
lean_closure_set(v___f_5639_, 7, v___x_5631_);
v___x_5640_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_5640_, v___x_5632_, v___f_5639_, v___y_5634_, v___y_5635_, v___y_5636_, v___y_5637_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___boxed(lean_object* v_P_5643_, lean_object* v___x_5644_, lean_object* v_enumName_5645_, lean_object* v_a_5646_, lean_object* v_levelParams_5647_, lean_object* v_val_5648_, lean_object* v___x_5649_, lean_object* v___x_5650_, lean_object* v_x_5651_, lean_object* v___y_5652_, lean_object* v___y_5653_, lean_object* v___y_5654_, lean_object* v___y_5655_, lean_object* v___y_5656_){
_start:
{
lean_object* v_res_5657_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1(v_P_5643_, v___x_5644_, v_enumName_5645_, v_a_5646_, v_levelParams_5647_, v_val_5648_, v___x_5649_, v___x_5650_, v_x_5651_, v___y_5652_, v___y_5653_, v___y_5654_, v___y_5655_);
v_res_5657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5657_, 0, _res.v0);
}
lean_dec(v___y_5655_);
lean_dec_ref(v___y_5654_);
lean_dec(v___y_5653_);
lean_dec_ref(v___y_5652_);
return v_res_5657_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2(lean_object* v___x_5661_, lean_object* v_enumName_5662_, lean_object* v_a_5663_, lean_object* v_levelParams_5664_, lean_object* v_val_5665_, lean_object* v___x_5666_, lean_object* v___x_5667_, lean_object* v_P_5668_, lean_object* v___y_5669_, lean_object* v___y_5670_, lean_object* v___y_5671_, lean_object* v___y_5672_){
_start:
{
lean_object* v___f_5674_; lean_object* v___x_5675_; 
lean_inc_ref(v___x_5667_);
v___f_5674_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___boxed), 14, 8);
lean_closure_set(v___f_5674_, 0, v_P_5668_);
lean_closure_set(v___f_5674_, 1, v___x_5661_);
lean_closure_set(v___f_5674_, 2, v_enumName_5662_);
lean_closure_set(v___f_5674_, 3, v_a_5663_);
lean_closure_set(v___f_5674_, 4, v_levelParams_5664_);
lean_closure_set(v___f_5674_, 5, v_val_5665_);
lean_closure_set(v___f_5674_, 6, v___x_5666_);
lean_closure_set(v___f_5674_, 7, v___x_5667_);
v___x_5675_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_5675_, v___x_5667_, v___f_5674_, v___y_5669_, v___y_5670_, v___y_5671_, v___y_5672_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___boxed(lean_object* v___x_5678_, lean_object* v_enumName_5679_, lean_object* v_a_5680_, lean_object* v_levelParams_5681_, lean_object* v_val_5682_, lean_object* v___x_5683_, lean_object* v___x_5684_, lean_object* v_P_5685_, lean_object* v___y_5686_, lean_object* v___y_5687_, lean_object* v___y_5688_, lean_object* v___y_5689_, lean_object* v___y_5690_){
_start:
{
lean_object* v_res_5691_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2(v___x_5678_, v_enumName_5679_, v_a_5680_, v_levelParams_5681_, v_val_5682_, v___x_5683_, v___x_5684_, v_P_5685_, v___y_5686_, v___y_5687_, v___y_5688_, v___y_5689_);
v_res_5691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5691_, 0, _res.v0);
}
lean_dec(v___y_5689_);
lean_dec_ref(v___y_5688_);
lean_dec(v___y_5687_);
lean_dec_ref(v___y_5686_);
return v_res_5691_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__3(void){
_start:
{
lean_object* v___x_5696_; lean_object* v___x_5697_; lean_object* v___x_5698_; lean_object* v___x_5699_; lean_object* v___x_5700_; lean_object* v___x_5701_; 
v___x_5696_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__6));
v___x_5697_ = lean_unsigned_to_nat(63u);
v___x_5698_ = lean_unsigned_to_nat(375u);
v___x_5699_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__2));
v___x_5700_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__2));
v___x_5701_ = l_mkPanicMessageWithDecl(v___x_5700_, v___x_5699_, v___x_5698_, v___x_5697_, v___x_5696_);
return v___x_5701_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType(lean_object* v_enumName_5702_, lean_object* v_a_5703_, lean_object* v_a_5704_, lean_object* v_a_5705_, lean_object* v_a_5706_){
_start:
{
lean_object* v___y_5708_; uint8_t v___y_5709_; 
lean_inc(v_enumName_5702_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__0(v_enumName_5702_, v_a_5703_, v_a_5704_, v_a_5705_, v_a_5706_);
v___y_5708_ = _res.v0;
v___y_5709_ = _res.v1;
}
if (v___y_5709_ == 0)
{
if (lean_obj_tag(v___y_5708_) == 5)
{
lean_object* v_val_5710_; lean_object* v_toConstantVal_5711_; lean_object* v_levelParams_5712_; lean_object* v___x_5713_; lean_object* v___x_5714_; lean_object* v___x_5715_; lean_object* v___y_5716_; uint8_t v___y_5717_; 
v_val_5710_ = lean_ctor_get(v___y_5708_, 0);
lean_inc_ref(v_val_5710_);
lean_dec_ref_known(v___y_5708_, 1);
v_toConstantVal_5711_ = lean_ctor_get(v_val_5710_, 0);
v_levelParams_5712_ = lean_ctor_get(v_toConstantVal_5711_, 1);
lean_inc_n(v_levelParams_5712_, 2);
v___x_5713_ = lean_box(0);
v___x_5714_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__1(v_levelParams_5712_, v___x_5713_);
v___x_5715_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_5715_, v_a_5705_, v_a_5706_);
v___y_5716_ = _res.v0;
v___y_5717_ = _res.v1;
}
if (v___y_5717_ == 0)
{
lean_object* v___x_5718_; lean_object* v___x_5719_; lean_object* v___x_5720_; lean_object* v___f_5721_; lean_object* v___x_5722_; 
lean_inc(v___x_5714_);
lean_inc(v_enumName_5702_);
v___x_5718_ = l_Lean_mkConst(v_enumName_5702_, v___x_5714_);
lean_inc(v___y_5716_);
v___x_5719_ = l_Lean_mkLevelParam(v___y_5716_);
v___x_5720_ = l_Lean_mkSort(v___x_5719_);
lean_inc_ref(v___x_5720_);
v___f_5721_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___boxed), 13, 7);
lean_closure_set(v___f_5721_, 0, v___x_5720_);
lean_closure_set(v___f_5721_, 1, v_enumName_5702_);
lean_closure_set(v___f_5721_, 2, v___y_5716_);
lean_closure_set(v___f_5721_, 3, v_levelParams_5712_);
lean_closure_set(v___f_5721_, 4, v_val_5710_);
lean_closure_set(v___f_5721_, 5, v___x_5714_);
lean_closure_set(v___f_5721_, 6, v___x_5718_);
v___x_5722_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_5722_, v___x_5720_, v___f_5721_, v_a_5703_, v_a_5704_, v_a_5705_, v_a_5706_);
}
else
{
uint8_t v_tag_5725_; 
lean_dec(v___x_5714_);
lean_dec(v_levelParams_5712_);
lean_dec_ref(v_val_5710_);
lean_dec(v_enumName_5702_);
v_tag_5725_ = 1;
struct lean_results_1 _res = {v___y_5716_, v_tag_5725_};
return _res;
}
}
else
{
lean_object* v___x_5726_; 
lean_dec(v___y_5708_);
lean_dec(v_enumName_5702_);
v___x_5726_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__3, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__3_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__3);
return l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9(v___x_5726_, v_a_5703_, v_a_5704_, v_a_5705_, v_a_5706_);
}
}
else
{
uint8_t v_tag_5729_; 
lean_dec(v_enumName_5702_);
v_tag_5729_ = 1;
struct lean_results_1 _res = {v___y_5708_, v_tag_5729_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___boxed(lean_object* v_enumName_5730_, lean_object* v_a_5731_, lean_object* v_a_5732_, lean_object* v_a_5733_, lean_object* v_a_5734_, lean_object* v_a_5735_){
_start:
{
lean_object* v_res_5736_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType(v_enumName_5730_, v_a_5731_, v_a_5732_, v_a_5733_, v_a_5734_);
v_res_5736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5736_, 0, _res.v0);
}
lean_dec(v_a_5734_);
lean_dec_ref(v_a_5733_);
lean_dec(v_a_5732_);
lean_dec_ref(v_a_5731_);
return v_res_5736_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__0(uint8_t v___x_5737_, uint8_t v___x_5738_, uint8_t v___x_5739_, lean_object* v_p_5740_, lean_object* v___y_5741_, lean_object* v___y_5742_, lean_object* v___y_5743_, lean_object* v___y_5744_){
_start:
{
lean_object* v___x_5746_; lean_object* v___x_5747_; lean_object* v___x_5748_; lean_object* v___y_5749_; uint8_t v___y_5750_; 
v___x_5746_ = lean_unsigned_to_nat(1u);
v___x_5747_ = lean_mk_empty_array_with_capacity(v___x_5746_);
lean_inc_ref(v_p_5740_);
v___x_5748_ = lean_array_push(v___x_5747_, v_p_5740_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_5748_, v_p_5740_, v___x_5737_, v___x_5738_, v___x_5737_, v___x_5738_, v___x_5739_, v___y_5741_, v___y_5742_, v___y_5743_, v___y_5744_);
v___y_5749_ = _res.v0;
v___y_5750_ = _res.v1;
}
lean_dec_ref(v___x_5748_);
struct lean_results_1 _res = {v___y_5749_, v___y_5750_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__0___boxed(lean_object* v___x_5751_, lean_object* v___x_5752_, lean_object* v___x_5753_, lean_object* v_p_5754_, lean_object* v___y_5755_, lean_object* v___y_5756_, lean_object* v___y_5757_, lean_object* v___y_5758_, lean_object* v___y_5759_){
_start:
{
uint8_t v___x_4582__boxed_5760_; uint8_t v___x_4583__boxed_5761_; uint8_t v___x_4584__boxed_5762_; lean_object* v_res_5763_; 
v___x_4582__boxed_5760_ = lean_unbox(v___x_5751_);
v___x_4583__boxed_5761_ = lean_unbox(v___x_5752_);
v___x_4584__boxed_5762_ = lean_unbox(v___x_5753_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__0(v___x_4582__boxed_5760_, v___x_4583__boxed_5761_, v___x_4584__boxed_5762_, v_p_5754_, v___y_5755_, v___y_5756_, v___y_5757_, v___y_5758_);
v_res_5763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5763_, 0, _res.v0);
}
lean_dec(v___y_5758_);
lean_dec_ref(v___y_5757_);
lean_dec(v___y_5756_);
lean_dec_ref(v___y_5755_);
return v_res_5763_;
}
}
static lean_object* _init_l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__3(void){
_start:
{
lean_object* v___x_5771_; lean_object* v___x_5772_; lean_object* v___x_5773_; lean_object* v___x_5774_; 
v___x_5771_ = lean_box(0);
v___x_5772_ = lean_unsigned_to_nat(6u);
v___x_5773_ = lean_mk_empty_array_with_capacity(v___x_5772_);
v___x_5774_ = lean_array_push(v___x_5773_, v___x_5771_);
return v___x_5774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1(lean_object* v_P_5778_, lean_object* v_x_5779_, lean_object* v_b_5780_, lean_object* v___x_5781_, uint8_t v___x_5782_, lean_object* v_enumName_5783_, lean_object* v_a_5784_, lean_object* v___x_5785_, lean_object* v_val_5786_, lean_object* v___x_5787_, lean_object* v_h_5788_, lean_object* v___y_5789_, lean_object* v___y_5790_, lean_object* v___y_5791_, lean_object* v___y_5792_){
_start:
{
lean_object* v___x_5794_; lean_object* v___x_5795_; lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; lean_object* v___x_5800_; uint8_t v___x_5801_; uint8_t v___x_5802_; lean_object* v___x_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___f_5806_; lean_object* v___y_5807_; uint8_t v___y_5808_; 
v___x_5794_ = lean_unsigned_to_nat(4u);
v___x_5795_ = lean_mk_empty_array_with_capacity(v___x_5794_);
lean_inc_ref_n(v_P_5778_, 2);
v___x_5796_ = lean_array_push(v___x_5795_, v_P_5778_);
lean_inc_ref_n(v_x_5779_, 2);
v___x_5797_ = lean_array_push(v___x_5796_, v_x_5779_);
lean_inc_ref_n(v_b_5780_, 2);
v___x_5798_ = lean_array_push(v___x_5797_, v_b_5780_);
lean_inc_ref(v_h_5788_);
v___x_5799_ = lean_array_push(v___x_5798_, v_h_5788_);
v___x_5800_ = l_Lean_mkApp3(v___x_5781_, v_P_5778_, v_x_5779_, v_b_5780_);
v___x_5801_ = 0;
v___x_5802_ = 1;
v___x_5803_ = lean_box(v___x_5801_);
v___x_5804_ = lean_box(v___x_5802_);
v___x_5805_ = lean_box(v___x_5782_);
v___f_5806_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__0___boxed), 9, 3);
lean_closure_set(v___f_5806_, 0, v___x_5803_);
lean_closure_set(v___f_5806_, 1, v___x_5804_);
lean_closure_set(v___f_5806_, 2, v___x_5805_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_5799_, v___x_5800_, v___x_5801_, v___x_5802_, v___x_5802_, v___x_5782_, v___y_5789_, v___y_5790_, v___y_5791_, v___y_5792_);
v___y_5807_ = _res.v0;
v___y_5808_ = _res.v1;
}
if (v___y_5808_ == 0)
{
lean_object* v_____do__lift_5810_; lean_object* v___y_5811_; lean_object* v___y_5812_; lean_object* v___y_5813_; lean_object* v___y_5814_; lean_object* v___x_5871_; lean_object* v___x_5872_; uint8_t v___x_5873_; 
v___x_5871_ = l_Lean_InductiveVal_numCtors(v_val_5786_);
v___x_5872_ = lean_unsigned_to_nat(1u);
v___x_5873_ = lean_nat_dec_eq(v___x_5871_, v___x_5872_);
lean_dec(v___x_5871_);
if (v___x_5873_ == 0)
{
lean_object* v___x_5874_; lean_object* v___x_5875_; lean_object* v___x_5876_; lean_object* v___x_5877_; lean_object* v___x_5878_; lean_object* v___x_5879_; lean_object* v___x_5880_; lean_object* v___x_5881_; lean_object* v___x_5882_; lean_object* v___x_5883_; lean_object* v___x_5884_; lean_object* v___x_5885_; lean_object* v___y_5886_; uint8_t v___y_5887_; 
lean_dec_ref(v___f_5806_);
v___x_5874_ = ((lean_object*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__2));
v___x_5875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5875_, 0, v___x_5787_);
v___x_5876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5876_, 0, v_P_5778_);
v___x_5877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5877_, 0, v_x_5779_);
v___x_5878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5878_, 0, v_b_5780_);
v___x_5879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5879_, 0, v_h_5788_);
v___x_5880_ = lean_obj_once(&l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__3, &l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__3_once, _init_l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__3);
v___x_5881_ = lean_array_push(v___x_5880_, v___x_5875_);
v___x_5882_ = lean_array_push(v___x_5881_, v___x_5876_);
v___x_5883_ = lean_array_push(v___x_5882_, v___x_5877_);
v___x_5884_ = lean_array_push(v___x_5883_, v___x_5878_);
v___x_5885_ = lean_array_push(v___x_5884_, v___x_5879_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_5874_, v___x_5885_, v___y_5789_, v___y_5790_, v___y_5791_, v___y_5792_);
v___y_5886_ = _res.v0;
v___y_5887_ = _res.v1;
}
if (v___y_5887_ == 0)
{
v_____do__lift_5810_ = v___y_5886_;
v___y_5811_ = v___y_5789_;
v___y_5812_ = v___y_5790_;
v___y_5813_ = v___y_5791_;
v___y_5814_ = v___y_5792_;
goto v___jp_5809_;
}
else
{
uint8_t v_tag_5888_; 
lean_dec(v___y_5807_);
lean_dec_ref(v___x_5799_);
lean_dec(v___x_5785_);
lean_dec(v_a_5784_);
lean_dec(v_enumName_5783_);
v_tag_5888_ = 1;
struct lean_results_1 _res = {v___y_5886_, v_tag_5888_};
return _res;
}
}
else
{
lean_object* v___x_5889_; lean_object* v___y_5890_; uint8_t v___y_5891_; 
lean_dec_ref(v_h_5788_);
lean_dec_ref(v___x_5787_);
lean_dec_ref(v_b_5780_);
lean_dec_ref(v_x_5779_);
v___x_5889_ = ((lean_object*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__5));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_5889_, v_P_5778_, v___f_5806_, v___y_5789_, v___y_5790_, v___y_5791_, v___y_5792_);
v___y_5890_ = _res.v0;
v___y_5891_ = _res.v1;
}
if (v___y_5891_ == 0)
{
v_____do__lift_5810_ = v___y_5890_;
v___y_5811_ = v___y_5789_;
v___y_5812_ = v___y_5790_;
v___y_5813_ = v___y_5791_;
v___y_5814_ = v___y_5792_;
goto v___jp_5809_;
}
else
{
uint8_t v_tag_5892_; 
lean_dec(v___y_5807_);
lean_dec_ref(v___x_5799_);
lean_dec(v___x_5785_);
lean_dec(v_a_5784_);
lean_dec(v_enumName_5783_);
v_tag_5892_ = 1;
struct lean_results_1 _res = {v___y_5890_, v_tag_5892_};
return _res;
}
}
v___jp_5809_:
{
lean_object* v___y_5815_; uint8_t v___y_5816_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_5799_, v_____do__lift_5810_, v___x_5801_, v___x_5802_, v___x_5801_, v___x_5802_, v___x_5782_, v___y_5811_, v___y_5812_, v___y_5813_, v___y_5814_);
v___y_5815_ = _res.v0;
v___y_5816_ = _res.v1;
}
lean_dec_ref(v___x_5799_);
if (v___y_5816_ == 0)
{
lean_object* v___x_5817_; lean_object* v___x_5818_; lean_object* v___x_5819_; lean_object* v___x_5820_; lean_object* v___x_5821_; uint8_t v___x_5822_; lean_object* v___x_5823_; lean_object* v___x_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; lean_object* v___y_5827_; uint8_t v___y_5828_; 
v___x_5817_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__0));
v___x_5818_ = l_Lean_Name_str___override(v_enumName_5783_, v___x_5817_);
v___x_5819_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5819_, 0, v_a_5784_);
lean_ctor_set(v___x_5819_, 1, v___x_5785_);
lean_inc_n(v___x_5818_, 2);
v___x_5820_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5820_, 0, v___x_5818_);
lean_ctor_set(v___x_5820_, 1, v___x_5819_);
lean_ctor_set(v___x_5820_, 2, v___y_5807_);
v___x_5821_ = lean_box(1);
v___x_5822_ = 1;
v___x_5823_ = lean_box(0);
v___x_5824_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5824_, 0, v___x_5818_);
lean_ctor_set(v___x_5824_, 1, v___x_5823_);
v___x_5825_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_5825_, 0, v___x_5820_);
lean_ctor_set(v___x_5825_, 1, v___y_5815_);
lean_ctor_set(v___x_5825_, 2, v___x_5821_);
lean_ctor_set(v___x_5825_, 3, v___x_5824_);
lean_ctor_set_uint8(v___x_5825_, sizeof(void*)*4, v___x_5822_);
v___x_5826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5826_, 0, v___x_5825_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_5826_, v___x_5801_, v___y_5813_, v___y_5814_);
v___y_5827_ = _res.v0;
v___y_5828_ = _res.v1;
}
if (v___y_5828_ == 0)
{
lean_object* v___y_5829_; uint8_t v___y_5830_; lean_object* v___x_5831_; lean_object* v_env_5832_; lean_object* v_nextMacroScope_5833_; lean_object* v_ngen_5834_; lean_object* v_auxDeclNGen_5835_; lean_object* v_traceState_5836_; lean_object* v_recordedDeps_5837_; lean_object* v_messages_5838_; lean_object* v_infoState_5839_; lean_object* v_snapshotTasks_5840_; lean_object* v___x_5842_; uint8_t v_isShared_5843_; uint8_t v_isSharedCheck_5868_; 
lean_dec(v___y_5827_);
lean_inc(v___x_5818_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8(v___x_5818_, v___y_5811_, v___y_5812_, v___y_5813_, v___y_5814_);
v___y_5829_ = _res.v0;
v___y_5830_ = _res.v1;
}
lean_dec(v___y_5829_);
v___x_5831_ = lean_st_ref_take(v___y_5814_);
v_env_5832_ = lean_ctor_get(v___x_5831_, 0);
v_nextMacroScope_5833_ = lean_ctor_get(v___x_5831_, 1);
v_ngen_5834_ = lean_ctor_get(v___x_5831_, 2);
v_auxDeclNGen_5835_ = lean_ctor_get(v___x_5831_, 3);
v_traceState_5836_ = lean_ctor_get(v___x_5831_, 4);
v_recordedDeps_5837_ = lean_ctor_get(v___x_5831_, 6);
v_messages_5838_ = lean_ctor_get(v___x_5831_, 7);
v_infoState_5839_ = lean_ctor_get(v___x_5831_, 8);
v_snapshotTasks_5840_ = lean_ctor_get(v___x_5831_, 9);
v_isSharedCheck_5868_ = !lean_is_exclusive(v___x_5831_);
if (v_isSharedCheck_5868_ == 0)
{
lean_object* v_unused_5869_; 
v_unused_5869_ = lean_ctor_get(v___x_5831_, 5);
lean_dec(v_unused_5869_);
v___x_5842_ = v___x_5831_;
v_isShared_5843_ = v_isSharedCheck_5868_;
goto v_resetjp_5841_;
}
else
{
lean_inc(v_snapshotTasks_5840_);
lean_inc(v_infoState_5839_);
lean_inc(v_messages_5838_);
lean_inc(v_recordedDeps_5837_);
lean_inc(v_traceState_5836_);
lean_inc(v_auxDeclNGen_5835_);
lean_inc(v_ngen_5834_);
lean_inc(v_nextMacroScope_5833_);
lean_inc(v_env_5832_);
lean_dec(v___x_5831_);
v___x_5842_ = lean_box(0);
v_isShared_5843_ = v_isSharedCheck_5868_;
goto v_resetjp_5841_;
}
v_resetjp_5841_:
{
lean_object* v___x_5844_; lean_object* v___x_5845_; lean_object* v___x_5846_; lean_object* v___x_5848_; 
v___x_5844_ = ((lean_object*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__0));
v___x_5845_ = l_Lean_markNoConfusion(v_env_5832_, v___x_5818_, v___x_5844_);
v___x_5846_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__1);
if (v_isShared_5843_ == 0)
{
lean_ctor_set(v___x_5842_, 5, v___x_5846_);
lean_ctor_set(v___x_5842_, 0, v___x_5845_);
v___x_5848_ = v___x_5842_;
goto v_reusejp_5847_;
}
else
{
lean_object* v_reuseFailAlloc_5867_; 
v_reuseFailAlloc_5867_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5867_, 0, v___x_5845_);
lean_ctor_set(v_reuseFailAlloc_5867_, 1, v_nextMacroScope_5833_);
lean_ctor_set(v_reuseFailAlloc_5867_, 2, v_ngen_5834_);
lean_ctor_set(v_reuseFailAlloc_5867_, 3, v_auxDeclNGen_5835_);
lean_ctor_set(v_reuseFailAlloc_5867_, 4, v_traceState_5836_);
lean_ctor_set(v_reuseFailAlloc_5867_, 5, v___x_5846_);
lean_ctor_set(v_reuseFailAlloc_5867_, 6, v_recordedDeps_5837_);
lean_ctor_set(v_reuseFailAlloc_5867_, 7, v_messages_5838_);
lean_ctor_set(v_reuseFailAlloc_5867_, 8, v_infoState_5839_);
lean_ctor_set(v_reuseFailAlloc_5867_, 9, v_snapshotTasks_5840_);
v___x_5848_ = v_reuseFailAlloc_5867_;
goto v_reusejp_5847_;
}
v_reusejp_5847_:
{
lean_object* v___x_5849_; lean_object* v___x_5850_; lean_object* v_mctx_5851_; lean_object* v_zetaDeltaFVarIds_5852_; lean_object* v_postponed_5853_; lean_object* v_diag_5854_; lean_object* v___x_5856_; uint8_t v_isShared_5857_; uint8_t v_isSharedCheck_5865_; 
v___x_5849_ = lean_st_ref_put(v___y_5814_, v___x_5848_);
v___x_5850_ = lean_st_ref_take(v___y_5812_);
v_mctx_5851_ = lean_ctor_get(v___x_5850_, 0);
v_zetaDeltaFVarIds_5852_ = lean_ctor_get(v___x_5850_, 2);
v_postponed_5853_ = lean_ctor_get(v___x_5850_, 3);
v_diag_5854_ = lean_ctor_get(v___x_5850_, 4);
v_isSharedCheck_5865_ = !lean_is_exclusive(v___x_5850_);
if (v_isSharedCheck_5865_ == 0)
{
lean_object* v_unused_5866_; 
v_unused_5866_ = lean_ctor_get(v___x_5850_, 1);
lean_dec(v_unused_5866_);
v___x_5856_ = v___x_5850_;
v_isShared_5857_ = v_isSharedCheck_5865_;
goto v_resetjp_5855_;
}
else
{
lean_inc(v_diag_5854_);
lean_inc(v_postponed_5853_);
lean_inc(v_zetaDeltaFVarIds_5852_);
lean_inc(v_mctx_5851_);
lean_dec(v___x_5850_);
v___x_5856_ = lean_box(0);
v_isShared_5857_ = v_isSharedCheck_5865_;
goto v_resetjp_5855_;
}
v_resetjp_5855_:
{
lean_object* v___x_5858_; lean_object* v___x_5859_; lean_object* v___x_5861_; 
v___x_5858_ = lean_box(0);
v___x_5859_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__8_spec__10___redArg___closed__6);
if (v_isShared_5857_ == 0)
{
lean_ctor_set(v___x_5856_, 1, v___x_5859_);
v___x_5861_ = v___x_5856_;
goto v_reusejp_5860_;
}
else
{
lean_object* v_reuseFailAlloc_5864_; 
v_reuseFailAlloc_5864_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5864_, 0, v_mctx_5851_);
lean_ctor_set(v_reuseFailAlloc_5864_, 1, v___x_5859_);
lean_ctor_set(v_reuseFailAlloc_5864_, 2, v_zetaDeltaFVarIds_5852_);
lean_ctor_set(v_reuseFailAlloc_5864_, 3, v_postponed_5853_);
lean_ctor_set(v_reuseFailAlloc_5864_, 4, v_diag_5854_);
v___x_5861_ = v_reuseFailAlloc_5864_;
goto v_reusejp_5860_;
}
v_reusejp_5860_:
{
lean_object* v___x_5862_; uint8_t v_tag_5863_; 
v___x_5862_ = lean_st_ref_put(v___y_5812_, v___x_5861_);
v_tag_5863_ = 0;
struct lean_results_1 _res = {v___x_5858_, v_tag_5863_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___x_5818_);
struct lean_results_1 _res = {v___y_5827_, v___y_5828_};
return _res;
}
}
else
{
uint8_t v_tag_5870_; 
lean_dec(v___y_5807_);
lean_dec(v___x_5785_);
lean_dec(v_a_5784_);
lean_dec(v_enumName_5783_);
v_tag_5870_ = 1;
struct lean_results_1 _res = {v___y_5815_, v_tag_5870_};
return _res;
}
}
}
else
{
uint8_t v_tag_5893_; 
lean_dec_ref(v___f_5806_);
lean_dec_ref(v___x_5799_);
lean_dec_ref(v_h_5788_);
lean_dec_ref(v___x_5787_);
lean_dec(v___x_5785_);
lean_dec(v_a_5784_);
lean_dec(v_enumName_5783_);
lean_dec_ref(v_b_5780_);
lean_dec_ref(v_x_5779_);
lean_dec_ref(v_P_5778_);
v_tag_5893_ = 1;
struct lean_results_1 _res = {v___y_5807_, v_tag_5893_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___boxed(lean_object* v_P_5894_, lean_object* v_x_5895_, lean_object* v_b_5896_, lean_object* v___x_5897_, lean_object* v___x_5898_, lean_object* v_enumName_5899_, lean_object* v_a_5900_, lean_object* v___x_5901_, lean_object* v_val_5902_, lean_object* v___x_5903_, lean_object* v_h_5904_, lean_object* v___y_5905_, lean_object* v___y_5906_, lean_object* v___y_5907_, lean_object* v___y_5908_, lean_object* v___y_5909_){
_start:
{
uint8_t v___x_4691__boxed_5910_; lean_object* v_res_5911_; 
v___x_4691__boxed_5910_ = lean_unbox(v___x_5898_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1(v_P_5894_, v_x_5895_, v_b_5896_, v___x_5897_, v___x_4691__boxed_5910_, v_enumName_5899_, v_a_5900_, v___x_5901_, v_val_5902_, v___x_5903_, v_h_5904_, v___y_5905_, v___y_5906_, v___y_5907_, v___y_5908_);
v_res_5911_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5911_, 0, _res.v0);
}
lean_dec(v___y_5908_);
lean_dec_ref(v___y_5907_);
lean_dec(v___y_5906_);
lean_dec_ref(v___y_5905_);
lean_dec_ref(v_val_5902_);
return v_res_5911_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__2(lean_object* v_P_5912_, lean_object* v_x_5913_, lean_object* v___x_5914_, uint8_t v___x_5915_, lean_object* v_enumName_5916_, lean_object* v_a_5917_, lean_object* v___x_5918_, lean_object* v_val_5919_, lean_object* v___x_5920_, lean_object* v_b_5921_, lean_object* v___y_5922_, lean_object* v___y_5923_, lean_object* v___y_5924_, lean_object* v___y_5925_){
_start:
{
lean_object* v___x_5927_; lean_object* v___f_5928_; lean_object* v___y_5929_; uint8_t v___y_5930_; 
v___x_5927_ = lean_box(v___x_5915_);
lean_inc_ref(v_b_5921_);
lean_inc_ref(v_x_5913_);
v___f_5928_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___boxed), 16, 10);
lean_closure_set(v___f_5928_, 0, v_P_5912_);
lean_closure_set(v___f_5928_, 1, v_x_5913_);
lean_closure_set(v___f_5928_, 2, v_b_5921_);
lean_closure_set(v___f_5928_, 3, v___x_5914_);
lean_closure_set(v___f_5928_, 4, v___x_5927_);
lean_closure_set(v___f_5928_, 5, v_enumName_5916_);
lean_closure_set(v___f_5928_, 6, v_a_5917_);
lean_closure_set(v___f_5928_, 7, v___x_5918_);
lean_closure_set(v___f_5928_, 8, v_val_5919_);
lean_closure_set(v___f_5928_, 9, v___x_5920_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_x_5913_, v_b_5921_, v___y_5922_, v___y_5923_, v___y_5924_, v___y_5925_);
v___y_5929_ = _res.v0;
v___y_5930_ = _res.v1;
}
if (v___y_5930_ == 0)
{
lean_object* v___x_5931_; 
v___x_5931_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq___closed__13));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0___redArg(v___x_5931_, v___y_5929_, v___f_5928_, v___y_5922_, v___y_5923_, v___y_5924_, v___y_5925_);
}
else
{
uint8_t v_tag_5934_; 
lean_dec_ref(v___f_5928_);
v_tag_5934_ = 1;
struct lean_results_1 _res = {v___y_5929_, v_tag_5934_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__2___boxed(lean_object* v_P_5935_, lean_object* v_x_5936_, lean_object* v___x_5937_, lean_object* v___x_5938_, lean_object* v_enumName_5939_, lean_object* v_a_5940_, lean_object* v___x_5941_, lean_object* v_val_5942_, lean_object* v___x_5943_, lean_object* v_b_5944_, lean_object* v___y_5945_, lean_object* v___y_5946_, lean_object* v___y_5947_, lean_object* v___y_5948_, lean_object* v___y_5949_){
_start:
{
uint8_t v___x_4920__boxed_5950_; lean_object* v_res_5951_; 
v___x_4920__boxed_5950_ = lean_unbox(v___x_5938_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__2(v_P_5935_, v_x_5936_, v___x_5937_, v___x_4920__boxed_5950_, v_enumName_5939_, v_a_5940_, v___x_5941_, v_val_5942_, v___x_5943_, v_b_5944_, v___y_5945_, v___y_5946_, v___y_5947_, v___y_5948_);
v_res_5951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5951_, 0, _res.v0);
}
lean_dec(v___y_5948_);
lean_dec_ref(v___y_5947_);
lean_dec(v___y_5946_);
lean_dec_ref(v___y_5945_);
return v_res_5951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0(lean_object* v_P_5952_, lean_object* v_x_5953_, lean_object* v___x_5954_, lean_object* v_enumName_5955_, lean_object* v_a_5956_, lean_object* v___x_5957_, lean_object* v_val_5958_, lean_object* v___x_5959_, lean_object* v_name_5960_, uint8_t v_bi_5961_, lean_object* v_type_5962_, uint8_t v_kind_5963_, lean_object* v___y_5964_, lean_object* v___y_5965_, lean_object* v___y_5966_, lean_object* v___y_5967_){
_start:
{
uint8_t v___x_5969_; lean_object* v___x_5970_; lean_object* v___f_5971_; lean_object* v___y_5972_; uint8_t v___y_5973_; 
v___x_5969_ = 1;
v___x_5970_ = lean_box(v___x_5969_);
v___f_5971_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__2___boxed), 15, 9);
lean_closure_set(v___f_5971_, 0, v_P_5952_);
lean_closure_set(v___f_5971_, 1, v_x_5953_);
lean_closure_set(v___f_5971_, 2, v___x_5954_);
lean_closure_set(v___f_5971_, 3, v___x_5970_);
lean_closure_set(v___f_5971_, 4, v_enumName_5955_);
lean_closure_set(v___f_5971_, 5, v_a_5956_);
lean_closure_set(v___f_5971_, 6, v___x_5957_);
lean_closure_set(v___f_5971_, 7, v_val_5958_);
lean_closure_set(v___f_5971_, 8, v___x_5959_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_5960_, v_bi_5961_, v_type_5962_, v___f_5971_, v_kind_5963_, v___y_5964_, v___y_5965_, v___y_5966_, v___y_5967_);
v___y_5972_ = _res.v0;
v___y_5973_ = _res.v1;
}
if (v___y_5973_ == 0)
{
uint8_t v_tag_5974_; 
v_tag_5974_ = 0;
struct lean_results_1 _res = {v___y_5972_, v_tag_5974_};
return _res;
}
else
{
uint8_t v_tag_5975_; 
v_tag_5975_ = 1;
struct lean_results_1 _res = {v___y_5972_, v_tag_5975_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___boxed(lean_object** _args){
lean_object* v_P_5976_ = _args[0];
lean_object* v_x_5977_ = _args[1];
lean_object* v___x_5978_ = _args[2];
lean_object* v_enumName_5979_ = _args[3];
lean_object* v_a_5980_ = _args[4];
lean_object* v___x_5981_ = _args[5];
lean_object* v_val_5982_ = _args[6];
lean_object* v___x_5983_ = _args[7];
lean_object* v_name_5984_ = _args[8];
lean_object* v_bi_5985_ = _args[9];
lean_object* v_type_5986_ = _args[10];
lean_object* v_kind_5987_ = _args[11];
lean_object* v___y_5988_ = _args[12];
lean_object* v___y_5989_ = _args[13];
lean_object* v___y_5990_ = _args[14];
lean_object* v___y_5991_ = _args[15];
lean_object* v___y_5992_ = _args[16];
_start:
{
uint8_t v_bi_boxed_5993_; uint8_t v_kind_boxed_5994_; lean_object* v_res_5995_; 
v_bi_boxed_5993_ = lean_unbox(v_bi_5985_);
v_kind_boxed_5994_ = lean_unbox(v_kind_5987_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0(v_P_5976_, v_x_5977_, v___x_5978_, v_enumName_5979_, v_a_5980_, v___x_5981_, v_val_5982_, v___x_5983_, v_name_5984_, v_bi_boxed_5993_, v_type_5986_, v_kind_boxed_5994_, v___y_5988_, v___y_5989_, v___y_5990_, v___y_5991_);
v_res_5995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5995_, 0, _res.v0);
}
lean_dec(v___y_5991_);
lean_dec_ref(v___y_5990_);
lean_dec(v___y_5989_);
lean_dec_ref(v___y_5988_);
return v_res_5995_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1___lam__0(lean_object* v_P_5996_, lean_object* v___x_5997_, lean_object* v_enumName_5998_, lean_object* v_a_5999_, lean_object* v___x_6000_, lean_object* v_val_6001_, lean_object* v___x_6002_, uint8_t v___x_6003_, lean_object* v___x_6004_, lean_object* v_b_6005_, lean_object* v___y_6006_, lean_object* v___y_6007_, lean_object* v___y_6008_, lean_object* v___y_6009_){
_start:
{
lean_object* v___x_6011_; uint8_t v___x_6012_; 
v___x_6011_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__1___closed__1));
v___x_6012_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0(v_P_5996_, v_b_6005_, v___x_5997_, v_enumName_5998_, v_a_5999_, v___x_6000_, v_val_6001_, v___x_6002_, v___x_6011_, v___x_6003_, v___x_6004_, v___x_6012_, v___y_6006_, v___y_6007_, v___y_6008_, v___y_6009_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1___lam__0___boxed(lean_object* v_P_6015_, lean_object* v___x_6016_, lean_object* v_enumName_6017_, lean_object* v_a_6018_, lean_object* v___x_6019_, lean_object* v_val_6020_, lean_object* v___x_6021_, lean_object* v___x_6022_, lean_object* v___x_6023_, lean_object* v_b_6024_, lean_object* v___y_6025_, lean_object* v___y_6026_, lean_object* v___y_6027_, lean_object* v___y_6028_, lean_object* v___y_6029_){
_start:
{
uint8_t v___x_5027__boxed_6030_; lean_object* v_res_6031_; 
v___x_5027__boxed_6030_ = lean_unbox(v___x_6022_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1___lam__0(v_P_6015_, v___x_6016_, v_enumName_6017_, v_a_6018_, v___x_6019_, v_val_6020_, v___x_6021_, v___x_5027__boxed_6030_, v___x_6023_, v_b_6024_, v___y_6025_, v___y_6026_, v___y_6027_, v___y_6028_);
v_res_6031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6031_, 0, _res.v0);
}
lean_dec(v___y_6028_);
lean_dec_ref(v___y_6027_);
lean_dec(v___y_6026_);
lean_dec_ref(v___y_6025_);
return v_res_6031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1(lean_object* v_P_6032_, lean_object* v___x_6033_, lean_object* v_enumName_6034_, lean_object* v_a_6035_, lean_object* v___x_6036_, lean_object* v_val_6037_, lean_object* v___x_6038_, lean_object* v___x_6039_, lean_object* v_name_6040_, uint8_t v_bi_6041_, lean_object* v_type_6042_, uint8_t v_kind_6043_, lean_object* v___y_6044_, lean_object* v___y_6045_, lean_object* v___y_6046_, lean_object* v___y_6047_){
_start:
{
uint8_t v___x_6049_; lean_object* v___x_6050_; lean_object* v___f_6051_; lean_object* v___y_6052_; uint8_t v___y_6053_; 
v___x_6049_ = 1;
v___x_6050_ = lean_box(v___x_6049_);
v___f_6051_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1___lam__0___boxed), 15, 9);
lean_closure_set(v___f_6051_, 0, v_P_6032_);
lean_closure_set(v___f_6051_, 1, v___x_6033_);
lean_closure_set(v___f_6051_, 2, v_enumName_6034_);
lean_closure_set(v___f_6051_, 3, v_a_6035_);
lean_closure_set(v___f_6051_, 4, v___x_6036_);
lean_closure_set(v___f_6051_, 5, v_val_6037_);
lean_closure_set(v___f_6051_, 6, v___x_6038_);
lean_closure_set(v___f_6051_, 7, v___x_6050_);
lean_closure_set(v___f_6051_, 8, v___x_6039_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_6040_, v_bi_6041_, v_type_6042_, v___f_6051_, v_kind_6043_, v___y_6044_, v___y_6045_, v___y_6046_, v___y_6047_);
v___y_6052_ = _res.v0;
v___y_6053_ = _res.v1;
}
if (v___y_6053_ == 0)
{
uint8_t v_tag_6054_; 
v_tag_6054_ = 0;
struct lean_results_1 _res = {v___y_6052_, v_tag_6054_};
return _res;
}
else
{
uint8_t v_tag_6055_; 
v_tag_6055_ = 1;
struct lean_results_1 _res = {v___y_6052_, v_tag_6055_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1___boxed(lean_object** _args){
lean_object* v_P_6056_ = _args[0];
lean_object* v___x_6057_ = _args[1];
lean_object* v_enumName_6058_ = _args[2];
lean_object* v_a_6059_ = _args[3];
lean_object* v___x_6060_ = _args[4];
lean_object* v_val_6061_ = _args[5];
lean_object* v___x_6062_ = _args[6];
lean_object* v___x_6063_ = _args[7];
lean_object* v_name_6064_ = _args[8];
lean_object* v_bi_6065_ = _args[9];
lean_object* v_type_6066_ = _args[10];
lean_object* v_kind_6067_ = _args[11];
lean_object* v___y_6068_ = _args[12];
lean_object* v___y_6069_ = _args[13];
lean_object* v___y_6070_ = _args[14];
lean_object* v___y_6071_ = _args[15];
lean_object* v___y_6072_ = _args[16];
_start:
{
uint8_t v_bi_boxed_6073_; uint8_t v_kind_boxed_6074_; lean_object* v_res_6075_; 
v_bi_boxed_6073_ = lean_unbox(v_bi_6065_);
v_kind_boxed_6074_ = lean_unbox(v_kind_6067_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1(v_P_6056_, v___x_6057_, v_enumName_6058_, v_a_6059_, v___x_6060_, v_val_6061_, v___x_6062_, v___x_6063_, v_name_6064_, v_bi_boxed_6073_, v_type_6066_, v_kind_boxed_6074_, v___y_6068_, v___y_6069_, v___y_6070_, v___y_6071_);
v_res_6075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6075_, 0, _res.v0);
}
lean_dec(v___y_6071_);
lean_dec_ref(v___y_6070_);
lean_dec(v___y_6069_);
lean_dec_ref(v___y_6068_);
return v_res_6075_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2___lam__0(lean_object* v___x_6076_, lean_object* v_enumName_6077_, lean_object* v_a_6078_, lean_object* v___x_6079_, lean_object* v_val_6080_, lean_object* v___x_6081_, lean_object* v___x_6082_, uint8_t v___x_6083_, lean_object* v_b_6084_, lean_object* v___y_6085_, lean_object* v___y_6086_, lean_object* v___y_6087_, lean_object* v___y_6088_){
_start:
{
lean_object* v___x_6090_; uint8_t v___x_6091_; 
v___x_6090_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___lam__2___closed__1));
v___x_6091_ = 0;
lean_inc_ref(v___x_6082_);
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__1(v_b_6084_, v___x_6076_, v_enumName_6077_, v_a_6078_, v___x_6079_, v_val_6080_, v___x_6081_, v___x_6082_, v___x_6090_, v___x_6083_, v___x_6082_, v___x_6091_, v___y_6085_, v___y_6086_, v___y_6087_, v___y_6088_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2___lam__0___boxed(lean_object* v___x_6094_, lean_object* v_enumName_6095_, lean_object* v_a_6096_, lean_object* v___x_6097_, lean_object* v_val_6098_, lean_object* v___x_6099_, lean_object* v___x_6100_, lean_object* v___x_6101_, lean_object* v_b_6102_, lean_object* v___y_6103_, lean_object* v___y_6104_, lean_object* v___y_6105_, lean_object* v___y_6106_, lean_object* v___y_6107_){
_start:
{
uint8_t v___x_5129__boxed_6108_; lean_object* v_res_6109_; 
v___x_5129__boxed_6108_ = lean_unbox(v___x_6101_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2___lam__0(v___x_6094_, v_enumName_6095_, v_a_6096_, v___x_6097_, v_val_6098_, v___x_6099_, v___x_6100_, v___x_5129__boxed_6108_, v_b_6102_, v___y_6103_, v___y_6104_, v___y_6105_, v___y_6106_);
v_res_6109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6109_, 0, _res.v0);
}
lean_dec(v___y_6106_);
lean_dec_ref(v___y_6105_);
lean_dec(v___y_6104_);
lean_dec_ref(v___y_6103_);
return v_res_6109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2(lean_object* v___x_6110_, lean_object* v_enumName_6111_, lean_object* v_a_6112_, lean_object* v___x_6113_, lean_object* v_val_6114_, lean_object* v___x_6115_, lean_object* v___x_6116_, lean_object* v_name_6117_, uint8_t v_bi_6118_, lean_object* v_type_6119_, uint8_t v_kind_6120_, lean_object* v___y_6121_, lean_object* v___y_6122_, lean_object* v___y_6123_, lean_object* v___y_6124_){
_start:
{
uint8_t v___x_6126_; lean_object* v___x_6127_; lean_object* v___f_6128_; lean_object* v___y_6129_; uint8_t v___y_6130_; 
v___x_6126_ = 1;
v___x_6127_ = lean_box(v___x_6126_);
v___f_6128_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2___lam__0___boxed), 14, 8);
lean_closure_set(v___f_6128_, 0, v___x_6110_);
lean_closure_set(v___f_6128_, 1, v_enumName_6111_);
lean_closure_set(v___f_6128_, 2, v_a_6112_);
lean_closure_set(v___f_6128_, 3, v___x_6113_);
lean_closure_set(v___f_6128_, 4, v_val_6114_);
lean_closure_set(v___f_6128_, 5, v___x_6115_);
lean_closure_set(v___f_6128_, 6, v___x_6116_);
lean_closure_set(v___f_6128_, 7, v___x_6127_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_6117_, v_bi_6118_, v_type_6119_, v___f_6128_, v_kind_6120_, v___y_6121_, v___y_6122_, v___y_6123_, v___y_6124_);
v___y_6129_ = _res.v0;
v___y_6130_ = _res.v1;
}
if (v___y_6130_ == 0)
{
uint8_t v_tag_6131_; 
v_tag_6131_ = 0;
struct lean_results_1 _res = {v___y_6129_, v_tag_6131_};
return _res;
}
else
{
uint8_t v_tag_6132_; 
v_tag_6132_ = 1;
struct lean_results_1 _res = {v___y_6129_, v_tag_6132_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2___boxed(lean_object* v___x_6133_, lean_object* v_enumName_6134_, lean_object* v_a_6135_, lean_object* v___x_6136_, lean_object* v_val_6137_, lean_object* v___x_6138_, lean_object* v___x_6139_, lean_object* v_name_6140_, lean_object* v_bi_6141_, lean_object* v_type_6142_, lean_object* v_kind_6143_, lean_object* v___y_6144_, lean_object* v___y_6145_, lean_object* v___y_6146_, lean_object* v___y_6147_, lean_object* v___y_6148_){
_start:
{
uint8_t v_bi_boxed_6149_; uint8_t v_kind_boxed_6150_; lean_object* v_res_6151_; 
v_bi_boxed_6149_ = lean_unbox(v_bi_6141_);
v_kind_boxed_6150_ = lean_unbox(v_kind_6143_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2(v___x_6133_, v_enumName_6134_, v_a_6135_, v___x_6136_, v_val_6137_, v___x_6138_, v___x_6139_, v_name_6140_, v_bi_boxed_6149_, v_type_6142_, v_kind_boxed_6150_, v___y_6144_, v___y_6145_, v___y_6146_, v___y_6147_);
v_res_6151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6151_, 0, _res.v0);
}
lean_dec(v___y_6147_);
lean_dec_ref(v___y_6146_);
lean_dec(v___y_6145_);
lean_dec_ref(v___y_6144_);
return v_res_6151_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___closed__1(void){
_start:
{
lean_object* v___x_6153_; lean_object* v___x_6154_; lean_object* v___x_6155_; lean_object* v___x_6156_; lean_object* v___x_6157_; lean_object* v___x_6158_; 
v___x_6153_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0___closed__6));
v___x_6154_ = lean_unsigned_to_nat(63u);
v___x_6155_ = lean_unsigned_to_nat(402u);
v___x_6156_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___closed__0));
v___x_6157_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__2));
v___x_6158_ = l_mkPanicMessageWithDecl(v___x_6157_, v___x_6156_, v___x_6155_, v___x_6154_, v___x_6153_);
return v___x_6158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion(lean_object* v_enumName_6159_, lean_object* v_a_6160_, lean_object* v_a_6161_, lean_object* v_a_6162_, lean_object* v_a_6163_){
_start:
{
lean_object* v___y_6165_; uint8_t v___y_6166_; 
lean_inc(v_enumName_6159_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__0(v_enumName_6159_, v_a_6160_, v_a_6161_, v_a_6162_, v_a_6163_);
v___y_6165_ = _res.v0;
v___y_6166_ = _res.v1;
}
if (v___y_6166_ == 0)
{
if (lean_obj_tag(v___y_6165_) == 5)
{
lean_object* v_val_6167_; lean_object* v_toConstantVal_6168_; lean_object* v_levelParams_6169_; lean_object* v___x_6170_; lean_object* v___x_6171_; lean_object* v___x_6172_; lean_object* v___y_6173_; uint8_t v___y_6174_; 
v_val_6167_ = lean_ctor_get(v___y_6165_, 0);
lean_inc_ref(v_val_6167_);
lean_dec_ref_known(v___y_6165_, 1);
v_toConstantVal_6168_ = lean_ctor_get(v_val_6167_, 0);
v_levelParams_6169_ = lean_ctor_get(v_toConstantVal_6168_, 1);
lean_inc_n(v_levelParams_6169_, 2);
v___x_6170_ = lean_box(0);
v___x_6171_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__1(v_levelParams_6169_, v___x_6170_);
v___x_6172_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_6172_, v_a_6162_, v_a_6163_);
v___y_6173_ = _res.v0;
v___y_6174_ = _res.v1;
}
if (v___y_6174_ == 0)
{
lean_object* v___x_6175_; lean_object* v___x_6176_; lean_object* v___x_6177_; lean_object* v___x_6178_; lean_object* v___x_6179_; lean_object* v___x_6180_; lean_object* v___x_6181_; lean_object* v___x_6182_; lean_object* v___x_6183_; lean_object* v___x_6184_; uint8_t v___x_6185_; uint8_t v___x_6186_; 
lean_inc_n(v___x_6171_, 2);
lean_inc_n(v_enumName_6159_, 3);
v___x_6175_ = l_Lean_mkConst(v_enumName_6159_, v___x_6171_);
lean_inc(v___y_6173_);
v___x_6176_ = l_Lean_mkLevelParam(v___y_6173_);
lean_inc(v___x_6176_);
v___x_6177_ = l_Lean_mkSort(v___x_6176_);
v___x_6178_ = l_Lean_mkCtorIdxName(v_enumName_6159_);
v___x_6179_ = l_Lean_mkConst(v___x_6178_, v___x_6171_);
v___x_6180_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionTypeName___closed__0));
v___x_6181_ = l_Lean_Name_str___override(v_enumName_6159_, v___x_6180_);
v___x_6182_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6182_, 0, v___x_6176_);
lean_ctor_set(v___x_6182_, 1, v___x_6171_);
v___x_6183_ = l_Lean_mkConst(v___x_6181_, v___x_6182_);
v___x_6184_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType___closed__1));
v___x_6185_ = 1;
v___x_6186_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__2(v___x_6183_, v_enumName_6159_, v___y_6173_, v_levelParams_6169_, v_val_6167_, v___x_6179_, v___x_6175_, v___x_6184_, v___x_6185_, v___x_6177_, v___x_6186_, v_a_6160_, v_a_6161_, v_a_6162_, v_a_6163_);
}
else
{
uint8_t v_tag_6189_; 
lean_dec(v___x_6171_);
lean_dec(v_levelParams_6169_);
lean_dec_ref(v_val_6167_);
lean_dec(v_enumName_6159_);
v_tag_6189_ = 1;
struct lean_results_1 _res = {v___y_6173_, v_tag_6189_};
return _res;
}
}
else
{
lean_object* v___x_6190_; 
lean_dec(v___y_6165_);
lean_dec(v_enumName_6159_);
v___x_6190_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___closed__1, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___closed__1_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___closed__1);
return l_panic___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionType_spec__9(v___x_6190_, v_a_6160_, v_a_6161_, v_a_6162_, v_a_6163_);
}
}
else
{
uint8_t v_tag_6193_; 
lean_dec(v_enumName_6159_);
v_tag_6193_ = 1;
struct lean_results_1 _res = {v___y_6165_, v_tag_6193_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion___boxed(lean_object* v_enumName_6194_, lean_object* v_a_6195_, lean_object* v_a_6196_, lean_object* v_a_6197_, lean_object* v_a_6198_, lean_object* v_a_6199_){
_start:
{
lean_object* v_res_6200_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion(v_enumName_6194_, v_a_6195_, v_a_6196_, v_a_6197_, v_a_6198_);
v_res_6200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6200_, 0, _res.v0);
}
lean_dec(v_a_6198_);
lean_dec_ref(v_a_6197_);
lean_dec(v_a_6196_);
lean_dec_ref(v_a_6195_);
return v_res_6200_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum(lean_object* v_enumName_6201_, lean_object* v_a_6202_, lean_object* v_a_6203_, lean_object* v_a_6204_, lean_object* v_a_6205_){
_start:
{
lean_object* v___x_6207_; lean_object* v_env_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; uint8_t v___x_6211_; uint8_t v___x_6212_; 
v___x_6207_ = lean_st_ref_get(v_a_6205_);
v_env_6208_ = lean_ctor_get(v___x_6207_, 0);
lean_inc_ref(v_env_6208_);
lean_dec(v___x_6207_);
v___x_6209_ = lean_st_ref_get(v_a_6205_);
v___x_6210_ = ((lean_object*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkIfNatEq_spec__0_spec__0___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion_spec__0___lam__1___closed__2));
v___x_6211_ = 1;
v___x_6212_ = l_Lean_Environment_contains(v_env_6208_, v___x_6210_, v___x_6211_);
lean_dec_ref(v_env_6208_);
if (v___x_6212_ == 0)
{
lean_dec(v___x_6209_);
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore(v_enumName_6201_, v_a_6202_, v_a_6203_, v_a_6204_, v_a_6205_);
}
else
{
lean_object* v_env_6215_; lean_object* v___x_6216_; uint8_t v___x_6217_; 
v_env_6215_ = lean_ctor_get(v___x_6209_, 0);
lean_inc_ref(v_env_6215_);
lean_dec(v___x_6209_);
lean_inc(v_enumName_6201_);
v___x_6216_ = l_Lean_mkCtorIdxName(v_enumName_6201_);
v___x_6217_ = l_Lean_Environment_contains(v_env_6215_, v___x_6216_, v___x_6212_);
lean_dec(v___x_6216_);
lean_dec_ref(v_env_6215_);
if (v___x_6217_ == 0)
{
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore(v_enumName_6201_, v_a_6202_, v_a_6203_, v_a_6204_, v_a_6205_);
}
else
{
lean_object* v___y_6220_; uint8_t v___y_6221_; 
lean_inc(v_enumName_6201_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusionType(v_enumName_6201_, v_a_6202_, v_a_6203_, v_a_6204_, v_a_6205_);
v___y_6220_ = _res.v0;
v___y_6221_ = _res.v1;
}
if (v___y_6221_ == 0)
{
lean_dec(v___y_6220_);
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum_mkNoConfusion(v_enumName_6201_, v_a_6202_, v_a_6203_, v_a_6204_, v_a_6205_);
}
else
{
lean_dec(v_enumName_6201_);
struct lean_results_1 _res = {v___y_6220_, v___y_6221_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum___boxed(lean_object* v_enumName_6224_, lean_object* v_a_6225_, lean_object* v_a_6226_, lean_object* v_a_6227_, lean_object* v_a_6228_, lean_object* v_a_6229_){
_start:
{
lean_object* v_res_6230_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum(v_enumName_6224_, v_a_6225_, v_a_6226_, v_a_6227_, v_a_6228_);
v_res_6230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6230_, 0, _res.v0);
}
lean_dec(v_a_6228_);
lean_dec_ref(v_a_6227_);
lean_dec(v_a_6226_);
lean_dec_ref(v_a_6225_);
return v_res_6230_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_6231_; lean_object* v___x_6232_; lean_object* v___x_6233_; 
v___x_6231_ = lean_unsigned_to_nat(32u);
v___x_6232_ = lean_mk_empty_array_with_capacity(v___x_6231_);
v___x_6233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6233_, 0, v___x_6232_);
return v___x_6233_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_6234_; lean_object* v___x_6235_; lean_object* v___x_6236_; lean_object* v___x_6237_; lean_object* v___x_6238_; lean_object* v___x_6239_; 
v___x_6234_ = ((size_t)5ULL);
v___x_6235_ = lean_unsigned_to_nat(0u);
v___x_6236_ = lean_unsigned_to_nat(32u);
v___x_6237_ = lean_mk_empty_array_with_capacity(v___x_6236_);
v___x_6238_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__0);
v___x_6239_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_6239_, 0, v___x_6238_);
lean_ctor_set(v___x_6239_, 1, v___x_6237_);
lean_ctor_set(v___x_6239_, 2, v___x_6235_);
lean_ctor_set(v___x_6239_, 3, v___x_6235_);
lean_ctor_set_usize(v___x_6239_, 4, v___x_6234_);
return v___x_6239_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg(lean_object* v___y_6240_){
_start:
{
lean_object* v___x_6242_; lean_object* v_traceState_6243_; lean_object* v_traces_6244_; lean_object* v___x_6245_; lean_object* v_traceState_6246_; lean_object* v_env_6247_; lean_object* v_nextMacroScope_6248_; lean_object* v_ngen_6249_; lean_object* v_auxDeclNGen_6250_; lean_object* v_cache_6251_; lean_object* v_recordedDeps_6252_; lean_object* v_messages_6253_; lean_object* v_infoState_6254_; lean_object* v_snapshotTasks_6255_; lean_object* v___x_6257_; uint8_t v_isShared_6258_; uint8_t v_isSharedCheck_6274_; 
v___x_6242_ = lean_st_ref_get(v___y_6240_);
v_traceState_6243_ = lean_ctor_get(v___x_6242_, 4);
lean_inc_ref(v_traceState_6243_);
lean_dec(v___x_6242_);
v_traces_6244_ = lean_ctor_get(v_traceState_6243_, 0);
lean_inc_ref(v_traces_6244_);
lean_dec_ref(v_traceState_6243_);
v___x_6245_ = lean_st_ref_take(v___y_6240_);
v_traceState_6246_ = lean_ctor_get(v___x_6245_, 4);
v_env_6247_ = lean_ctor_get(v___x_6245_, 0);
v_nextMacroScope_6248_ = lean_ctor_get(v___x_6245_, 1);
v_ngen_6249_ = lean_ctor_get(v___x_6245_, 2);
v_auxDeclNGen_6250_ = lean_ctor_get(v___x_6245_, 3);
v_cache_6251_ = lean_ctor_get(v___x_6245_, 5);
v_recordedDeps_6252_ = lean_ctor_get(v___x_6245_, 6);
v_messages_6253_ = lean_ctor_get(v___x_6245_, 7);
v_infoState_6254_ = lean_ctor_get(v___x_6245_, 8);
v_snapshotTasks_6255_ = lean_ctor_get(v___x_6245_, 9);
v_isSharedCheck_6274_ = !lean_is_exclusive(v___x_6245_);
if (v_isSharedCheck_6274_ == 0)
{
v___x_6257_ = v___x_6245_;
v_isShared_6258_ = v_isSharedCheck_6274_;
goto v_resetjp_6256_;
}
else
{
lean_inc(v_snapshotTasks_6255_);
lean_inc(v_infoState_6254_);
lean_inc(v_messages_6253_);
lean_inc(v_recordedDeps_6252_);
lean_inc(v_cache_6251_);
lean_inc(v_traceState_6246_);
lean_inc(v_auxDeclNGen_6250_);
lean_inc(v_ngen_6249_);
lean_inc(v_nextMacroScope_6248_);
lean_inc(v_env_6247_);
lean_dec(v___x_6245_);
v___x_6257_ = lean_box(0);
v_isShared_6258_ = v_isSharedCheck_6274_;
goto v_resetjp_6256_;
}
v_resetjp_6256_:
{
uint64_t v_tid_6259_; lean_object* v___x_6261_; uint8_t v_isShared_6262_; uint8_t v_isSharedCheck_6272_; 
v_tid_6259_ = lean_ctor_get_uint64(v_traceState_6246_, sizeof(void*)*1);
v_isSharedCheck_6272_ = !lean_is_exclusive(v_traceState_6246_);
if (v_isSharedCheck_6272_ == 0)
{
lean_object* v_unused_6273_; 
v_unused_6273_ = lean_ctor_get(v_traceState_6246_, 0);
lean_dec(v_unused_6273_);
v___x_6261_ = v_traceState_6246_;
v_isShared_6262_ = v_isSharedCheck_6272_;
goto v_resetjp_6260_;
}
else
{
lean_dec(v_traceState_6246_);
v___x_6261_ = lean_box(0);
v_isShared_6262_ = v_isSharedCheck_6272_;
goto v_resetjp_6260_;
}
v_resetjp_6260_:
{
lean_object* v___x_6263_; lean_object* v___x_6265_; 
v___x_6263_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___closed__1);
if (v_isShared_6262_ == 0)
{
lean_ctor_set(v___x_6261_, 0, v___x_6263_);
v___x_6265_ = v___x_6261_;
goto v_reusejp_6264_;
}
else
{
lean_object* v_reuseFailAlloc_6271_; 
v_reuseFailAlloc_6271_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_6271_, 0, v___x_6263_);
lean_ctor_set_uint64(v_reuseFailAlloc_6271_, sizeof(void*)*1, v_tid_6259_);
v___x_6265_ = v_reuseFailAlloc_6271_;
goto v_reusejp_6264_;
}
v_reusejp_6264_:
{
lean_object* v___x_6267_; 
if (v_isShared_6258_ == 0)
{
lean_ctor_set(v___x_6257_, 4, v___x_6265_);
v___x_6267_ = v___x_6257_;
goto v_reusejp_6266_;
}
else
{
lean_object* v_reuseFailAlloc_6270_; 
v_reuseFailAlloc_6270_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6270_, 0, v_env_6247_);
lean_ctor_set(v_reuseFailAlloc_6270_, 1, v_nextMacroScope_6248_);
lean_ctor_set(v_reuseFailAlloc_6270_, 2, v_ngen_6249_);
lean_ctor_set(v_reuseFailAlloc_6270_, 3, v_auxDeclNGen_6250_);
lean_ctor_set(v_reuseFailAlloc_6270_, 4, v___x_6265_);
lean_ctor_set(v_reuseFailAlloc_6270_, 5, v_cache_6251_);
lean_ctor_set(v_reuseFailAlloc_6270_, 6, v_recordedDeps_6252_);
lean_ctor_set(v_reuseFailAlloc_6270_, 7, v_messages_6253_);
lean_ctor_set(v_reuseFailAlloc_6270_, 8, v_infoState_6254_);
lean_ctor_set(v_reuseFailAlloc_6270_, 9, v_snapshotTasks_6255_);
v___x_6267_ = v_reuseFailAlloc_6270_;
goto v_reusejp_6266_;
}
v_reusejp_6266_:
{
lean_object* v___x_6268_; uint8_t v_tag_6269_; 
v___x_6268_ = lean_st_ref_put(v___y_6240_, v___x_6267_);
v_tag_6269_ = 0;
struct lean_results_1 _res = {v_traces_6244_, v_tag_6269_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg___boxed(lean_object* v___y_6275_, lean_object* v___y_6276_){
_start:
{
lean_object* v_res_6277_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg(v___y_6275_);
v_res_6277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6277_, 0, _res.v0);
}
lean_dec(v___y_6275_);
return v_res_6277_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1(lean_object* v___y_6278_, lean_object* v___y_6279_, lean_object* v___y_6280_, lean_object* v___y_6281_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg(v___y_6281_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___boxed(lean_object* v___y_6285_, lean_object* v___y_6286_, lean_object* v___y_6287_, lean_object* v___y_6288_, lean_object* v___y_6289_){
_start:
{
lean_object* v_res_6290_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1(v___y_6285_, v___y_6286_, v___y_6287_, v___y_6288_);
v_res_6290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6290_, 0, _res.v0);
}
lean_dec(v___y_6288_);
lean_dec_ref(v___y_6287_);
lean_dec(v___y_6286_);
lean_dec_ref(v___y_6285_);
return v_res_6290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkNoConfusion___lam__0(lean_object* v_declName_6291_, lean_object* v_x_6292_, lean_object* v___y_6293_, lean_object* v___y_6294_, lean_object* v___y_6295_, lean_object* v___y_6296_){
_start:
{
lean_object* v___x_6298_; uint8_t v_tag_6299_; 
v___x_6298_ = l_Lean_MessageData_ofName(v_declName_6291_);
v_tag_6299_ = 0;
struct lean_results_1 _res = {v___x_6298_, v_tag_6299_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNoConfusion___lam__0___boxed(lean_object* v_declName_6300_, lean_object* v_x_6301_, lean_object* v___y_6302_, lean_object* v___y_6303_, lean_object* v___y_6304_, lean_object* v___y_6305_, lean_object* v___y_6306_){
_start:
{
lean_object* v_res_6307_; 
{
struct lean_results_1 _res = l_Lean_mkNoConfusion___lam__0(v_declName_6300_, v_x_6301_, v___y_6302_, v___y_6303_, v___y_6304_, v___y_6305_);
v_res_6307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6307_, 0, _res.v0);
}
lean_dec(v___y_6305_);
lean_dec_ref(v___y_6304_);
lean_dec(v___y_6303_);
lean_dec_ref(v___y_6302_);
lean_dec_ref(v_x_6301_);
return v_res_6307_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_allM___at___00Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0_spec__0(uint8_t v___x_6308_, lean_object* v_x_6309_, lean_object* v___y_6310_, lean_object* v___y_6311_, lean_object* v___y_6312_, lean_object* v___y_6313_){
_start:
{
if (!lean_is_scalar(v_x_6309_))
{
lean_object* v_head_6318_; lean_object* v_tail_6319_; lean_object* v___y_6321_; uint8_t v_a_6322_; lean_object* v___x_6325_; lean_object* v___y_6326_; uint8_t v___y_6327_; 
v_head_6318_ = lean_ctor_get(v_x_6309_, 0);
lean_inc(v_head_6318_);
v_tail_6319_ = lean_ctor_get(v_x_6309_, 1);
lean_inc(v_tail_6319_);
lean_dec_ref_known(v_x_6309_, 2);
v___x_6325_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__0(v_head_6318_, v___y_6310_, v___y_6311_, v___y_6312_, v___y_6313_);
v___y_6326_ = _res.v0;
v___y_6327_ = _res.v1;
}
if (v___y_6327_ == 0)
{
if (lean_obj_tag(v___y_6326_) == 6)
{
lean_object* v_val_6328_; lean_object* v___x_6330_; uint8_t v_isShared_6331_; uint8_t v_isSharedCheck_6338_; 
v_val_6328_ = lean_ctor_get(v___y_6326_, 0);
v_isSharedCheck_6338_ = !lean_is_exclusive(v___y_6326_);
if (v_isSharedCheck_6338_ == 0)
{
v___x_6330_ = v___y_6326_;
v_isShared_6331_ = v_isSharedCheck_6338_;
goto v_resetjp_6329_;
}
else
{
lean_inc(v_val_6328_);
lean_dec(v___y_6326_);
v___x_6330_ = lean_box(0);
v_isShared_6331_ = v_isSharedCheck_6338_;
goto v_resetjp_6329_;
}
v_resetjp_6329_:
{
lean_object* v_numFields_6332_; uint8_t v___x_6333_; lean_object* v___x_6334_; lean_object* v___x_6336_; 
v_numFields_6332_ = lean_ctor_get(v_val_6328_, 4);
lean_inc(v_numFields_6332_);
lean_dec_ref(v_val_6328_);
v___x_6333_ = lean_nat_dec_eq(v_numFields_6332_, v___x_6325_);
lean_dec(v_numFields_6332_);
v___x_6334_ = lean_box(v___x_6333_);
if (v_isShared_6331_ == 0)
{
lean_ctor_set_tag(v___x_6330_, 0);
lean_ctor_set(v___x_6330_, 0, v___x_6334_);
v___x_6336_ = v___x_6330_;
goto v_reusejp_6335_;
}
else
{
lean_object* v_reuseFailAlloc_6337_; 
v_reuseFailAlloc_6337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6337_, 0, v___x_6334_);
v___x_6336_ = v_reuseFailAlloc_6337_;
goto v_reusejp_6335_;
}
v_reusejp_6335_:
{
v___y_6321_ = v___x_6336_;
v_a_6322_ = v___x_6333_;
goto v___jp_6320_;
}
}
}
else
{
lean_object* v___x_6339_; lean_object* v___x_6340_; 
lean_dec(v___y_6326_);
v___x_6339_ = lean_box(v___x_6308_);
v___x_6340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6340_, 0, v___x_6339_);
v___y_6321_ = v___x_6340_;
v_a_6322_ = v___x_6308_;
goto v___jp_6320_;
}
}
else
{
uint8_t v_tag_6341_; 
lean_dec(v_tail_6319_);
v_tag_6341_ = 1;
struct lean_results_1 _res = {v___y_6326_, v_tag_6341_};
return _res;
}
v___jp_6320_:
{
if (v_a_6322_ == 0)
{
lean_dec(v_tail_6319_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_6321_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_6321_);
lean_dec_ref(v___y_6321_);
return _res;
}
else
{
lean_dec_ref(v___y_6321_);
v_x_6309_ = v_tail_6319_;
goto _start;
}
}
}
else
{
uint8_t v___x_6315_; uint8_t v_tag_6316_; lean_object* v___x_6317_; 
v___x_6315_ = 1;
v_tag_6316_ = 0;
v___x_6317_ = lean_box(v___x_6315_);
struct lean_results_1 _res = {v___x_6317_, v_tag_6316_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_allM___at___00Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0_spec__0___boxed(lean_object* v___x_6342_, lean_object* v_x_6343_, lean_object* v___y_6344_, lean_object* v___y_6345_, lean_object* v___y_6346_, lean_object* v___y_6347_, lean_object* v___y_6348_){
_start:
{
uint8_t v___x_6983__boxed_6349_; lean_object* v_res_6350_; 
v___x_6983__boxed_6349_ = lean_unbox(v___x_6342_);
{
struct lean_results_1 _res = l_List_allM___at___00Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0_spec__0(v___x_6983__boxed_6349_, v_x_6343_, v___y_6344_, v___y_6345_, v___y_6346_, v___y_6347_);
v_res_6350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6350_, 0, _res.v0);
}
lean_dec(v___y_6347_);
lean_dec_ref(v___y_6346_);
lean_dec(v___y_6345_);
lean_dec_ref(v___y_6344_);
return v_res_6350_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0(lean_object* v_declName_6351_, lean_object* v___y_6352_, lean_object* v___y_6353_, lean_object* v___y_6354_, lean_object* v___y_6355_){
_start:
{
lean_object* v___y_6357_; uint8_t v___y_6358_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore_spec__0(v_declName_6351_, v___y_6352_, v___y_6353_, v___y_6354_, v___y_6355_);
v___y_6357_ = _res.v0;
v___y_6358_ = _res.v1;
}
if (v___y_6358_ == 0)
{
if (lean_obj_tag(v___y_6357_) == 5)
{
lean_object* v_val_6359_; lean_object* v_toConstantVal_6360_; lean_object* v_numParams_6361_; lean_object* v_numIndices_6362_; lean_object* v_ctors_6363_; uint8_t v_isRec_6364_; uint8_t v_isUnsafe_6365_; lean_object* v_type_6366_; uint8_t v___x_6367_; 
v_val_6359_ = lean_ctor_get(v___y_6357_, 0);
lean_inc_ref(v_val_6359_);
lean_dec_ref_known(v___y_6357_, 1);
v_toConstantVal_6360_ = lean_ctor_get(v_val_6359_, 0);
v_numParams_6361_ = lean_ctor_get(v_val_6359_, 1);
lean_inc(v_numParams_6361_);
v_numIndices_6362_ = lean_ctor_get(v_val_6359_, 2);
lean_inc(v_numIndices_6362_);
v_ctors_6363_ = lean_ctor_get(v_val_6359_, 4);
lean_inc(v_ctors_6363_);
v_isRec_6364_ = lean_ctor_get_uint8(v_val_6359_, sizeof(void*)*6);
v_isUnsafe_6365_ = lean_ctor_get_uint8(v_val_6359_, sizeof(void*)*6 + 1);
v_type_6366_ = lean_ctor_get(v_toConstantVal_6360_, 2);
v___x_6367_ = l_Lean_Expr_isProp(v_type_6366_);
if (v___x_6367_ == 0)
{
lean_object* v___x_6368_; lean_object* v___x_6369_; uint8_t v___x_6370_; 
v___x_6368_ = l_Lean_InductiveVal_numTypeFormers(v_val_6359_);
lean_dec_ref(v_val_6359_);
v___x_6369_ = lean_unsigned_to_nat(1u);
v___x_6370_ = lean_nat_dec_eq(v___x_6368_, v___x_6369_);
lean_dec(v___x_6368_);
if (v___x_6370_ == 0)
{
uint8_t v_tag_6371_; lean_object* v___x_6372_; 
lean_dec(v_ctors_6363_);
lean_dec(v_numIndices_6362_);
lean_dec(v_numParams_6361_);
v_tag_6371_ = 0;
v___x_6372_ = lean_box(v___x_6370_);
struct lean_results_1 _res = {v___x_6372_, v_tag_6371_};
return _res;
}
else
{
lean_object* v___x_6373_; uint8_t v___x_6374_; 
v___x_6373_ = lean_unsigned_to_nat(0u);
v___x_6374_ = lean_nat_dec_eq(v_numIndices_6362_, v___x_6373_);
lean_dec(v_numIndices_6362_);
if (v___x_6374_ == 0)
{
uint8_t v_tag_6375_; lean_object* v___x_6376_; 
lean_dec(v_ctors_6363_);
lean_dec(v_numParams_6361_);
v_tag_6375_ = 0;
v___x_6376_ = lean_box(v___x_6374_);
struct lean_results_1 _res = {v___x_6376_, v_tag_6375_};
return _res;
}
else
{
uint8_t v___x_6377_; 
v___x_6377_ = lean_nat_dec_eq(v_numParams_6361_, v___x_6373_);
lean_dec(v_numParams_6361_);
if (v___x_6377_ == 0)
{
uint8_t v_tag_6378_; lean_object* v___x_6379_; 
lean_dec(v_ctors_6363_);
v_tag_6378_ = 0;
v___x_6379_ = lean_box(v___x_6377_);
struct lean_results_1 _res = {v___x_6379_, v_tag_6378_};
return _res;
}
else
{
uint8_t v___x_6380_; 
v___x_6380_ = l_List_isEmpty___redArg(v_ctors_6363_);
if (v___x_6380_ == 0)
{
if (v_isRec_6364_ == 0)
{
if (v_isUnsafe_6365_ == 0)
{
return l_List_allM___at___00Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0_spec__0(v_isUnsafe_6365_, v_ctors_6363_, v___y_6352_, v___y_6353_, v___y_6354_, v___y_6355_);
}
else
{
uint8_t v_tag_6383_; lean_object* v___x_6384_; 
lean_dec(v_ctors_6363_);
v_tag_6383_ = 0;
v___x_6384_ = lean_box(v_isRec_6364_);
struct lean_results_1 _res = {v___x_6384_, v_tag_6383_};
return _res;
}
}
else
{
uint8_t v_tag_6385_; lean_object* v___x_6386_; 
lean_dec(v_ctors_6363_);
v_tag_6385_ = 0;
v___x_6386_ = lean_box(v___x_6380_);
struct lean_results_1 _res = {v___x_6386_, v_tag_6385_};
return _res;
}
}
else
{
uint8_t v_tag_6387_; lean_object* v___x_6388_; 
lean_dec(v_ctors_6363_);
v_tag_6387_ = 0;
v___x_6388_ = lean_box(v___x_6367_);
struct lean_results_1 _res = {v___x_6388_, v_tag_6387_};
return _res;
}
}
}
}
}
else
{
uint8_t v___x_6389_; uint8_t v_tag_6390_; lean_object* v___x_6391_; 
lean_dec(v_ctors_6363_);
lean_dec(v_numIndices_6362_);
lean_dec(v_numParams_6361_);
lean_dec_ref(v_val_6359_);
v___x_6389_ = 0;
v_tag_6390_ = 0;
v___x_6391_ = lean_box(v___x_6389_);
struct lean_results_1 _res = {v___x_6391_, v_tag_6390_};
return _res;
}
}
else
{
uint8_t v___x_6392_; uint8_t v_tag_6393_; lean_object* v___x_6394_; 
lean_dec(v___y_6357_);
v___x_6392_ = 0;
v_tag_6393_ = 0;
v___x_6394_ = lean_box(v___x_6392_);
struct lean_results_1 _res = {v___x_6394_, v_tag_6393_};
return _res;
}
}
else
{
uint8_t v_tag_6395_; 
v_tag_6395_ = 1;
struct lean_results_1 _res = {v___y_6357_, v_tag_6395_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0___boxed(lean_object* v_declName_6396_, lean_object* v___y_6397_, lean_object* v___y_6398_, lean_object* v___y_6399_, lean_object* v___y_6400_, lean_object* v___y_6401_){
_start:
{
lean_object* v_res_6402_; 
{
struct lean_results_1 _res = l_Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0(v_declName_6396_, v___y_6397_, v___y_6398_, v___y_6399_, v___y_6400_);
v_res_6402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6402_, 0, _res.v0);
}
lean_dec(v___y_6400_);
lean_dec_ref(v___y_6399_);
lean_dec(v___y_6398_);
lean_dec_ref(v___y_6397_);
return v_res_6402_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4___redArg(lean_object* v_x_6403_){
_start:
{
if (lean_ptr_tag(v_x_6403_) == 0)
{
lean_object* v_a_6405_; uint8_t v_tag_6406_; 
v_a_6405_ = lean_ctor_get(v_x_6403_, 0);
v_tag_6406_ = 1;
lean_inc(v_a_6405_);
struct lean_results_1 _res = {v_a_6405_, v_tag_6406_};
return _res;
}
else
{
lean_object* v_a_6407_; uint8_t v_tag_6408_; 
v_a_6407_ = lean_ctor_get(v_x_6403_, 0);
v_tag_6408_ = 0;
lean_inc(v_a_6407_);
struct lean_results_1 _res = {v_a_6407_, v_tag_6408_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4___redArg___boxed(lean_object* v_x_6409_, lean_object* v___y_6410_){
_start:
{
lean_object* v_res_6411_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4___redArg(v_x_6409_);
v_res_6411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6411_, 0, _res.v0);
}
lean_dec_ref(v_x_6409_);
return v_res_6411_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__5(lean_object* v_e_6412_){
_start:
{
if (lean_ptr_tag(v_e_6412_) == 0)
{
uint8_t v___x_6413_; 
v___x_6413_ = 2;
return v___x_6413_;
}
else
{
uint8_t v___x_6414_; 
v___x_6414_ = 0;
return v___x_6414_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__5___boxed(lean_object* v_e_6415_){
_start:
{
uint8_t v_res_6416_; lean_object* v_r_6417_; 
v_res_6416_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__5(v_e_6415_);
lean_dec_ref(v_e_6415_);
v_r_6417_ = lean_box(v_res_6416_);
return v_r_6417_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3_spec__4(size_t v_sz_6418_, size_t v_i_6419_, lean_object* v_bs_6420_){
_start:
{
uint8_t v___x_6421_; 
v___x_6421_ = lean_usize_dec_lt(v_i_6419_, v_sz_6418_);
if (v___x_6421_ == 0)
{
return v_bs_6420_;
}
else
{
lean_object* v_v_6422_; lean_object* v_msg_6423_; lean_object* v___x_6424_; lean_object* v_bs_x27_6425_; size_t v___x_6426_; size_t v___x_6427_; lean_object* v___x_6428_; 
v_v_6422_ = lean_array_uget_borrowed(v_bs_6420_, v_i_6419_);
v_msg_6423_ = lean_ctor_get(v_v_6422_, 1);
lean_inc_ref(v_msg_6423_);
v___x_6424_ = lean_unsigned_to_nat(0u);
v_bs_x27_6425_ = lean_array_uset(v_bs_6420_, v_i_6419_, v___x_6424_);
v___x_6426_ = ((size_t)1ULL);
v___x_6427_ = lean_usize_add(v_i_6419_, v___x_6426_);
v___x_6428_ = lean_array_uset(v_bs_x27_6425_, v_i_6419_, v_msg_6423_);
v_i_6419_ = v___x_6427_;
v_bs_6420_ = v___x_6428_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3_spec__4___boxed(lean_object* v_sz_6430_, lean_object* v_i_6431_, lean_object* v_bs_6432_){
_start:
{
size_t v_sz_boxed_6433_; size_t v_i_boxed_6434_; lean_object* v_res_6435_; 
v_sz_boxed_6433_ = lean_unbox_usize(v_sz_6430_);
lean_dec(v_sz_6430_);
v_i_boxed_6434_ = lean_unbox_usize(v_i_6431_);
lean_dec(v_i_6431_);
v_res_6435_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3_spec__4(v_sz_boxed_6433_, v_i_boxed_6434_, v_bs_6432_);
return v_res_6435_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3(lean_object* v_oldTraces_6436_, lean_object* v_data_6437_, lean_object* v_ref_6438_, lean_object* v_msg_6439_, lean_object* v___y_6440_, lean_object* v___y_6441_, lean_object* v___y_6442_, lean_object* v___y_6443_){
_start:
{
lean_object* v_toCold_6445_; lean_object* v_currRecDepth_6446_; lean_object* v_ref_6447_; uint16_t v_optionFlags_6448_; uint8_t v_suppressElabErrors_6449_; uint8_t v_checkDeprecated_6450_; uint8_t v_isRecordingDeps_6451_; lean_object* v_ref_6452_; lean_object* v___x_6453_; lean_object* v___x_6454_; lean_object* v_traceState_6455_; lean_object* v_traces_6456_; lean_object* v___x_6457_; size_t v_sz_6458_; size_t v___x_6459_; lean_object* v___x_6460_; lean_object* v_msg_6461_; lean_object* v___y_6462_; uint8_t v___y_6463_; lean_object* v___x_6464_; lean_object* v_traceState_6465_; lean_object* v_env_6466_; lean_object* v_nextMacroScope_6467_; lean_object* v_ngen_6468_; lean_object* v_auxDeclNGen_6469_; lean_object* v_cache_6470_; lean_object* v_recordedDeps_6471_; lean_object* v_messages_6472_; lean_object* v_infoState_6473_; lean_object* v_snapshotTasks_6474_; lean_object* v___x_6476_; uint8_t v_isShared_6477_; uint8_t v_isSharedCheck_6495_; 
v_toCold_6445_ = lean_ctor_get(v___y_6442_, 0);
v_currRecDepth_6446_ = lean_ctor_get(v___y_6442_, 1);
v_ref_6447_ = lean_ctor_get(v___y_6442_, 2);
v_optionFlags_6448_ = lean_ctor_get_uint16(v___y_6442_, sizeof(void*)*3);
v_suppressElabErrors_6449_ = lean_ctor_get_uint8(v___y_6442_, sizeof(void*)*3 + 2);
v_checkDeprecated_6450_ = lean_ctor_get_uint8(v___y_6442_, sizeof(void*)*3 + 3);
v_isRecordingDeps_6451_ = lean_ctor_get_uint8(v___y_6442_, sizeof(void*)*3 + 4);
v_ref_6452_ = l_Lean_replaceRef(v_ref_6438_, v_ref_6447_);
lean_inc(v_currRecDepth_6446_);
lean_inc_ref(v_toCold_6445_);
v___x_6453_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_6453_, 0, v_toCold_6445_);
lean_ctor_set(v___x_6453_, 1, v_currRecDepth_6446_);
lean_ctor_set(v___x_6453_, 2, v_ref_6452_);
lean_ctor_set_uint16(v___x_6453_, sizeof(void*)*3, v_optionFlags_6448_);
lean_ctor_set_uint8(v___x_6453_, sizeof(void*)*3 + 2, v_suppressElabErrors_6449_);
lean_ctor_set_uint8(v___x_6453_, sizeof(void*)*3 + 3, v_checkDeprecated_6450_);
lean_ctor_set_uint8(v___x_6453_, sizeof(void*)*3 + 4, v_isRecordingDeps_6451_);
v___x_6454_ = lean_st_ref_get(v___y_6443_);
v_traceState_6455_ = lean_ctor_get(v___x_6454_, 4);
lean_inc_ref(v_traceState_6455_);
lean_dec(v___x_6454_);
v_traces_6456_ = lean_ctor_get(v_traceState_6455_, 0);
lean_inc_ref(v_traces_6456_);
lean_dec_ref(v_traceState_6455_);
v___x_6457_ = l_Lean_PersistentArray_toArray___redArg(v_traces_6456_);
lean_dec_ref(v_traces_6456_);
v_sz_6458_ = lean_array_size(v___x_6457_);
v___x_6459_ = ((size_t)0ULL);
v___x_6460_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3_spec__4(v_sz_6458_, v___x_6459_, v___x_6457_);
v_msg_6461_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_6461_, 0, v_data_6437_);
lean_ctor_set(v_msg_6461_, 1, v_msg_6439_);
lean_ctor_set(v_msg_6461_, 2, v___x_6460_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCtorArg_spec__0_spec__0_spec__4(v_msg_6461_, v___y_6440_, v___y_6441_, v___x_6453_, v___y_6443_);
v___y_6462_ = _res.v0;
v___y_6463_ = _res.v1;
}
lean_dec_ref_known(v___x_6453_, 3);
v___x_6464_ = lean_st_ref_take(v___y_6443_);
v_traceState_6465_ = lean_ctor_get(v___x_6464_, 4);
v_env_6466_ = lean_ctor_get(v___x_6464_, 0);
v_nextMacroScope_6467_ = lean_ctor_get(v___x_6464_, 1);
v_ngen_6468_ = lean_ctor_get(v___x_6464_, 2);
v_auxDeclNGen_6469_ = lean_ctor_get(v___x_6464_, 3);
v_cache_6470_ = lean_ctor_get(v___x_6464_, 5);
v_recordedDeps_6471_ = lean_ctor_get(v___x_6464_, 6);
v_messages_6472_ = lean_ctor_get(v___x_6464_, 7);
v_infoState_6473_ = lean_ctor_get(v___x_6464_, 8);
v_snapshotTasks_6474_ = lean_ctor_get(v___x_6464_, 9);
v_isSharedCheck_6495_ = !lean_is_exclusive(v___x_6464_);
if (v_isSharedCheck_6495_ == 0)
{
v___x_6476_ = v___x_6464_;
v_isShared_6477_ = v_isSharedCheck_6495_;
goto v_resetjp_6475_;
}
else
{
lean_inc(v_snapshotTasks_6474_);
lean_inc(v_infoState_6473_);
lean_inc(v_messages_6472_);
lean_inc(v_recordedDeps_6471_);
lean_inc(v_cache_6470_);
lean_inc(v_traceState_6465_);
lean_inc(v_auxDeclNGen_6469_);
lean_inc(v_ngen_6468_);
lean_inc(v_nextMacroScope_6467_);
lean_inc(v_env_6466_);
lean_dec(v___x_6464_);
v___x_6476_ = lean_box(0);
v_isShared_6477_ = v_isSharedCheck_6495_;
goto v_resetjp_6475_;
}
v_resetjp_6475_:
{
uint64_t v_tid_6478_; lean_object* v___x_6480_; uint8_t v_isShared_6481_; uint8_t v_isSharedCheck_6493_; 
v_tid_6478_ = lean_ctor_get_uint64(v_traceState_6465_, sizeof(void*)*1);
v_isSharedCheck_6493_ = !lean_is_exclusive(v_traceState_6465_);
if (v_isSharedCheck_6493_ == 0)
{
lean_object* v_unused_6494_; 
v_unused_6494_ = lean_ctor_get(v_traceState_6465_, 0);
lean_dec(v_unused_6494_);
v___x_6480_ = v_traceState_6465_;
v_isShared_6481_ = v_isSharedCheck_6493_;
goto v_resetjp_6479_;
}
else
{
lean_dec(v_traceState_6465_);
v___x_6480_ = lean_box(0);
v_isShared_6481_ = v_isSharedCheck_6493_;
goto v_resetjp_6479_;
}
v_resetjp_6479_:
{
lean_object* v___x_6482_; lean_object* v___x_6483_; lean_object* v___x_6484_; lean_object* v___x_6486_; 
v___x_6482_ = lean_box(0);
v___x_6483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6483_, 0, v_ref_6438_);
lean_ctor_set(v___x_6483_, 1, v___y_6462_);
v___x_6484_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_6436_, v___x_6483_);
if (v_isShared_6481_ == 0)
{
lean_ctor_set(v___x_6480_, 0, v___x_6484_);
v___x_6486_ = v___x_6480_;
goto v_reusejp_6485_;
}
else
{
lean_object* v_reuseFailAlloc_6492_; 
v_reuseFailAlloc_6492_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_6492_, 0, v___x_6484_);
lean_ctor_set_uint64(v_reuseFailAlloc_6492_, sizeof(void*)*1, v_tid_6478_);
v___x_6486_ = v_reuseFailAlloc_6492_;
goto v_reusejp_6485_;
}
v_reusejp_6485_:
{
lean_object* v___x_6488_; 
if (v_isShared_6477_ == 0)
{
lean_ctor_set(v___x_6476_, 4, v___x_6486_);
v___x_6488_ = v___x_6476_;
goto v_reusejp_6487_;
}
else
{
lean_object* v_reuseFailAlloc_6491_; 
v_reuseFailAlloc_6491_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6491_, 0, v_env_6466_);
lean_ctor_set(v_reuseFailAlloc_6491_, 1, v_nextMacroScope_6467_);
lean_ctor_set(v_reuseFailAlloc_6491_, 2, v_ngen_6468_);
lean_ctor_set(v_reuseFailAlloc_6491_, 3, v_auxDeclNGen_6469_);
lean_ctor_set(v_reuseFailAlloc_6491_, 4, v___x_6486_);
lean_ctor_set(v_reuseFailAlloc_6491_, 5, v_cache_6470_);
lean_ctor_set(v_reuseFailAlloc_6491_, 6, v_recordedDeps_6471_);
lean_ctor_set(v_reuseFailAlloc_6491_, 7, v_messages_6472_);
lean_ctor_set(v_reuseFailAlloc_6491_, 8, v_infoState_6473_);
lean_ctor_set(v_reuseFailAlloc_6491_, 9, v_snapshotTasks_6474_);
v___x_6488_ = v_reuseFailAlloc_6491_;
goto v_reusejp_6487_;
}
v_reusejp_6487_:
{
lean_object* v___x_6489_; uint8_t v_tag_6490_; 
v___x_6489_ = lean_st_ref_put(v___y_6443_, v___x_6488_);
v_tag_6490_ = 0;
struct lean_results_1 _res = {v___x_6482_, v_tag_6490_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3___boxed(lean_object* v_oldTraces_6496_, lean_object* v_data_6497_, lean_object* v_ref_6498_, lean_object* v_msg_6499_, lean_object* v___y_6500_, lean_object* v___y_6501_, lean_object* v___y_6502_, lean_object* v___y_6503_, lean_object* v___y_6504_){
_start:
{
lean_object* v_res_6505_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3(v_oldTraces_6496_, v_data_6497_, v_ref_6498_, v_msg_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_);
v_res_6505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6505_, 0, _res.v0);
}
lean_dec(v___y_6503_);
lean_dec_ref(v___y_6502_);
lean_dec(v___y_6501_);
lean_dec_ref(v___y_6500_);
return v_res_6505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__6(lean_object* v_opts_6506_, lean_object* v_opt_6507_){
_start:
{
lean_object* v_name_6508_; lean_object* v_defValue_6509_; lean_object* v_map_6510_; lean_object* v___x_6511_; 
v_name_6508_ = lean_ctor_get(v_opt_6507_, 0);
v_defValue_6509_ = lean_ctor_get(v_opt_6507_, 1);
v_map_6510_ = lean_ctor_get(v_opts_6506_, 0);
v___x_6511_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_6510_, v_name_6508_);
if (!lean_is_scalar(v___x_6511_))
{
lean_object* v_val_6512_; 
v_val_6512_ = lean_ctor_get(v___x_6511_, 0);
lean_inc(v_val_6512_);
lean_dec_ref_known(v___x_6511_, 1);
if (lean_obj_tag(v_val_6512_) == 3)
{
lean_object* v_v_6513_; 
v_v_6513_ = lean_ctor_get(v_val_6512_, 0);
lean_inc(v_v_6513_);
lean_dec_ref_known(v_val_6512_, 1);
return v_v_6513_;
}
else
{
lean_dec(v_val_6512_);
lean_inc(v_defValue_6509_);
return v_defValue_6509_;
}
}
else
{
lean_inc(v_defValue_6509_);
return v_defValue_6509_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__6___boxed(lean_object* v_opts_6514_, lean_object* v_opt_6515_){
_start:
{
lean_object* v_res_6516_; 
v_res_6516_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__6(v_opts_6514_, v_opt_6515_);
lean_dec_ref(v_opt_6515_);
lean_dec_ref(v_opts_6514_);
return v_res_6516_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___closed__1(void){
_start:
{
lean_object* v___x_6518_; lean_object* v___x_6519_; 
v___x_6518_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___closed__0));
v___x_6519_ = l_Lean_stringToMessageData(v___x_6518_);
return v___x_6519_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2(lean_object* v_cls_6520_, uint8_t v_collapsed_6521_, lean_object* v_tag_6522_, lean_object* v_opts_6523_, uint8_t v_clsEnabled_6524_, lean_object* v_oldTraces_6525_, lean_object* v_msg_6526_, lean_object* v_resStartStop_6527_, lean_object* v___y_6528_, lean_object* v___y_6529_, lean_object* v___y_6530_, lean_object* v___y_6531_){
_start:
{
lean_object* v_fst_6533_; lean_object* v_snd_6534_; lean_object* v___y_6536_; lean_object* v___y_6537_; lean_object* v_data_6538_; lean_object* v_fst_6543_; lean_object* v_snd_6544_; lean_object* v___x_6545_; uint8_t v___x_6546_; lean_object* v___y_6548_; lean_object* v_a_6549_; uint8_t v___y_6564_; double v___y_6597_; 
v_fst_6533_ = lean_ctor_get(v_resStartStop_6527_, 0);
lean_inc(v_fst_6533_);
v_snd_6534_ = lean_ctor_get(v_resStartStop_6527_, 1);
lean_inc(v_snd_6534_);
lean_dec_ref(v_resStartStop_6527_);
v_fst_6543_ = lean_ctor_get(v_snd_6534_, 0);
lean_inc(v_fst_6543_);
v_snd_6544_ = lean_ctor_get(v_snd_6534_, 1);
lean_inc(v_snd_6544_);
lean_dec(v_snd_6534_);
v___x_6545_ = l_Lean_trace_profiler;
v___x_6546_ = l_Lean_Option_get___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__0(v_opts_6523_, v___x_6545_);
if (v___x_6546_ == 0)
{
v___y_6564_ = v___x_6546_;
goto v___jp_6563_;
}
else
{
lean_object* v___x_6602_; uint8_t v___x_6603_; 
v___x_6602_ = l_Lean_trace_profiler_useHeartbeats;
v___x_6603_ = l_Lean_Option_get___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__0(v_opts_6523_, v___x_6602_);
if (v___x_6603_ == 0)
{
lean_object* v___x_6604_; lean_object* v___x_6605_; double v___x_6606_; double v___x_6607_; double v___x_6608_; 
v___x_6604_ = l_Lean_trace_profiler_threshold;
v___x_6605_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__6(v_opts_6523_, v___x_6604_);
v___x_6606_ = lean_float_of_nat(v___x_6605_);
lean_dec(v___x_6605_);
v___x_6607_ = lean_float_of_bits(4652007308841189376ULL);
v___x_6608_ = lean_float_div(v___x_6606_, v___x_6607_);
v___y_6597_ = v___x_6608_;
goto v___jp_6596_;
}
else
{
lean_object* v___x_6609_; lean_object* v___x_6610_; double v___x_6611_; 
v___x_6609_ = l_Lean_trace_profiler_threshold;
v___x_6610_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__6(v_opts_6523_, v___x_6609_);
v___x_6611_ = lean_float_of_nat(v___x_6610_);
lean_dec(v___x_6610_);
v___y_6597_ = v___x_6611_;
goto v___jp_6596_;
}
}
v___jp_6535_:
{
lean_object* v___y_6539_; uint8_t v___y_6540_; 
lean_inc(v___y_6536_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__3(v_oldTraces_6525_, v_data_6538_, v___y_6536_, v___y_6537_, v___y_6528_, v___y_6529_, v___y_6530_, v___y_6531_);
v___y_6539_ = _res.v0;
v___y_6540_ = _res.v1;
}
if (v___y_6540_ == 0)
{
lean_object* v___y_6541_; uint8_t v___y_6542_; 
lean_dec(v___y_6539_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4___redArg(v_fst_6533_);
v___y_6541_ = _res.v0;
v___y_6542_ = _res.v1;
}
lean_dec(v_fst_6533_);
struct lean_results_1 _res = {v___y_6541_, v___y_6542_};
return _res;
}
else
{
lean_dec(v_fst_6533_);
struct lean_results_1 _res = {v___y_6539_, v___y_6540_};
return _res;
}
}
v___jp_6547_:
{
uint8_t v_result_6550_; lean_object* v___x_6551_; lean_object* v___x_6552_; double v___x_6553_; lean_object* v_data_6554_; 
v_result_6550_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__5(v_fst_6533_);
v___x_6551_ = lean_box(v_result_6550_);
v___x_6552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6552_, 0, v___x_6551_);
v___x_6553_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_6522_);
lean_inc_ref(v___x_6552_);
lean_inc(v_cls_6520_);
v_data_6554_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_6554_, 0, v_cls_6520_);
lean_ctor_set(v_data_6554_, 1, v___x_6552_);
lean_ctor_set(v_data_6554_, 2, v_tag_6522_);
lean_ctor_set_float(v_data_6554_, sizeof(void*)*3, v___x_6553_);
lean_ctor_set_float(v_data_6554_, sizeof(void*)*3 + 8, v___x_6553_);
lean_ctor_set_uint8(v_data_6554_, sizeof(void*)*3 + 16, v_collapsed_6521_);
if (v___x_6546_ == 0)
{
lean_dec_ref_known(v___x_6552_, 1);
lean_dec(v_snd_6544_);
lean_dec(v_fst_6543_);
lean_dec_ref(v_tag_6522_);
lean_dec(v_cls_6520_);
v___y_6536_ = v___y_6548_;
v___y_6537_ = v_a_6549_;
v_data_6538_ = v_data_6554_;
goto v___jp_6535_;
}
else
{
lean_object* v_data_6555_; double v___x_6556_; double v___x_6557_; 
lean_dec_ref_known(v_data_6554_, 3);
v_data_6555_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_6555_, 0, v_cls_6520_);
lean_ctor_set(v_data_6555_, 1, v___x_6552_);
lean_ctor_set(v_data_6555_, 2, v_tag_6522_);
v___x_6556_ = lean_unbox_float(v_fst_6543_);
lean_dec(v_fst_6543_);
lean_ctor_set_float(v_data_6555_, sizeof(void*)*3, v___x_6556_);
v___x_6557_ = lean_unbox_float(v_snd_6544_);
lean_dec(v_snd_6544_);
lean_ctor_set_float(v_data_6555_, sizeof(void*)*3 + 8, v___x_6557_);
lean_ctor_set_uint8(v_data_6555_, sizeof(void*)*3 + 16, v_collapsed_6521_);
v___y_6536_ = v___y_6548_;
v___y_6537_ = v_a_6549_;
v_data_6538_ = v_data_6555_;
goto v___jp_6535_;
}
}
v___jp_6558_:
{
lean_object* v_ref_6559_; lean_object* v___x_6560_; 
v_ref_6559_ = lean_ctor_get(v___y_6530_, 2);
lean_inc(v___y_6531_);
lean_inc_ref(v___y_6530_);
lean_inc(v___y_6529_);
lean_inc_ref(v___y_6528_);
lean_inc(v_fst_6533_);
v___x_6560_ = lean_apply_6(v_msg_6526_, v_fst_6533_, v___y_6528_, v___y_6529_, v___y_6530_, v___y_6531_, lean_box(0));
if (lean_ptr_tag(v___x_6560_) == 0)
{
lean_object* v_a_6561_; 
v_a_6561_ = lean_ctor_get(v___x_6560_, 0);
lean_inc(v_a_6561_);
lean_dec_ref_known(v___x_6560_, 1);
v___y_6548_ = v_ref_6559_;
v_a_6549_ = v_a_6561_;
goto v___jp_6547_;
}
else
{
lean_object* v___x_6562_; 
lean_dec_ref_known(v___x_6560_, 1);
v___x_6562_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___closed__1);
v___y_6548_ = v_ref_6559_;
v_a_6549_ = v___x_6562_;
goto v___jp_6547_;
}
}
v___jp_6563_:
{
if (v_clsEnabled_6524_ == 0)
{
if (v___y_6564_ == 0)
{
lean_object* v___x_6565_; lean_object* v_traceState_6566_; lean_object* v_env_6567_; lean_object* v_nextMacroScope_6568_; lean_object* v_ngen_6569_; lean_object* v_auxDeclNGen_6570_; lean_object* v_cache_6571_; lean_object* v_recordedDeps_6572_; lean_object* v_messages_6573_; lean_object* v_infoState_6574_; lean_object* v_snapshotTasks_6575_; lean_object* v___x_6577_; uint8_t v_isShared_6578_; uint8_t v_isSharedCheck_6595_; 
lean_dec(v_snd_6544_);
lean_dec(v_fst_6543_);
lean_dec_ref(v_msg_6526_);
lean_dec_ref(v_tag_6522_);
lean_dec(v_cls_6520_);
v___x_6565_ = lean_st_ref_take(v___y_6531_);
v_traceState_6566_ = lean_ctor_get(v___x_6565_, 4);
v_env_6567_ = lean_ctor_get(v___x_6565_, 0);
v_nextMacroScope_6568_ = lean_ctor_get(v___x_6565_, 1);
v_ngen_6569_ = lean_ctor_get(v___x_6565_, 2);
v_auxDeclNGen_6570_ = lean_ctor_get(v___x_6565_, 3);
v_cache_6571_ = lean_ctor_get(v___x_6565_, 5);
v_recordedDeps_6572_ = lean_ctor_get(v___x_6565_, 6);
v_messages_6573_ = lean_ctor_get(v___x_6565_, 7);
v_infoState_6574_ = lean_ctor_get(v___x_6565_, 8);
v_snapshotTasks_6575_ = lean_ctor_get(v___x_6565_, 9);
v_isSharedCheck_6595_ = !lean_is_exclusive(v___x_6565_);
if (v_isSharedCheck_6595_ == 0)
{
v___x_6577_ = v___x_6565_;
v_isShared_6578_ = v_isSharedCheck_6595_;
goto v_resetjp_6576_;
}
else
{
lean_inc(v_snapshotTasks_6575_);
lean_inc(v_infoState_6574_);
lean_inc(v_messages_6573_);
lean_inc(v_recordedDeps_6572_);
lean_inc(v_cache_6571_);
lean_inc(v_traceState_6566_);
lean_inc(v_auxDeclNGen_6570_);
lean_inc(v_ngen_6569_);
lean_inc(v_nextMacroScope_6568_);
lean_inc(v_env_6567_);
lean_dec(v___x_6565_);
v___x_6577_ = lean_box(0);
v_isShared_6578_ = v_isSharedCheck_6595_;
goto v_resetjp_6576_;
}
v_resetjp_6576_:
{
uint64_t v_tid_6579_; lean_object* v_traces_6580_; lean_object* v___x_6582_; uint8_t v_isShared_6583_; uint8_t v_isSharedCheck_6594_; 
v_tid_6579_ = lean_ctor_get_uint64(v_traceState_6566_, sizeof(void*)*1);
v_traces_6580_ = lean_ctor_get(v_traceState_6566_, 0);
v_isSharedCheck_6594_ = !lean_is_exclusive(v_traceState_6566_);
if (v_isSharedCheck_6594_ == 0)
{
v___x_6582_ = v_traceState_6566_;
v_isShared_6583_ = v_isSharedCheck_6594_;
goto v_resetjp_6581_;
}
else
{
lean_inc(v_traces_6580_);
lean_dec(v_traceState_6566_);
v___x_6582_ = lean_box(0);
v_isShared_6583_ = v_isSharedCheck_6594_;
goto v_resetjp_6581_;
}
v_resetjp_6581_:
{
lean_object* v___x_6584_; lean_object* v___x_6586_; 
v___x_6584_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_6525_, v_traces_6580_);
lean_dec_ref(v_traces_6580_);
if (v_isShared_6583_ == 0)
{
lean_ctor_set(v___x_6582_, 0, v___x_6584_);
v___x_6586_ = v___x_6582_;
goto v_reusejp_6585_;
}
else
{
lean_object* v_reuseFailAlloc_6593_; 
v_reuseFailAlloc_6593_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_6593_, 0, v___x_6584_);
lean_ctor_set_uint64(v_reuseFailAlloc_6593_, sizeof(void*)*1, v_tid_6579_);
v___x_6586_ = v_reuseFailAlloc_6593_;
goto v_reusejp_6585_;
}
v_reusejp_6585_:
{
lean_object* v___x_6588_; 
if (v_isShared_6578_ == 0)
{
lean_ctor_set(v___x_6577_, 4, v___x_6586_);
v___x_6588_ = v___x_6577_;
goto v_reusejp_6587_;
}
else
{
lean_object* v_reuseFailAlloc_6592_; 
v_reuseFailAlloc_6592_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6592_, 0, v_env_6567_);
lean_ctor_set(v_reuseFailAlloc_6592_, 1, v_nextMacroScope_6568_);
lean_ctor_set(v_reuseFailAlloc_6592_, 2, v_ngen_6569_);
lean_ctor_set(v_reuseFailAlloc_6592_, 3, v_auxDeclNGen_6570_);
lean_ctor_set(v_reuseFailAlloc_6592_, 4, v___x_6586_);
lean_ctor_set(v_reuseFailAlloc_6592_, 5, v_cache_6571_);
lean_ctor_set(v_reuseFailAlloc_6592_, 6, v_recordedDeps_6572_);
lean_ctor_set(v_reuseFailAlloc_6592_, 7, v_messages_6573_);
lean_ctor_set(v_reuseFailAlloc_6592_, 8, v_infoState_6574_);
lean_ctor_set(v_reuseFailAlloc_6592_, 9, v_snapshotTasks_6575_);
v___x_6588_ = v_reuseFailAlloc_6592_;
goto v_reusejp_6587_;
}
v_reusejp_6587_:
{
lean_object* v___x_6589_; lean_object* v___y_6590_; uint8_t v___y_6591_; 
v___x_6589_ = lean_st_ref_put(v___y_6531_, v___x_6588_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4___redArg(v_fst_6533_);
v___y_6590_ = _res.v0;
v___y_6591_ = _res.v1;
}
lean_dec(v_fst_6533_);
struct lean_results_1 _res = {v___y_6590_, v___y_6591_};
return _res;
}
}
}
}
}
else
{
goto v___jp_6558_;
}
}
else
{
goto v___jp_6558_;
}
}
v___jp_6596_:
{
double v___x_6598_; double v___x_6599_; double v___x_6600_; uint8_t v___x_6601_; 
v___x_6598_ = lean_unbox_float(v_snd_6544_);
v___x_6599_ = lean_unbox_float(v_fst_6543_);
v___x_6600_ = lean_float_sub(v___x_6598_, v___x_6599_);
v___x_6601_ = lean_float_decLt(v___y_6597_, v___x_6600_);
v___y_6564_ = v___x_6601_;
goto v___jp_6563_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2___boxed(lean_object* v_cls_6612_, lean_object* v_collapsed_6613_, lean_object* v_tag_6614_, lean_object* v_opts_6615_, lean_object* v_clsEnabled_6616_, lean_object* v_oldTraces_6617_, lean_object* v_msg_6618_, lean_object* v_resStartStop_6619_, lean_object* v___y_6620_, lean_object* v___y_6621_, lean_object* v___y_6622_, lean_object* v___y_6623_, lean_object* v___y_6624_){
_start:
{
uint8_t v_collapsed_boxed_6625_; uint8_t v_clsEnabled_boxed_6626_; lean_object* v_res_6627_; 
v_collapsed_boxed_6625_ = lean_unbox(v_collapsed_6613_);
v_clsEnabled_boxed_6626_ = lean_unbox(v_clsEnabled_6616_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2(v_cls_6612_, v_collapsed_boxed_6625_, v_tag_6614_, v_opts_6615_, v_clsEnabled_boxed_6626_, v_oldTraces_6617_, v_msg_6618_, v_resStartStop_6619_, v___y_6620_, v___y_6621_, v___y_6622_, v___y_6623_);
v_res_6627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6627_, 0, _res.v0);
}
lean_dec(v___y_6623_);
lean_dec_ref(v___y_6622_);
lean_dec(v___y_6621_);
lean_dec_ref(v___y_6620_);
lean_dec_ref(v_opts_6615_);
return v_res_6627_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkNoConfusion(lean_object* v_declName_6628_, lean_object* v_a_6629_, lean_object* v_a_6630_, lean_object* v_a_6631_, lean_object* v_a_6632_){
_start:
{
lean_object* v_toCold_6634_; lean_object* v_options_6635_; uint8_t v_hasTrace_6636_; 
v_toCold_6634_ = lean_ctor_get(v_a_6631_, 0);
v_options_6635_ = lean_ctor_get(v_toCold_6634_, 2);
v_hasTrace_6636_ = lean_ctor_get_uint8(v_options_6635_, sizeof(void*)*1);
if (v_hasTrace_6636_ == 0)
{
lean_object* v___y_6637_; uint8_t v___y_6638_; 
lean_inc(v_declName_6628_);
{
struct lean_results_1 _res = l_Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
v___y_6637_ = _res.v0;
v___y_6638_ = _res.v1;
}
if (v___y_6638_ == 0)
{
uint8_t v___x_6639_; 
v___x_6639_ = lean_unbox(v___y_6637_);
lean_dec(v___y_6637_);
if (v___x_6639_ == 0)
{
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
}
else
{
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
}
}
else
{
uint8_t v_tag_6644_; 
lean_dec(v_declName_6628_);
v_tag_6644_ = 1;
struct lean_results_1 _res = {v___y_6637_, v_tag_6644_};
return _res;
}
}
else
{
lean_object* v_inheritedTraceOptions_6645_; lean_object* v___f_6646_; lean_object* v___x_6647_; lean_object* v___x_6648_; lean_object* v___x_6649_; uint8_t v___x_6650_; lean_object* v___y_6652_; lean_object* v___y_6653_; lean_object* v_a_6654_; lean_object* v___y_6668_; lean_object* v___y_6669_; lean_object* v_a_6670_; lean_object* v___y_6673_; lean_object* v___y_6674_; lean_object* v___y_6675_; lean_object* v___y_6686_; lean_object* v___y_6687_; lean_object* v_a_6688_; lean_object* v___y_6699_; lean_object* v___y_6700_; lean_object* v_a_6701_; lean_object* v___y_6704_; lean_object* v___y_6705_; lean_object* v___y_6706_; 
v_inheritedTraceOptions_6645_ = lean_ctor_get(v_toCold_6634_, 11);
lean_inc(v_declName_6628_);
v___f_6646_ = lean_alloc_closure((void*)(l_Lean_mkNoConfusion___lam__0___boxed), 7, 1);
lean_closure_set(v___f_6646_, 0, v_declName_6628_);
v___x_6647_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1));
v___x_6648_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__0___closed__0));
v___x_6649_ = lean_obj_once(&l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__2, &l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__2_once, _init_l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCoreImp___closed__2);
v___x_6650_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6645_, v_options_6635_, v___x_6649_);
if (v___x_6650_ == 0)
{
lean_object* v___x_6733_; uint8_t v___x_6734_; 
v___x_6733_ = l_Lean_trace_profiler;
v___x_6734_ = l_Lean_Option_get___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__0(v_options_6635_, v___x_6733_);
if (v___x_6734_ == 0)
{
lean_object* v___y_6735_; uint8_t v___y_6736_; 
lean_dec_ref(v___f_6646_);
lean_inc(v_declName_6628_);
{
struct lean_results_1 _res = l_Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
v___y_6735_ = _res.v0;
v___y_6736_ = _res.v1;
}
if (v___y_6736_ == 0)
{
uint8_t v___x_6737_; 
v___x_6737_ = lean_unbox(v___y_6735_);
lean_dec(v___y_6735_);
if (v___x_6737_ == 0)
{
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
}
else
{
return l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
}
}
else
{
uint8_t v_tag_6742_; 
lean_dec(v_declName_6628_);
v_tag_6742_ = 1;
struct lean_results_1 _res = {v___y_6735_, v_tag_6742_};
return _res;
}
}
else
{
goto v___jp_6716_;
}
}
else
{
goto v___jp_6716_;
}
v___jp_6651_:
{
lean_object* v___x_6655_; double v___x_6656_; double v___x_6657_; double v___x_6658_; double v___x_6659_; double v___x_6660_; lean_object* v___x_6661_; lean_object* v___x_6662_; lean_object* v___x_6663_; lean_object* v___x_6664_; 
v___x_6655_ = lean_io_mono_nanos_now();
v___x_6656_ = lean_float_of_nat(v___y_6653_);
lean_dec(v___y_6653_);
v___x_6657_ = lean_float_of_bits(4741671816366391296ULL);
v___x_6658_ = lean_float_div(v___x_6656_, v___x_6657_);
v___x_6659_ = lean_float_of_nat(v___x_6655_);
lean_dec(v___x_6655_);
v___x_6660_ = lean_float_div(v___x_6659_, v___x_6657_);
v___x_6661_ = lean_box_float(v___x_6658_);
v___x_6662_ = lean_box_float(v___x_6660_);
v___x_6663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6663_, 0, v___x_6661_);
lean_ctor_set(v___x_6663_, 1, v___x_6662_);
v___x_6664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6664_, 0, v_a_6654_);
lean_ctor_set(v___x_6664_, 1, v___x_6663_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2(v___x_6647_, v_hasTrace_6636_, v___x_6648_, v_options_6635_, v___x_6650_, v___y_6652_, v___f_6646_, v___x_6664_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
}
v___jp_6667_:
{
lean_object* v___x_6671_; 
v___x_6671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6671_, 0, v_a_6670_);
v___y_6652_ = v___y_6668_;
v___y_6653_ = v___y_6669_;
v_a_6654_ = v___x_6671_;
goto v___jp_6651_;
}
v___jp_6672_:
{
if (lean_ptr_tag(v___y_6675_) == 0)
{
lean_object* v_a_6676_; lean_object* v___x_6678_; uint8_t v_isShared_6679_; uint8_t v_isSharedCheck_6683_; 
v_a_6676_ = lean_ctor_get(v___y_6675_, 0);
v_isSharedCheck_6683_ = !lean_is_exclusive(v___y_6675_);
if (v_isSharedCheck_6683_ == 0)
{
v___x_6678_ = v___y_6675_;
v_isShared_6679_ = v_isSharedCheck_6683_;
goto v_resetjp_6677_;
}
else
{
lean_inc(v_a_6676_);
lean_dec(v___y_6675_);
v___x_6678_ = lean_box(0);
v_isShared_6679_ = v_isSharedCheck_6683_;
goto v_resetjp_6677_;
}
v_resetjp_6677_:
{
lean_object* v___x_6681_; 
if (v_isShared_6679_ == 0)
{
lean_ctor_set_tag(v___x_6678_, 1);
v___x_6681_ = v___x_6678_;
goto v_reusejp_6680_;
}
else
{
lean_object* v_reuseFailAlloc_6682_; 
v_reuseFailAlloc_6682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6682_, 0, v_a_6676_);
v___x_6681_ = v_reuseFailAlloc_6682_;
goto v_reusejp_6680_;
}
v_reusejp_6680_:
{
v___y_6652_ = v___y_6673_;
v___y_6653_ = v___y_6674_;
v_a_6654_ = v___x_6681_;
goto v___jp_6651_;
}
}
}
else
{
lean_object* v_a_6684_; 
v_a_6684_ = lean_ctor_get(v___y_6675_, 0);
lean_inc(v_a_6684_);
lean_dec_ref_known(v___y_6675_, 1);
v___y_6668_ = v___y_6673_;
v___y_6669_ = v___y_6674_;
v_a_6670_ = v_a_6684_;
goto v___jp_6667_;
}
}
v___jp_6685_:
{
lean_object* v___x_6689_; double v___x_6690_; double v___x_6691_; lean_object* v___x_6692_; lean_object* v___x_6693_; lean_object* v___x_6694_; lean_object* v___x_6695_; 
v___x_6689_ = lean_io_get_num_heartbeats();
v___x_6690_ = lean_float_of_nat(v___y_6687_);
lean_dec(v___y_6687_);
v___x_6691_ = lean_float_of_nat(v___x_6689_);
lean_dec(v___x_6689_);
v___x_6692_ = lean_box_float(v___x_6690_);
v___x_6693_ = lean_box_float(v___x_6691_);
v___x_6694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6694_, 0, v___x_6692_);
lean_ctor_set(v___x_6694_, 1, v___x_6693_);
v___x_6695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6695_, 0, v_a_6688_);
lean_ctor_set(v___x_6695_, 1, v___x_6694_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2(v___x_6647_, v_hasTrace_6636_, v___x_6648_, v_options_6635_, v___x_6650_, v___y_6686_, v___f_6646_, v___x_6695_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
}
v___jp_6698_:
{
lean_object* v___x_6702_; 
v___x_6702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6702_, 0, v_a_6701_);
v___y_6686_ = v___y_6699_;
v___y_6687_ = v___y_6700_;
v_a_6688_ = v___x_6702_;
goto v___jp_6685_;
}
v___jp_6703_:
{
if (lean_ptr_tag(v___y_6706_) == 0)
{
lean_object* v_a_6707_; lean_object* v___x_6709_; uint8_t v_isShared_6710_; uint8_t v_isSharedCheck_6714_; 
v_a_6707_ = lean_ctor_get(v___y_6706_, 0);
v_isSharedCheck_6714_ = !lean_is_exclusive(v___y_6706_);
if (v_isSharedCheck_6714_ == 0)
{
v___x_6709_ = v___y_6706_;
v_isShared_6710_ = v_isSharedCheck_6714_;
goto v_resetjp_6708_;
}
else
{
lean_inc(v_a_6707_);
lean_dec(v___y_6706_);
v___x_6709_ = lean_box(0);
v_isShared_6710_ = v_isSharedCheck_6714_;
goto v_resetjp_6708_;
}
v_resetjp_6708_:
{
lean_object* v___x_6712_; 
if (v_isShared_6710_ == 0)
{
lean_ctor_set_tag(v___x_6709_, 1);
v___x_6712_ = v___x_6709_;
goto v_reusejp_6711_;
}
else
{
lean_object* v_reuseFailAlloc_6713_; 
v_reuseFailAlloc_6713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6713_, 0, v_a_6707_);
v___x_6712_ = v_reuseFailAlloc_6713_;
goto v_reusejp_6711_;
}
v_reusejp_6711_:
{
v___y_6686_ = v___y_6704_;
v___y_6687_ = v___y_6705_;
v_a_6688_ = v___x_6712_;
goto v___jp_6685_;
}
}
}
else
{
lean_object* v_a_6715_; 
v_a_6715_ = lean_ctor_get(v___y_6706_, 0);
lean_inc(v_a_6715_);
lean_dec_ref_known(v___y_6706_, 1);
v___y_6699_ = v___y_6704_;
v___y_6700_ = v___y_6705_;
v_a_6701_ = v_a_6715_;
goto v___jp_6698_;
}
}
v___jp_6716_:
{
lean_object* v___y_6717_; uint8_t v___y_6718_; lean_object* v___x_6719_; uint8_t v___x_6720_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkNoConfusion_spec__1___redArg(v_a_6632_);
v___y_6717_ = _res.v0;
v___y_6718_ = _res.v1;
}
v___x_6719_ = l_Lean_trace_profiler_useHeartbeats;
v___x_6720_ = l_Lean_Option_get___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_canUseLinear_spec__0(v_options_6635_, v___x_6719_);
if (v___x_6720_ == 0)
{
lean_object* v___x_6721_; lean_object* v___y_6722_; uint8_t v___y_6723_; 
v___x_6721_ = lean_io_mono_nanos_now();
lean_inc(v_declName_6628_);
{
struct lean_results_1 _res = l_Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
v___y_6722_ = _res.v0;
v___y_6723_ = _res.v1;
}
if (v___y_6723_ == 0)
{
uint8_t v___x_6724_; 
v___x_6724_ = lean_unbox(v___y_6722_);
lean_dec(v___y_6722_);
if (v___x_6724_ == 0)
{
lean_object* v___x_6725_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
v___x_6725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_6725_, 0, _res.v0);
}
v___y_6673_ = v___y_6717_;
v___y_6674_ = v___x_6721_;
v___y_6675_ = v___x_6725_;
goto v___jp_6672_;
}
else
{
lean_object* v___x_6726_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
v___x_6726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_6726_, 0, _res.v0);
}
v___y_6673_ = v___y_6717_;
v___y_6674_ = v___x_6721_;
v___y_6675_ = v___x_6726_;
goto v___jp_6672_;
}
}
else
{
lean_dec(v_declName_6628_);
v___y_6668_ = v___y_6717_;
v___y_6669_ = v___x_6721_;
v_a_6670_ = v___y_6722_;
goto v___jp_6667_;
}
}
else
{
lean_object* v___x_6727_; lean_object* v___y_6728_; uint8_t v___y_6729_; 
v___x_6727_ = lean_io_get_num_heartbeats();
lean_inc(v_declName_6628_);
{
struct lean_results_1 _res = l_Lean_isEnumType___at___00Lean_mkNoConfusion_spec__0(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
v___y_6728_ = _res.v0;
v___y_6729_ = _res.v1;
}
if (v___y_6729_ == 0)
{
uint8_t v___x_6730_; 
v___x_6730_ = lean_unbox(v___y_6728_);
lean_dec(v___y_6728_);
if (v___x_6730_ == 0)
{
lean_object* v___x_6731_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionCore(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
v___x_6731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_6731_, 0, _res.v0);
}
v___y_6704_ = v___y_6717_;
v___y_6705_ = v___x_6727_;
v___y_6706_ = v___x_6731_;
goto v___jp_6703_;
}
else
{
lean_object* v___x_6732_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkNoConfusionEnum(v_declName_6628_, v_a_6629_, v_a_6630_, v_a_6631_, v_a_6632_);
v___x_6732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_6732_, 0, _res.v0);
}
v___y_6704_ = v___y_6717_;
v___y_6705_ = v___x_6727_;
v___y_6706_ = v___x_6732_;
goto v___jp_6703_;
}
}
else
{
lean_dec(v_declName_6628_);
v___y_6699_ = v___y_6717_;
v___y_6700_ = v___x_6727_;
v_a_6701_ = v___y_6728_;
goto v___jp_6698_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkNoConfusion___boxed(lean_object* v_declName_6743_, lean_object* v_a_6744_, lean_object* v_a_6745_, lean_object* v_a_6746_, lean_object* v_a_6747_, lean_object* v_a_6748_){
_start:
{
lean_object* v_res_6749_; 
{
struct lean_results_1 _res = l_Lean_mkNoConfusion(v_declName_6743_, v_a_6744_, v_a_6745_, v_a_6746_, v_a_6747_);
v_res_6749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6749_, 0, _res.v0);
}
lean_dec(v_a_6747_);
lean_dec_ref(v_a_6746_);
lean_dec(v_a_6745_);
lean_dec_ref(v_a_6744_);
return v_res_6749_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4(lean_object* v_00_u03b1_6750_, lean_object* v_x_6751_, lean_object* v___y_6752_, lean_object* v___y_6753_, lean_object* v___y_6754_, lean_object* v___y_6755_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4___redArg(v_x_6751_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4___boxed(lean_object* v_00_u03b1_6759_, lean_object* v_x_6760_, lean_object* v___y_6761_, lean_object* v___y_6762_, lean_object* v___y_6763_, lean_object* v___y_6764_, lean_object* v___y_6765_){
_start:
{
lean_object* v_res_6766_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkNoConfusion_spec__2_spec__4(v_00_u03b1_6759_, v_x_6760_, v___y_6761_, v___y_6762_, v___y_6763_, v___y_6764_);
v_res_6766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6766_, 0, _res.v0);
}
lean_dec(v___y_6764_);
lean_dec_ref(v___y_6763_);
lean_dec(v___y_6762_);
lean_dec_ref(v___y_6761_);
lean_dec_ref(v_x_6760_);
return v_res_6766_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_6802_; uint8_t v___x_6803_; lean_object* v___x_6804_; 
v___x_6802_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_NoConfusion_0__Lean_mkEqNDRecTelescope_spec__3___closed__1));
v___x_6803_ = 0;
v___x_6804_ = ((lean_object*)(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_6802_, v___x_6803_, v___x_6804_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2____boxed(lean_object* v_a_6807_){
_start:
{
lean_object* v_res_6808_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2_();
v_res_6808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6808_, 0, _res.v0);
}
return v_res_6808_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_AddDecl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CompletionName(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_CtorElim(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Constructions_NoConfusion(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CompletionName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CtorElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_2636467839____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_backward_linearNoConfusionType = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_backward_linearNoConfusionType);
lean_dec_ref(res);
res = l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_initFn_00___x40_Lean_Meta_Constructions_NoConfusion_1240126624____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Constructions_NoConfusion(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_AddDecl(uint8_t builtin);
lean_object* initialize_Lean_Meta_CompletionName(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_CtorElim(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Constructions_NoConfusion(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CompletionName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_CtorElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_NoConfusion(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Constructions_NoConfusion(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Constructions_NoConfusion(builtin);
}
#ifdef __cplusplus
}
#endif
