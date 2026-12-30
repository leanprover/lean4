// Lean compiler output
// Module: Lean.Meta.Constructions.BRecOn
// Imports: public import Lean.Meta.Basic import Lean.Meta.PProdN import Lean.Meta.Tactic.Cases import Lean.Meta.Tactic.Refl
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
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
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Level_param___override(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_typeFormerTypeLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLevelMax(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Expr_sort___override(lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Meta_PProdN_pack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkPProd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_markAuxRecursor(lean_object*, lean_object*);
lean_object* l_Lean_addProtected(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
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
lean_object* l_Pi_instInhabited___redArg___lam__0(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRecName(lean_object*);
lean_object* l_Lean_mkBelowName(lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_PProdN_mk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkPProdMk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_mkBRecOnName(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Array_ofFn___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkPProdFstM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkPProdSndM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_cases(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Meta.Constructions.BRecOn"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "_private.Lean.Meta.Constructions.BRecOn.0.Lean.mkBelowFromRec"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 88, .m_capacity = 88, .m_length = 87, .m_data = "assertion violation: refArgs.size > nParams + recVal.numMotives + recVal.numMinors\n    "};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__3;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "type of type of major premise "};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = " not a type former"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__1(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__4;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__24;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__25 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__25_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__26;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "recursor "};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = " has no levelParams"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " not a .recInfo"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__4 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_mkBelow_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_mkBelow_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkBelow___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkBelow___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkBelow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_mkBelow___closed__0 = (const lean_object*)&l_Lean_mkBelow___closed__0_value;
static const lean_string_object l_Lean_mkBelow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "mkBelow"};
static const lean_object* l_Lean_mkBelow___closed__1 = (const lean_object*)&l_Lean_mkBelow___closed__1_value;
static const lean_ctor_object l_Lean_mkBelow___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkBelow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_mkBelow___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkBelow___closed__2_value_aux_0),((lean_object*)&l_Lean_mkBelow___closed__1_value),LEAN_SCALAR_PTR_LITERAL(219, 145, 247, 215, 113, 151, 53, 217)}};
static const lean_object* l_Lean_mkBelow___closed__2 = (const lean_object*)&l_Lean_mkBelow___closed__2_value;
static const lean_string_object l_Lean_mkBelow___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_mkBelow___closed__3 = (const lean_object*)&l_Lean_mkBelow___closed__3_value;
static const lean_string_object l_Lean_mkBelow___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_mkBelow___closed__4 = (const lean_object*)&l_Lean_mkBelow___closed__4_value;
static const lean_ctor_object l_Lean_mkBelow___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkBelow___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_mkBelow___closed__5 = (const lean_object*)&l_Lean_mkBelow___closed__5_value;
static lean_once_cell_t l_Lean_mkBelow___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkBelow___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_mkBelow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkBelow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Did not find "};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__1;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " in "};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "below_"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "f"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 68, 183, 24, 128, 148, 178, 23)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "F_"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__1;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__2 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__3 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__4 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__5 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "_private.Lean.Meta.Constructions.BRecOn.0.Lean.mkBRecOnFromRec"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__1;
static const lean_array_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__3 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "result type of "};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__5;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " is not one of "};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__6 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "go"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "eq"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkBRecOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "mkBRecOn"};
static const lean_object* l_Lean_mkBRecOn___closed__0 = (const lean_object*)&l_Lean_mkBRecOn___closed__0_value;
static const lean_ctor_object l_Lean_mkBRecOn___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkBelow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_mkBRecOn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkBRecOn___closed__1_value_aux_0),((lean_object*)&l_Lean_mkBRecOn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 5, 240, 19, 65, 164, 203, 201)}};
static const lean_object* l_Lean_mkBRecOn___closed__1 = (const lean_object*)&l_Lean_mkBRecOn___closed__1_value;
static lean_once_cell_t l_Lean_mkBRecOn___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkBRecOn___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_mkBRecOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkBRecOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)&l_Lean_mkBelow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Constructions"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(224, 107, 212, 234, 74, 49, 105, 87)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BRecOn"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(231, 159, 21, 145, 161, 36, 75, 158)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(90, 178, 56, 13, 18, 89, 120, 145)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(251, 46, 193, 47, 94, 40, 114, 249)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(74, 76, 193, 246, 60, 45, 42, 123)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(163, 74, 143, 206, 252, 62, 49, 170)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(238, 161, 3, 17, 172, 107, 105, 23)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)&l_Lean_mkBelow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 157, 106, 195, 120, 158, 168, 97)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(212, 17, 66, 247, 186, 244, 193, 203)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(43, 36, 236, 78, 201, 65, 143, 102)}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v_c_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_9_; 
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_5_);
lean_inc_ref(v___y_4_);
v___x_9_ = lean_apply_7(v_k_1_, v_b_2_, v_c_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_9_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_9_);
lean_dec_ref(v___x_9_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0___boxed(lean_object* v_k_10_, lean_object* v_b_11_, lean_object* v_c_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0(v_k_10_, v_b_11_, v_c_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_);
v_res_18_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_18_, 0, _res.v0);
}
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_18_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(lean_object* v_type_19_, lean_object* v_k_20_, uint8_t v_cleanupAnnotations_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v___f_27_; uint8_t v___x_28_; lean_object* v___x_29_; lean_object* v___y_30_; uint8_t v___y_31_; 
v___f_27_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_27_, 0, v_k_20_);
v___x_28_ = 0;
v___x_29_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_28_, v___x_29_, v_type_19_, v___f_27_, v_cleanupAnnotations_21_, v___x_28_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
v___y_30_ = _res.v0;
v___y_31_ = _res.v1;
}
if (v___y_31_ == 0)
{
uint8_t v_tag_32_; 
v_tag_32_ = 0;
struct lean_results_1 _res = {v___y_30_, v_tag_32_};
return _res;
}
else
{
uint8_t v_tag_33_; 
v_tag_33_ = 1;
struct lean_results_1 _res = {v___y_30_, v_tag_33_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___boxed(lean_object* v_type_34_, lean_object* v_k_35_, lean_object* v_cleanupAnnotations_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_42_; lean_object* v_res_43_; 
v_cleanupAnnotations_boxed_42_ = lean_unbox(v_cleanupAnnotations_36_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_type_34_, v_k_35_, v_cleanupAnnotations_boxed_42_, v___y_37_, v___y_38_, v___y_39_, v___y_40_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
return v_res_43_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1(lean_object* v_00_u03b1_44_, lean_object* v_type_45_, lean_object* v_k_46_, uint8_t v_cleanupAnnotations_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_type_45_, v_k_46_, v_cleanupAnnotations_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___boxed(lean_object* v_00_u03b1_55_, lean_object* v_type_56_, lean_object* v_k_57_, lean_object* v_cleanupAnnotations_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_64_; lean_object* v_res_65_; 
v_cleanupAnnotations_boxed_64_ = lean_unbox(v_cleanupAnnotations_58_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1(v_00_u03b1_55_, v_type_56_, v_k_57_, v_cleanupAnnotations_boxed_64_, v___y_59_, v___y_60_, v___y_61_, v___y_62_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0(lean_object* v_rlvl_66_, uint8_t v___x_67_, lean_object* v_args_68_, lean_object* v_x_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v___x_75_; uint8_t v___x_76_; uint8_t v___x_77_; 
v___x_75_ = l_Lean_Expr_sort___override(v_rlvl_66_);
v___x_76_ = 0;
v___x_77_ = 1;
return l_Lean_Meta_mkForallFVars(v_args_68_, v___x_75_, v___x_76_, v___x_67_, v___x_67_, v___x_77_, v___y_70_, v___y_71_, v___y_72_, v___y_73_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0___boxed(lean_object* v_rlvl_80_, lean_object* v___x_81_, lean_object* v_args_82_, lean_object* v_x_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
uint8_t v___x_1548__boxed_89_; lean_object* v_res_90_; 
v___x_1548__boxed_89_ = lean_unbox(v___x_81_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0(v_rlvl_80_, v___x_1548__boxed_89_, v_args_82_, v_x_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
lean_dec_ref(v_x_83_);
lean_dec_ref(v_args_82_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0(lean_object* v_k_91_, lean_object* v_b_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
lean_object* v___x_98_; 
lean_inc(v___y_96_);
lean_inc_ref(v___y_95_);
lean_inc(v___y_94_);
lean_inc_ref(v___y_93_);
v___x_98_ = lean_apply_6(v_k_91_, v_b_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_98_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_98_);
lean_dec_ref(v___x_98_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0___boxed(lean_object* v_k_99_, lean_object* v_b_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_){
_start:
{
lean_object* v_res_106_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0(v_k_99_, v_b_100_, v___y_101_, v___y_102_, v___y_103_, v___y_104_);
v_res_106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_106_, 0, _res.v0);
}
lean_dec(v___y_104_);
lean_dec_ref(v___y_103_);
lean_dec(v___y_102_);
lean_dec_ref(v___y_101_);
return v_res_106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg(lean_object* v_name_107_, uint8_t v_bi_108_, lean_object* v_type_109_, lean_object* v_k_110_, uint8_t v_kind_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v___f_117_; lean_object* v___y_118_; uint8_t v___y_119_; 
v___f_117_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_117_, 0, v_k_110_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_107_, v_bi_108_, v_type_109_, v___f_117_, v_kind_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_);
v___y_118_ = _res.v0;
v___y_119_ = _res.v1;
}
if (v___y_119_ == 0)
{
uint8_t v_tag_120_; 
v_tag_120_ = 0;
struct lean_results_1 _res = {v___y_118_, v_tag_120_};
return _res;
}
else
{
uint8_t v_tag_121_; 
v_tag_121_ = 1;
struct lean_results_1 _res = {v___y_118_, v_tag_121_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___boxed(lean_object* v_name_122_, lean_object* v_bi_123_, lean_object* v_type_124_, lean_object* v_k_125_, lean_object* v_kind_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_){
_start:
{
uint8_t v_bi_boxed_132_; uint8_t v_kind_boxed_133_; lean_object* v_res_134_; 
v_bi_boxed_132_ = lean_unbox(v_bi_123_);
v_kind_boxed_133_ = lean_unbox(v_kind_126_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg(v_name_122_, v_bi_boxed_132_, v_type_124_, v_k_125_, v_kind_boxed_133_, v___y_127_, v___y_128_, v___y_129_, v___y_130_);
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
lean_dec(v___y_130_);
lean_dec_ref(v___y_129_);
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
return v_res_134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(lean_object* v_name_135_, lean_object* v_type_136_, lean_object* v_k_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
uint8_t v___x_143_; uint8_t v___x_144_; 
v___x_143_ = 0;
v___x_144_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg(v_name_135_, v___x_143_, v_type_136_, v_k_137_, v___x_144_, v___y_138_, v___y_139_, v___y_140_, v___y_141_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg___boxed(lean_object* v_name_147_, lean_object* v_type_148_, lean_object* v_k_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v_res_155_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(v_name_147_, v_type_148_, v_k_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_);
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
return v_res_155_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0(lean_object* v_a_156_, lean_object* v_as_157_, size_t v_i_158_, size_t v_stop_159_){
_start:
{
uint8_t v___x_160_; 
v___x_160_ = lean_usize_dec_eq(v_i_158_, v_stop_159_);
if (v___x_160_ == 0)
{
lean_object* v___x_161_; uint8_t v___x_162_; 
v___x_161_ = lean_array_uget_borrowed(v_as_157_, v_i_158_);
v___x_162_ = lean_expr_eqv(v_a_156_, v___x_161_);
if (v___x_162_ == 0)
{
size_t v___x_163_; size_t v___x_164_; 
v___x_163_ = ((size_t)1ULL);
v___x_164_ = lean_usize_add(v_i_158_, v___x_163_);
v_i_158_ = v___x_164_;
goto _start;
}
else
{
return v___x_162_;
}
}
else
{
uint8_t v___x_166_; 
v___x_166_ = 0;
return v___x_166_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0___boxed(lean_object* v_a_167_, lean_object* v_as_168_, lean_object* v_i_169_, lean_object* v_stop_170_){
_start:
{
size_t v_i_boxed_171_; size_t v_stop_boxed_172_; uint8_t v_res_173_; lean_object* v_r_174_; 
v_i_boxed_171_ = lean_unbox_usize(v_i_169_);
lean_dec(v_i_169_);
v_stop_boxed_172_ = lean_unbox_usize(v_stop_170_);
lean_dec(v_stop_170_);
v_res_173_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0(v_a_167_, v_as_168_, v_i_boxed_171_, v_stop_boxed_172_);
lean_dec_ref(v_as_168_);
lean_dec_ref(v_a_167_);
v_r_174_ = lean_box(v_res_173_);
return v_r_174_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0(lean_object* v_as_175_, lean_object* v_a_176_){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; uint8_t v___x_179_; 
v___x_177_ = lean_unsigned_to_nat(0u);
v___x_178_ = lean_array_get_size(v_as_175_);
v___x_179_ = lean_nat_dec_lt(v___x_177_, v___x_178_);
if (v___x_179_ == 0)
{
return v___x_179_;
}
else
{
size_t v___x_180_; size_t v___x_181_; uint8_t v___x_182_; 
v___x_180_ = ((size_t)0ULL);
v___x_181_ = lean_usize_of_nat(v___x_178_);
v___x_182_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0(v_a_176_, v_as_175_, v___x_180_, v___x_181_);
return v___x_182_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0___boxed(lean_object* v_as_183_, lean_object* v_a_184_){
_start:
{
uint8_t v_res_185_; lean_object* v_r_186_; 
v_res_185_ = l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0(v_as_183_, v_a_184_);
lean_dec_ref(v_a_184_);
lean_dec_ref(v_as_183_);
v_r_186_ = lean_box(v_res_185_);
return v_r_186_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1(lean_object* v_arg__args_187_, lean_object* v_arg__type_188_, uint8_t v___x_189_, uint8_t v___x_190_, lean_object* v_prods_191_, lean_object* v_rlvl_192_, lean_object* v_motives_193_, lean_object* v_tail_194_, lean_object* v_arg_x27_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_){
_start:
{
lean_object* v___x_201_; lean_object* v___y_202_; uint8_t v___y_203_; 
lean_inc_ref(v_arg_x27_195_);
v___x_201_ = l_Lean_mkAppN(v_arg_x27_195_, v_arg__args_187_);
{
struct lean_results_1 _res = l_Lean_Meta_mkPProd(v_arg__type_188_, v___x_201_, v___y_196_, v___y_197_, v___y_198_, v___y_199_);
v___y_202_ = _res.v0;
v___y_203_ = _res.v1;
}
if (v___y_203_ == 0)
{
uint8_t v___x_204_; lean_object* v___y_205_; uint8_t v___y_206_; 
v___x_204_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_arg__args_187_, v___y_202_, v___x_189_, v___x_190_, v___x_190_, v___x_204_, v___y_196_, v___y_197_, v___y_198_, v___y_199_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
if (v___y_206_ == 0)
{
lean_object* v___x_207_; lean_object* v___y_208_; uint8_t v___y_209_; 
v___x_207_ = lean_array_push(v_prods_191_, v___y_205_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(v_rlvl_192_, v_motives_193_, v___x_207_, v_tail_194_, v___y_196_, v___y_197_, v___y_198_, v___y_199_);
v___y_208_ = _res.v0;
v___y_209_ = _res.v1;
}
if (v___y_209_ == 0)
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___y_213_; uint8_t v___y_214_; 
v___x_210_ = lean_unsigned_to_nat(1u);
v___x_211_ = lean_mk_empty_array_with_capacity(v___x_210_);
v___x_212_ = lean_array_push(v___x_211_, v_arg_x27_195_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_212_, v___y_208_, v___x_189_, v___x_190_, v___x_189_, v___x_190_, v___x_204_, v___y_196_, v___y_197_, v___y_198_, v___y_199_);
v___y_213_ = _res.v0;
v___y_214_ = _res.v1;
}
lean_dec_ref(v___x_212_);
struct lean_results_1 _res = {v___y_213_, v___y_214_};
return _res;
}
else
{
lean_dec_ref(v_arg_x27_195_);
struct lean_results_1 _res = {v___y_208_, v___y_209_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_x27_195_);
lean_dec(v_tail_194_);
lean_dec_ref(v_motives_193_);
lean_dec(v_rlvl_192_);
lean_dec_ref(v_prods_191_);
struct lean_results_1 _res = {v___y_205_, v___y_206_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_x27_195_);
lean_dec(v_tail_194_);
lean_dec_ref(v_motives_193_);
lean_dec(v_rlvl_192_);
lean_dec_ref(v_prods_191_);
struct lean_results_1 _res = {v___y_202_, v___y_203_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1___boxed(lean_object* v_arg__args_215_, lean_object* v_arg__type_216_, lean_object* v___x_217_, lean_object* v___x_218_, lean_object* v_prods_219_, lean_object* v_rlvl_220_, lean_object* v_motives_221_, lean_object* v_tail_222_, lean_object* v_arg_x27_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
uint8_t v___x_1712__boxed_229_; uint8_t v___x_1713__boxed_230_; lean_object* v_res_231_; 
v___x_1712__boxed_229_ = lean_unbox(v___x_217_);
v___x_1713__boxed_230_ = lean_unbox(v___x_218_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1(v_arg__args_215_, v_arg__type_216_, v___x_1712__boxed_229_, v___x_1713__boxed_230_, v_prods_219_, v_rlvl_220_, v_motives_221_, v_tail_222_, v_arg_x27_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_);
v_res_231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_231_, 0, _res.v0);
}
lean_dec(v___y_227_);
lean_dec_ref(v___y_226_);
lean_dec(v___y_225_);
lean_dec_ref(v___y_224_);
lean_dec_ref(v_arg__args_215_);
return v_res_231_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2(lean_object* v_motives_232_, lean_object* v_rlvl_233_, lean_object* v_prods_234_, lean_object* v_tail_235_, lean_object* v_head_236_, lean_object* v_a_237_, lean_object* v_arg__args_238_, lean_object* v_arg__type_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_){
_start:
{
lean_object* v___x_245_; uint8_t v___x_246_; uint8_t v___x_247_; 
v___x_245_ = l_Lean_Expr_getAppFn(v_arg__type_239_);
v___x_246_ = l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0(v_motives_232_, v___x_245_);
lean_dec_ref(v___x_245_);
v___x_247_ = 1;
if (v___x_246_ == 0)
{
lean_object* v___y_248_; uint8_t v___y_249_; 
lean_dec_ref(v_arg__type_239_);
lean_dec_ref(v_arg__args_238_);
lean_dec_ref(v_a_237_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(v_rlvl_233_, v_motives_232_, v_prods_234_, v_tail_235_, v___y_240_, v___y_241_, v___y_242_, v___y_243_);
v___y_248_ = _res.v0;
v___y_249_ = _res.v1;
}
if (v___y_249_ == 0)
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; lean_object* v___y_254_; uint8_t v___y_255_; 
v___x_250_ = lean_unsigned_to_nat(1u);
v___x_251_ = lean_mk_empty_array_with_capacity(v___x_250_);
v___x_252_ = lean_array_push(v___x_251_, v_head_236_);
v___x_253_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_252_, v___y_248_, v___x_246_, v___x_247_, v___x_246_, v___x_247_, v___x_253_, v___y_240_, v___y_241_, v___y_242_, v___y_243_);
v___y_254_ = _res.v0;
v___y_255_ = _res.v1;
}
lean_dec_ref(v___x_252_);
struct lean_results_1 _res = {v___y_254_, v___y_255_};
return _res;
}
else
{
lean_dec_ref(v_head_236_);
struct lean_results_1 _res = {v___y_248_, v___y_249_};
return _res;
}
}
else
{
lean_object* v___x_256_; lean_object* v___f_257_; lean_object* v___x_258_; lean_object* v___y_259_; uint8_t v___y_260_; 
v___x_256_ = lean_box(v___x_247_);
lean_inc(v_rlvl_233_);
v___f_257_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0___boxed), 9, 2);
lean_closure_set(v___f_257_, 0, v_rlvl_233_);
lean_closure_set(v___f_257_, 1, v___x_256_);
v___x_258_ = l_Lean_Expr_fvarId_x21(v_head_236_);
lean_dec_ref(v_head_236_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_258_, v___y_240_, v___y_242_, v___y_243_);
v___y_259_ = _res.v0;
v___y_260_ = _res.v1;
}
if (v___y_260_ == 0)
{
uint8_t v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___f_264_; lean_object* v___y_265_; uint8_t v___y_266_; 
v___x_261_ = 0;
v___x_262_ = lean_box(v___x_261_);
v___x_263_ = lean_box(v___x_247_);
v___f_264_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1___boxed), 14, 8);
lean_closure_set(v___f_264_, 0, v_arg__args_238_);
lean_closure_set(v___f_264_, 1, v_arg__type_239_);
lean_closure_set(v___f_264_, 2, v___x_262_);
lean_closure_set(v___f_264_, 3, v___x_263_);
lean_closure_set(v___f_264_, 4, v_prods_234_);
lean_closure_set(v___f_264_, 5, v_rlvl_233_);
lean_closure_set(v___f_264_, 6, v_motives_232_);
lean_closure_set(v___f_264_, 7, v_tail_235_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_237_, v___f_257_, v___x_261_, v___y_240_, v___y_241_, v___y_242_, v___y_243_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(v___y_259_, v___y_265_, v___f_264_, v___y_240_, v___y_241_, v___y_242_, v___y_243_);
}
else
{
lean_dec_ref(v___f_264_);
lean_dec(v___y_259_);
struct lean_results_1 _res = {v___y_265_, v___y_266_};
return _res;
}
}
else
{
uint8_t v_tag_269_; 
lean_dec_ref(v___f_257_);
lean_dec_ref(v_arg__type_239_);
lean_dec_ref(v_arg__args_238_);
lean_dec_ref(v_a_237_);
lean_dec(v_tail_235_);
lean_dec_ref(v_prods_234_);
lean_dec(v_rlvl_233_);
lean_dec_ref(v_motives_232_);
v_tag_269_ = 1;
struct lean_results_1 _res = {v___y_259_, v_tag_269_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2___boxed(lean_object* v_motives_270_, lean_object* v_rlvl_271_, lean_object* v_prods_272_, lean_object* v_tail_273_, lean_object* v_head_274_, lean_object* v_a_275_, lean_object* v_arg__args_276_, lean_object* v_arg__type_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_){
_start:
{
lean_object* v_res_283_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2(v_motives_270_, v_rlvl_271_, v_prods_272_, v_tail_273_, v_head_274_, v_a_275_, v_arg__args_276_, v_arg__type_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
v_res_283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_283_, 0, _res.v0);
}
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
lean_dec(v___y_279_);
lean_dec_ref(v___y_278_);
return v_res_283_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(lean_object* v_rlvl_284_, lean_object* v_motives_285_, lean_object* v_prods_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_){
_start:
{
if (!lean_is_scalar(v_a_287_))
{
lean_object* v_head_295_; lean_object* v_tail_296_; lean_object* v___x_297_; 
v_head_295_ = lean_ctor_get(v_a_287_, 0);
lean_inc_n(v_head_295_, 2);
v_tail_296_ = lean_ctor_get(v_a_287_, 1);
lean_inc(v_tail_296_);
lean_dec_ref_known(v_a_287_, 2);
v___x_297_ = lean_infer_type(v_head_295_, v_a_288_, v_a_289_, v_a_290_, v_a_291_);
if (lean_ptr_tag(v___x_297_) == 0)
{
lean_object* v_a_298_; lean_object* v___f_299_; uint8_t v___x_300_; 
v_a_298_ = lean_ctor_get(v___x_297_, 0);
lean_inc_n(v_a_298_, 2);
lean_dec_ref_known(v___x_297_, 1);
v___f_299_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2___boxed), 13, 6);
lean_closure_set(v___f_299_, 0, v_motives_285_);
lean_closure_set(v___f_299_, 1, v_rlvl_284_);
lean_closure_set(v___f_299_, 2, v_prods_286_);
lean_closure_set(v___f_299_, 3, v_tail_296_);
lean_closure_set(v___f_299_, 4, v_head_295_);
lean_closure_set(v___f_299_, 5, v_a_298_);
v___x_300_ = 0;
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_298_, v___f_299_, v___x_300_, v_a_288_, v_a_289_, v_a_290_, v_a_291_);
}
else
{
lean_dec(v_tail_296_);
lean_dec(v_head_295_);
lean_dec_ref(v_prods_286_);
lean_dec_ref(v_motives_285_);
lean_dec(v_rlvl_284_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_297_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_297_);
lean_dec_ref(v___x_297_);
return _res;
}
}
else
{
lean_dec_ref(v_motives_285_);
return l_Lean_Meta_PProdN_pack(v_rlvl_284_, v_prods_286_, v_a_288_, v_a_289_, v_a_290_, v_a_291_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___boxed(lean_object* v_rlvl_303_, lean_object* v_motives_304_, lean_object* v_prods_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(v_rlvl_303_, v_motives_304_, v_prods_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
lean_dec(v_a_310_);
lean_dec_ref(v_a_309_);
lean_dec(v_a_308_);
lean_dec_ref(v_a_307_);
return v_res_312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3(lean_object* v_00_u03b1_313_, lean_object* v_name_314_, uint8_t v_bi_315_, lean_object* v_type_316_, lean_object* v_k_317_, uint8_t v_kind_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg(v_name_314_, v_bi_315_, v_type_316_, v_k_317_, v_kind_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___boxed(lean_object* v_00_u03b1_326_, lean_object* v_name_327_, lean_object* v_bi_328_, lean_object* v_type_329_, lean_object* v_k_330_, lean_object* v_kind_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_){
_start:
{
uint8_t v_bi_boxed_337_; uint8_t v_kind_boxed_338_; lean_object* v_res_339_; 
v_bi_boxed_337_ = lean_unbox(v_bi_328_);
v_kind_boxed_338_ = lean_unbox(v_kind_331_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3(v_00_u03b1_326_, v_name_327_, v_bi_boxed_337_, v_type_329_, v_k_330_, v_kind_boxed_338_, v___y_332_, v___y_333_, v___y_334_, v___y_335_);
v_res_339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_339_, 0, _res.v0);
}
lean_dec(v___y_335_);
lean_dec_ref(v___y_334_);
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
return v_res_339_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2(lean_object* v_00_u03b1_340_, lean_object* v_name_341_, lean_object* v_type_342_, lean_object* v_k_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(v_name_341_, v_type_342_, v_k_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___boxed(lean_object* v_00_u03b1_351_, lean_object* v_name_352_, lean_object* v_type_353_, lean_object* v_k_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_){
_start:
{
lean_object* v_res_360_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2(v_00_u03b1_351_, v_name_352_, v_type_353_, v_k_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_);
v_res_360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_360_, 0, _res.v0);
}
lean_dec(v___y_358_);
lean_dec_ref(v___y_357_);
lean_dec(v___y_356_);
lean_dec_ref(v___y_355_);
return v_res_360_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0(lean_object* v_rlvl_363_, lean_object* v_motives_364_, lean_object* v_minor__args_365_, lean_object* v_x_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_372_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0));
v___x_373_ = lean_array_to_list(v_minor__args_365_);
return l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(v_rlvl_363_, v_motives_364_, v___x_372_, v___x_373_, v___y_367_, v___y_368_, v___y_369_, v___y_370_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___boxed(lean_object* v_rlvl_376_, lean_object* v_motives_377_, lean_object* v_minor__args_378_, lean_object* v_x_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v_res_385_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0(v_rlvl_376_, v_motives_377_, v_minor__args_378_, v_x_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
v_res_385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_385_, 0, _res.v0);
}
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
lean_dec_ref(v_x_379_);
return v_res_385_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise(lean_object* v_rlvl_386_, lean_object* v_motives_387_, lean_object* v_minorType_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_){
_start:
{
lean_object* v___f_394_; uint8_t v___x_395_; 
v___f_394_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___boxed), 9, 2);
lean_closure_set(v___f_394_, 0, v_rlvl_386_);
lean_closure_set(v___f_394_, 1, v_motives_387_);
v___x_395_ = 0;
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_minorType_388_, v___f_394_, v___x_395_, v_a_389_, v_a_390_, v_a_391_, v_a_392_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___boxed(lean_object* v_rlvl_398_, lean_object* v_motives_399_, lean_object* v_minorType_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_){
_start:
{
lean_object* v_res_406_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise(v_rlvl_398_, v_motives_399_, v_minorType_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
v_res_406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_406_, 0, _res.v0);
}
lean_dec(v_a_404_);
lean_dec_ref(v_a_403_);
lean_dec(v_a_402_);
lean_dec_ref(v_a_401_);
return v_res_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2(lean_object* v_msg_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_){
_start:
{
lean_object* v___f_414_; lean_object* v___x_4990__overap_415_; lean_object* v___x_416_; 
v___f_414_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___closed__0));
v___x_4990__overap_415_ = lean_panic_fn_borrowed(v___f_414_, v_msg_408_);
lean_inc(v___y_412_);
lean_inc_ref(v___y_411_);
lean_inc(v___y_410_);
lean_inc_ref(v___y_409_);
v___x_416_ = lean_apply_5(v___x_4990__overap_415_, v___y_409_, v___y_410_, v___y_411_, v___y_412_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_416_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_416_);
lean_dec_ref(v___x_416_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___boxed(lean_object* v_msg_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_){
_start:
{
lean_object* v_res_423_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2(v_msg_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_);
v_res_423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_423_, 0, _res.v0);
}
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
return v_res_423_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(lean_object* v_name_424_, lean_object* v_levelParams_425_, lean_object* v_type_426_, lean_object* v_value_427_, lean_object* v_hints_428_, lean_object* v___y_429_){
_start:
{
lean_object* v___x_431_; uint8_t v___y_433_; lean_object* v_env_441_; uint8_t v___x_442_; 
v___x_431_ = lean_st_ref_get(v___y_429_);
v_env_441_ = lean_ctor_get(v___x_431_, 0);
lean_inc_ref_n(v_env_441_, 2);
lean_dec(v___x_431_);
v___x_442_ = l_Lean_Environment_hasUnsafe(v_env_441_, v_type_426_);
if (v___x_442_ == 0)
{
uint8_t v___x_443_; 
v___x_443_ = l_Lean_Environment_hasUnsafe(v_env_441_, v_value_427_);
if (v___x_443_ == 0)
{
uint8_t v___x_444_; 
v___x_444_ = 1;
v___y_433_ = v___x_444_;
goto v___jp_432_;
}
else
{
goto v___jp_439_;
}
}
else
{
lean_dec_ref(v_env_441_);
goto v___jp_439_;
}
v___jp_432_:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; uint8_t v_tag_438_; 
lean_inc(v_name_424_);
v___x_434_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_434_, 0, v_name_424_);
lean_ctor_set(v___x_434_, 1, v_levelParams_425_);
lean_ctor_set(v___x_434_, 2, v_type_426_);
v___x_435_ = lean_box(0);
v___x_436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_436_, 0, v_name_424_);
lean_ctor_set(v___x_436_, 1, v___x_435_);
v___x_437_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_437_, 0, v___x_434_);
lean_ctor_set(v___x_437_, 1, v_value_427_);
lean_ctor_set(v___x_437_, 2, v_hints_428_);
lean_ctor_set(v___x_437_, 3, v___x_436_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*4, v___y_433_);
v_tag_438_ = 0;
struct lean_results_1 _res = {v___x_437_, v_tag_438_};
return _res;
}
v___jp_439_:
{
uint8_t v___x_440_; 
v___x_440_ = 0;
v___y_433_ = v___x_440_;
goto v___jp_432_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg___boxed(lean_object* v_name_445_, lean_object* v_levelParams_446_, lean_object* v_type_447_, lean_object* v_value_448_, lean_object* v_hints_449_, lean_object* v___y_450_, lean_object* v___y_451_){
_start:
{
lean_object* v_res_452_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(v_name_445_, v_levelParams_446_, v_type_447_, v_value_448_, v_hints_449_, v___y_450_);
v_res_452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_452_, 0, _res.v0);
}
lean_dec(v___y_450_);
return v_res_452_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5(lean_object* v_name_453_, lean_object* v_levelParams_454_, lean_object* v_type_455_, lean_object* v_value_456_, lean_object* v_hints_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_){
_start:
{
return l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(v_name_453_, v_levelParams_454_, v_type_455_, v_value_456_, v_hints_457_, v___y_461_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___boxed(lean_object* v_name_465_, lean_object* v_levelParams_466_, lean_object* v_type_467_, lean_object* v_value_468_, lean_object* v_hints_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_){
_start:
{
lean_object* v_res_475_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5(v_name_465_, v_levelParams_466_, v_type_467_, v_value_468_, v_hints_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_);
v_res_475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_475_, 0, _res.v0);
}
lean_dec(v___y_473_);
lean_dec_ref(v___y_472_);
lean_dec(v___y_471_);
lean_dec_ref(v___y_470_);
return v_res_475_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_476_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_477_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0);
v___x_478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_478_, 0, v___x_477_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg(){
_start:
{
lean_object* v___x_480_; 
v___x_480_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__1);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___boxed(lean_object* v___dummy_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg();
return v_res_482_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0(void){
_start:
{
lean_object* v___x_483_; 
v___x_483_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg();
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9(lean_object* v_00_u03b2_484_){
_start:
{
lean_object* v___x_485_; 
v___x_485_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0);
return v___x_485_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4(lean_object* v___x_486_, lean_object* v___x_487_, lean_object* v_as_488_, size_t v_sz_489_, size_t v_i_490_, lean_object* v_b_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_){
_start:
{
uint8_t v___x_497_; 
v___x_497_ = lean_usize_dec_lt(v_i_490_, v_sz_489_);
if (v___x_497_ == 0)
{
uint8_t v_tag_498_; 
lean_dec_ref(v___x_487_);
lean_dec(v___x_486_);
v_tag_498_ = 0;
struct lean_results_1 _res = {v_b_491_, v_tag_498_};
return _res;
}
else
{
lean_object* v_a_499_; lean_object* v___x_500_; 
v_a_499_ = lean_array_uget_borrowed(v_as_488_, v_i_490_);
lean_inc(v_a_499_);
v___x_500_ = lean_infer_type(v_a_499_, v___y_492_, v___y_493_, v___y_494_, v___y_495_);
if (lean_ptr_tag(v___x_500_) == 0)
{
lean_object* v_a_501_; lean_object* v___y_502_; uint8_t v___y_503_; 
v_a_501_ = lean_ctor_get(v___x_500_, 0);
lean_inc(v_a_501_);
lean_dec_ref_known(v___x_500_, 1);
lean_inc_ref(v___x_487_);
lean_inc(v___x_486_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise(v___x_486_, v___x_487_, v_a_501_, v___y_492_, v___y_493_, v___y_494_, v___y_495_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
lean_object* v___x_504_; size_t v___x_505_; size_t v___x_506_; 
v___x_504_ = l_Lean_Expr_app___override(v_b_491_, v___y_502_);
v___x_505_ = ((size_t)1ULL);
v___x_506_ = lean_usize_add(v_i_490_, v___x_505_);
v_i_490_ = v___x_506_;
v_b_491_ = v___x_504_;
goto _start;
}
else
{
lean_dec_ref(v_b_491_);
lean_dec_ref(v___x_487_);
lean_dec(v___x_486_);
struct lean_results_1 _res = {v___y_502_, v___y_503_};
return _res;
}
}
else
{
lean_dec_ref(v_b_491_);
lean_dec_ref(v___x_487_);
lean_dec(v___x_486_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_500_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_500_);
lean_dec_ref(v___x_500_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4___boxed(lean_object* v___x_509_, lean_object* v___x_510_, lean_object* v_as_511_, lean_object* v_sz_512_, lean_object* v_i_513_, lean_object* v_b_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_){
_start:
{
size_t v_sz_boxed_520_; size_t v_i_boxed_521_; lean_object* v_res_522_; 
v_sz_boxed_520_ = lean_unbox_usize(v_sz_512_);
lean_dec(v_sz_512_);
v_i_boxed_521_ = lean_unbox_usize(v_i_513_);
lean_dec(v_i_513_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4(v___x_509_, v___x_510_, v_as_511_, v_sz_boxed_520_, v_i_boxed_521_, v_b_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_);
v_res_522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_522_, 0, _res.v0);
}
lean_dec(v___y_518_);
lean_dec_ref(v___y_517_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec_ref(v_as_511_);
return v_res_522_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0(lean_object* v___x_523_, uint8_t v___x_524_, lean_object* v_targs_525_, lean_object* v_x_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_){
_start:
{
lean_object* v___x_532_; uint8_t v___x_533_; uint8_t v___x_534_; 
v___x_532_ = l_Lean_Expr_sort___override(v___x_523_);
v___x_533_ = 0;
v___x_534_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_targs_525_, v___x_532_, v___x_533_, v___x_524_, v___x_533_, v___x_524_, v___x_534_, v___y_527_, v___y_528_, v___y_529_, v___y_530_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0___boxed(lean_object* v___x_537_, lean_object* v___x_538_, lean_object* v_targs_539_, lean_object* v_x_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_){
_start:
{
uint8_t v___x_8420__boxed_546_; lean_object* v_res_547_; 
v___x_8420__boxed_546_ = lean_unbox(v___x_538_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0(v___x_537_, v___x_8420__boxed_546_, v_targs_539_, v_x_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_);
v_res_547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_547_, 0, _res.v0);
}
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
lean_dec(v___y_542_);
lean_dec_ref(v___y_541_);
lean_dec_ref(v_x_540_);
lean_dec_ref(v_targs_539_);
return v_res_547_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3(lean_object* v___x_548_, lean_object* v___x_549_, lean_object* v___x_550_, lean_object* v_as_551_, size_t v_sz_552_, size_t v_i_553_, lean_object* v_b_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
uint8_t v___x_560_; 
v___x_560_ = lean_usize_dec_lt(v_i_553_, v_sz_552_);
if (v___x_560_ == 0)
{
uint8_t v_tag_561_; 
lean_dec(v___x_548_);
v_tag_561_ = 0;
struct lean_results_1 _res = {v_b_554_, v_tag_561_};
return _res;
}
else
{
uint8_t v___x_562_; lean_object* v___x_563_; lean_object* v___f_564_; lean_object* v_a_565_; lean_object* v___x_566_; 
v___x_562_ = lean_nat_dec_lt(v___x_549_, v___x_550_);
v___x_563_ = lean_box(v___x_562_);
lean_inc(v___x_548_);
v___f_564_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0___boxed), 9, 2);
lean_closure_set(v___f_564_, 0, v___x_548_);
lean_closure_set(v___f_564_, 1, v___x_563_);
v_a_565_ = lean_array_uget_borrowed(v_as_551_, v_i_553_);
lean_inc(v_a_565_);
v___x_566_ = lean_infer_type(v_a_565_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
if (lean_ptr_tag(v___x_566_) == 0)
{
lean_object* v_a_567_; uint8_t v___x_568_; lean_object* v___y_569_; uint8_t v___y_570_; 
v_a_567_ = lean_ctor_get(v___x_566_, 0);
lean_inc(v_a_567_);
lean_dec_ref_known(v___x_566_, 1);
v___x_568_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_567_, v___f_564_, v___x_568_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
v___y_569_ = _res.v0;
v___y_570_ = _res.v1;
}
if (v___y_570_ == 0)
{
lean_object* v___x_571_; size_t v___x_572_; size_t v___x_573_; 
v___x_571_ = l_Lean_Expr_app___override(v_b_554_, v___y_569_);
v___x_572_ = ((size_t)1ULL);
v___x_573_ = lean_usize_add(v_i_553_, v___x_572_);
v_i_553_ = v___x_573_;
v_b_554_ = v___x_571_;
goto _start;
}
else
{
lean_dec_ref(v_b_554_);
lean_dec(v___x_548_);
struct lean_results_1 _res = {v___y_569_, v___y_570_};
return _res;
}
}
else
{
lean_dec_ref(v___f_564_);
lean_dec_ref(v_b_554_);
lean_dec(v___x_548_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_566_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_566_);
lean_dec_ref(v___x_566_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___boxed(lean_object* v___x_576_, lean_object* v___x_577_, lean_object* v___x_578_, lean_object* v_as_579_, lean_object* v_sz_580_, lean_object* v_i_581_, lean_object* v_b_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
size_t v_sz_boxed_588_; size_t v_i_boxed_589_; lean_object* v_res_590_; 
v_sz_boxed_588_ = lean_unbox_usize(v_sz_580_);
lean_dec(v_sz_580_);
v_i_boxed_589_ = lean_unbox_usize(v_i_581_);
lean_dec(v_i_581_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3(v___x_576_, v___x_577_, v___x_578_, v_as_579_, v_sz_boxed_588_, v_i_boxed_589_, v_b_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_);
v_res_590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_590_, 0, _res.v0);
}
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec_ref(v_as_579_);
lean_dec(v___x_578_);
lean_dec(v___x_577_);
return v_res_590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7(lean_object* v_msgData_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_){
_start:
{
lean_object* v___x_597_; lean_object* v_env_598_; uint8_t v___x_599_; lean_object* v_env_600_; lean_object* v___x_601_; lean_object* v_toCold_602_; lean_object* v_mctx_603_; lean_object* v_lctx_604_; lean_object* v_options_605_; lean_object* v___x_606_; lean_object* v___x_607_; uint8_t v_tag_608_; 
v___x_597_ = lean_st_ref_get(v___y_595_);
v_env_598_ = lean_ctor_get(v___x_597_, 0);
lean_inc_ref(v_env_598_);
lean_dec(v___x_597_);
v___x_599_ = 0;
v_env_600_ = l_Lean_Environment_setRecordingDeps(v_env_598_, v___x_599_);
v___x_601_ = lean_st_ref_get(v___y_593_);
v_toCold_602_ = lean_ctor_get(v___y_594_, 0);
v_mctx_603_ = lean_ctor_get(v___x_601_, 0);
lean_inc_ref(v_mctx_603_);
lean_dec(v___x_601_);
v_lctx_604_ = lean_ctor_get(v___y_592_, 2);
v_options_605_ = lean_ctor_get(v_toCold_602_, 2);
lean_inc_ref(v_options_605_);
lean_inc_ref(v_lctx_604_);
v___x_606_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_606_, 0, v_env_600_);
lean_ctor_set(v___x_606_, 1, v_mctx_603_);
lean_ctor_set(v___x_606_, 2, v_lctx_604_);
lean_ctor_set(v___x_606_, 3, v_options_605_);
v___x_607_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_607_, 0, v___x_606_);
lean_ctor_set(v___x_607_, 1, v_msgData_591_);
v_tag_608_ = 0;
struct lean_results_1 _res = {v___x_607_, v_tag_608_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7___boxed(lean_object* v_msgData_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_){
_start:
{
lean_object* v_res_615_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7(v_msgData_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_);
v_res_615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_615_, 0, _res.v0);
}
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
return v_res_615_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(lean_object* v_msg_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
lean_object* v_ref_622_; lean_object* v___y_623_; uint8_t v___y_624_; lean_object* v___x_625_; uint8_t v_tag_626_; 
v_ref_622_ = lean_ctor_get(v___y_619_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7(v_msg_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
lean_inc(v_ref_622_);
v___x_625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_625_, 0, v_ref_622_);
lean_ctor_set(v___x_625_, 1, v___y_623_);
v_tag_626_ = 1;
struct lean_results_1 _res = {v___x_625_, v_tag_626_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg___boxed(lean_object* v_msg_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_){
_start:
{
lean_object* v_res_633_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v_msg_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_);
v_res_633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_633_, 0, _res.v0);
}
lean_dec(v___y_631_);
lean_dec_ref(v___y_630_);
lean_dec(v___y_629_);
lean_dec_ref(v___y_628_);
return v_res_633_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__3(void){
_start:
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_637_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__2));
v___x_638_ = lean_unsigned_to_nat(4u);
v___x_639_ = lean_unsigned_to_nat(68u);
v___x_640_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__1));
v___x_641_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__0));
v___x_642_ = l_mkPanicMessageWithDecl(v___x_641_, v___x_640_, v___x_639_, v___x_638_, v___x_637_);
return v___x_642_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5(void){
_start:
{
lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_644_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__4));
v___x_645_ = l_Lean_stringToMessageData(v___x_644_);
return v___x_645_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7(void){
_start:
{
lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_647_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__6));
v___x_648_ = l_Lean_stringToMessageData(v___x_647_);
return v___x_648_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0(lean_object* v_nParams_649_, lean_object* v_numMotives_650_, lean_object* v_numMinors_651_, lean_object* v___x_652_, lean_object* v_head_653_, lean_object* v_tail_654_, lean_object* v_recName_655_, lean_object* v_belowName_656_, lean_object* v_levelParams_657_, lean_object* v_refArgs_658_, lean_object* v_x_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_){
_start:
{
lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; uint8_t v___x_668_; 
v___x_665_ = lean_nat_add(v_nParams_649_, v_numMotives_650_);
v___x_666_ = lean_nat_add(v___x_665_, v_numMinors_651_);
v___x_667_ = lean_array_get_size(v_refArgs_658_);
v___x_668_ = lean_nat_dec_lt(v___x_666_, v___x_667_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; 
lean_dec(v___x_666_);
lean_dec(v___x_665_);
lean_dec_ref(v_refArgs_658_);
lean_dec(v_levelParams_657_);
lean_dec(v_belowName_656_);
lean_dec(v_recName_655_);
lean_dec(v_tail_654_);
lean_dec(v_head_653_);
lean_dec(v_nParams_649_);
v___x_669_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__3, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__3_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__3);
return l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2(v___x_669_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
}
else
{
lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_672_ = lean_unsigned_to_nat(0u);
lean_inc(v_nParams_649_);
lean_inc_ref_n(v_refArgs_658_, 4);
v___x_673_ = l_Array_toSubarray___redArg(v_refArgs_658_, v___x_672_, v_nParams_649_);
v___x_674_ = l_Subarray_copy___redArg(v___x_673_);
lean_inc(v___x_665_);
v___x_675_ = l_Array_toSubarray___redArg(v_refArgs_658_, v_nParams_649_, v___x_665_);
v___x_676_ = l_Subarray_copy___redArg(v___x_675_);
lean_inc_n(v___x_666_, 2);
v___x_677_ = l_Array_toSubarray___redArg(v_refArgs_658_, v___x_665_, v___x_666_);
v___x_678_ = l_Subarray_copy___redArg(v___x_677_);
v___x_679_ = lean_unsigned_to_nat(1u);
v___x_680_ = lean_nat_sub(v___x_667_, v___x_679_);
lean_inc(v___x_680_);
v___x_681_ = l_Array_toSubarray___redArg(v_refArgs_658_, v___x_666_, v___x_680_);
v___x_682_ = l_Subarray_copy___redArg(v___x_681_);
v___x_683_ = lean_array_get(v___x_652_, v_refArgs_658_, v___x_680_);
lean_dec(v___x_680_);
lean_dec_ref(v_refArgs_658_);
lean_inc(v___x_683_);
v___x_684_ = lean_infer_type(v___x_683_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
if (lean_ptr_tag(v___x_684_) == 0)
{
lean_object* v_a_685_; lean_object* v___x_686_; 
v_a_685_ = lean_ctor_get(v___x_684_, 0);
lean_inc(v_a_685_);
lean_dec_ref_known(v___x_684_, 1);
v___x_686_ = lean_infer_type(v_a_685_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
if (lean_ptr_tag(v___x_686_) == 0)
{
lean_object* v_a_687_; lean_object* v___y_688_; uint8_t v___y_689_; 
v_a_687_ = lean_ctor_get(v___x_686_, 0);
lean_inc(v_a_687_);
lean_dec_ref_known(v___x_686_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_typeFormerTypeLevel(v_a_687_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_688_ = _res.v0;
v___y_689_ = _res.v1;
}
if (v___y_689_ == 0)
{
if (lean_obj_tag(v___y_688_) == 1)
{
lean_object* v_val_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; size_t v_sz_696_; size_t v___x_697_; lean_object* v___y_698_; uint8_t v___y_699_; 
v_val_690_ = lean_ctor_get(v___y_688_, 0);
lean_inc(v_val_690_);
lean_dec_ref_known(v___y_688_, 1);
v___x_691_ = l_Lean_mkLevelMax(v_val_690_, v_head_653_);
lean_inc_n(v___x_691_, 2);
v___x_692_ = l_Lean_Level_succ___override(v___x_691_);
v___x_693_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
lean_ctor_set(v___x_693_, 1, v_tail_654_);
v___x_694_ = l_Lean_Expr_const___override(v_recName_655_, v___x_693_);
v___x_695_ = l_Lean_mkAppN(v___x_694_, v___x_674_);
v_sz_696_ = lean_array_size(v___x_676_);
v___x_697_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3(v___x_691_, v___x_666_, v___x_667_, v___x_676_, v_sz_696_, v___x_697_, v___x_695_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_698_ = _res.v0;
v___y_699_ = _res.v1;
}
lean_dec(v___x_666_);
if (v___y_699_ == 0)
{
size_t v_sz_700_; lean_object* v___y_701_; uint8_t v___y_702_; 
v_sz_700_ = lean_array_size(v___x_678_);
lean_inc_ref(v___x_676_);
lean_inc(v___x_691_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4(v___x_691_, v___x_676_, v___x_678_, v_sz_700_, v___x_697_, v___y_698_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_701_ = _res.v0;
v___y_702_ = _res.v1;
}
lean_dec_ref(v___x_678_);
if (v___y_702_ == 0)
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; uint8_t v___x_711_; uint8_t v___x_712_; lean_object* v___y_713_; uint8_t v___y_714_; 
v___x_703_ = l_Lean_mkAppN(v___y_701_, v___x_682_);
lean_inc(v___x_683_);
v___x_704_ = l_Lean_Expr_app___override(v___x_703_, v___x_683_);
v___x_705_ = l_Array_append___redArg(v___x_674_, v___x_676_);
lean_dec_ref(v___x_676_);
v___x_706_ = l_Array_append___redArg(v___x_705_, v___x_682_);
lean_dec_ref(v___x_682_);
v___x_707_ = lean_mk_empty_array_with_capacity(v___x_679_);
v___x_708_ = lean_array_push(v___x_707_, v___x_683_);
v___x_709_ = l_Array_append___redArg(v___x_706_, v___x_708_);
lean_dec_ref(v___x_708_);
v___x_710_ = l_Lean_Expr_sort___override(v___x_691_);
v___x_711_ = 0;
v___x_712_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_709_, v___x_710_, v___x_711_, v___x_668_, v___x_668_, v___x_712_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_713_ = _res.v0;
v___y_714_ = _res.v1;
}
if (v___y_714_ == 0)
{
lean_object* v___y_715_; uint8_t v___y_716_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_709_, v___x_704_, v___x_711_, v___x_668_, v___x_711_, v___x_668_, v___x_712_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v___y_715_ = _res.v0;
v___y_716_ = _res.v1;
}
lean_dec_ref(v___x_709_);
if (v___y_716_ == 0)
{
lean_object* v___x_717_; 
v___x_717_ = lean_box(1);
return l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(v_belowName_656_, v_levelParams_657_, v___y_713_, v___y_715_, v___x_717_, v___y_663_);
}
else
{
uint8_t v_tag_720_; 
lean_dec(v___y_713_);
lean_dec(v_levelParams_657_);
lean_dec(v_belowName_656_);
v_tag_720_ = 1;
struct lean_results_1 _res = {v___y_715_, v_tag_720_};
return _res;
}
}
else
{
uint8_t v_tag_721_; 
lean_dec_ref(v___x_709_);
lean_dec_ref(v___x_704_);
lean_dec(v_levelParams_657_);
lean_dec(v_belowName_656_);
v_tag_721_ = 1;
struct lean_results_1 _res = {v___y_713_, v_tag_721_};
return _res;
}
}
else
{
uint8_t v_tag_722_; 
lean_dec(v___x_691_);
lean_dec(v___x_683_);
lean_dec_ref(v___x_682_);
lean_dec_ref(v___x_676_);
lean_dec_ref(v___x_674_);
lean_dec(v_levelParams_657_);
lean_dec(v_belowName_656_);
v_tag_722_ = 1;
struct lean_results_1 _res = {v___y_701_, v_tag_722_};
return _res;
}
}
else
{
uint8_t v_tag_723_; 
lean_dec(v___x_691_);
lean_dec(v___x_683_);
lean_dec_ref(v___x_682_);
lean_dec_ref(v___x_678_);
lean_dec_ref(v___x_676_);
lean_dec_ref(v___x_674_);
lean_dec(v_levelParams_657_);
lean_dec(v_belowName_656_);
v_tag_723_ = 1;
struct lean_results_1 _res = {v___y_698_, v_tag_723_};
return _res;
}
}
else
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
lean_dec(v___y_688_);
lean_dec_ref(v___x_682_);
lean_dec_ref(v___x_678_);
lean_dec_ref(v___x_676_);
lean_dec_ref(v___x_674_);
lean_dec(v___x_666_);
lean_dec(v_levelParams_657_);
lean_dec(v_belowName_656_);
lean_dec(v_recName_655_);
lean_dec(v_tail_654_);
lean_dec(v_head_653_);
v___x_724_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5);
v___x_725_ = l_Lean_MessageData_ofExpr(v___x_683_);
v___x_726_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_724_);
lean_ctor_set(v___x_726_, 1, v___x_725_);
v___x_727_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7);
v___x_728_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_728_, 0, v___x_726_);
lean_ctor_set(v___x_728_, 1, v___x_727_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_728_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
}
}
else
{
uint8_t v_tag_731_; 
lean_dec(v___x_683_);
lean_dec_ref(v___x_682_);
lean_dec_ref(v___x_678_);
lean_dec_ref(v___x_676_);
lean_dec_ref(v___x_674_);
lean_dec(v___x_666_);
lean_dec(v_levelParams_657_);
lean_dec(v_belowName_656_);
lean_dec(v_recName_655_);
lean_dec(v_tail_654_);
lean_dec(v_head_653_);
v_tag_731_ = 1;
struct lean_results_1 _res = {v___y_688_, v_tag_731_};
return _res;
}
}
else
{
lean_object* v_a_732_; uint8_t v_tag_733_; 
lean_dec(v___x_683_);
lean_dec_ref(v___x_682_);
lean_dec_ref(v___x_678_);
lean_dec_ref(v___x_676_);
lean_dec_ref(v___x_674_);
lean_dec(v___x_666_);
lean_dec(v_levelParams_657_);
lean_dec(v_belowName_656_);
lean_dec(v_recName_655_);
lean_dec(v_tail_654_);
lean_dec(v_head_653_);
v_a_732_ = lean_ctor_get(v___x_686_, 0);
lean_inc(v_a_732_);
lean_dec_ref_known(v___x_686_, 1);
v_tag_733_ = 1;
struct lean_results_1 _res = {v_a_732_, v_tag_733_};
return _res;
}
}
else
{
lean_object* v_a_734_; uint8_t v_tag_735_; 
lean_dec(v___x_683_);
lean_dec_ref(v___x_682_);
lean_dec_ref(v___x_678_);
lean_dec_ref(v___x_676_);
lean_dec_ref(v___x_674_);
lean_dec(v___x_666_);
lean_dec(v_levelParams_657_);
lean_dec(v_belowName_656_);
lean_dec(v_recName_655_);
lean_dec(v_tail_654_);
lean_dec(v_head_653_);
v_a_734_ = lean_ctor_get(v___x_684_, 0);
lean_inc(v_a_734_);
lean_dec_ref_known(v___x_684_, 1);
v_tag_735_ = 1;
struct lean_results_1 _res = {v_a_734_, v_tag_735_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___boxed(lean_object* v_nParams_736_, lean_object* v_numMotives_737_, lean_object* v_numMinors_738_, lean_object* v___x_739_, lean_object* v_head_740_, lean_object* v_tail_741_, lean_object* v_recName_742_, lean_object* v_belowName_743_, lean_object* v_levelParams_744_, lean_object* v_refArgs_745_, lean_object* v_x_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_){
_start:
{
lean_object* v_res_752_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0(v_nParams_736_, v_numMotives_737_, v_numMinors_738_, v___x_739_, v_head_740_, v_tail_741_, v_recName_742_, v_belowName_743_, v_levelParams_744_, v_refArgs_745_, v_x_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_);
v_res_752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_752_, 0, _res.v0);
}
lean_dec(v___y_750_);
lean_dec_ref(v___y_749_);
lean_dec(v___y_748_);
lean_dec_ref(v___y_747_);
lean_dec_ref(v_x_746_);
lean_dec_ref(v___x_739_);
lean_dec(v_numMinors_738_);
lean_dec(v_numMotives_737_);
return v_res_752_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_753_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0);
v___x_754_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_754_, 0, v___x_753_);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg(){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___closed__0);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___boxed(lean_object* v___dummy_757_){
_start:
{
lean_object* v_res_758_; 
v_res_758_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg();
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__1(lean_object* v_a_759_, lean_object* v_a_760_){
_start:
{
if (!lean_is_scalar(v_a_759_))
{
lean_object* v_head_762_; lean_object* v_tail_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_772_; 
v_head_762_ = lean_ctor_get(v_a_759_, 0);
v_tail_763_ = lean_ctor_get(v_a_759_, 1);
v_isSharedCheck_772_ = !lean_is_exclusive(v_a_759_);
if (v_isSharedCheck_772_ == 0)
{
v___x_765_ = v_a_759_;
v_isShared_766_ = v_isSharedCheck_772_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_tail_763_);
lean_inc(v_head_762_);
lean_dec(v_a_759_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_772_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_767_; lean_object* v___x_769_; 
v___x_767_ = l_Lean_Level_param___override(v_head_762_);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 1, v_a_760_);
lean_ctor_set(v___x_765_, 0, v___x_767_);
v___x_769_ = v___x_765_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v___x_767_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v_a_760_);
v___x_769_ = v_reuseFailAlloc_771_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
v_a_759_ = v_tail_763_;
v_a_760_ = v___x_769_;
goto _start;
}
}
}
else
{
lean_object* v___x_761_; 
v___x_761_ = l_List_reverse___redArg(v_a_760_);
return v___x_761_;
}
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_773_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0);
v___x_774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
return v___x_774_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_775_; lean_object* v___x_776_; 
v___x_775_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0);
v___x_776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_776_, 0, v___x_775_);
lean_ctor_set(v___x_776_, 1, v___x_775_);
return v___x_776_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2(void){
_start:
{
lean_object* v___x_777_; 
v___x_777_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg();
return v___x_777_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3(void){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_778_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0);
v___x_779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
return v___x_779_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__4(void){
_start:
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; 
v___x_780_ = lean_unsigned_to_nat(0u);
v___x_781_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0);
v___x_782_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_782_, 0, v___x_781_);
lean_ctor_set(v___x_782_, 1, v___x_781_);
lean_ctor_set(v___x_782_, 2, v___x_780_);
return v___x_782_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5(void){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_783_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0);
v___x_784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_784_, 0, v___x_783_);
lean_ctor_set(v___x_784_, 1, v___x_783_);
return v___x_784_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6(void){
_start:
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_785_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0);
v___x_786_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5);
v___x_787_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__4, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__4_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__4);
v___x_788_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3);
v___x_789_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0);
v___x_790_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2);
v___x_791_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_791_, 0, v___x_790_);
lean_ctor_set(v___x_791_, 1, v___x_789_);
lean_ctor_set(v___x_791_, 2, v___x_788_);
lean_ctor_set(v___x_791_, 3, v___x_789_);
lean_ctor_set(v___x_791_, 4, v___x_789_);
lean_ctor_set(v___x_791_, 5, v___x_789_);
lean_ctor_set(v___x_791_, 6, v___x_787_);
lean_ctor_set(v___x_791_, 7, v___x_786_);
lean_ctor_set(v___x_791_, 8, v___x_785_);
return v___x_791_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg(lean_object* v_declName_792_, uint8_t v_s_793_, lean_object* v___y_794_, lean_object* v___y_795_){
_start:
{
lean_object* v___x_797_; lean_object* v_env_798_; lean_object* v_nextMacroScope_799_; lean_object* v_ngen_800_; lean_object* v_auxDeclNGen_801_; lean_object* v_traceState_802_; lean_object* v_recordedDeps_803_; lean_object* v_messages_804_; lean_object* v_infoState_805_; lean_object* v_snapshotTasks_806_; lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_835_; 
v___x_797_ = lean_st_ref_take(v___y_795_);
v_env_798_ = lean_ctor_get(v___x_797_, 0);
v_nextMacroScope_799_ = lean_ctor_get(v___x_797_, 1);
v_ngen_800_ = lean_ctor_get(v___x_797_, 2);
v_auxDeclNGen_801_ = lean_ctor_get(v___x_797_, 3);
v_traceState_802_ = lean_ctor_get(v___x_797_, 4);
v_recordedDeps_803_ = lean_ctor_get(v___x_797_, 6);
v_messages_804_ = lean_ctor_get(v___x_797_, 7);
v_infoState_805_ = lean_ctor_get(v___x_797_, 8);
v_snapshotTasks_806_ = lean_ctor_get(v___x_797_, 9);
v_isSharedCheck_835_ = !lean_is_exclusive(v___x_797_);
if (v_isSharedCheck_835_ == 0)
{
lean_object* v_unused_836_; 
v_unused_836_ = lean_ctor_get(v___x_797_, 5);
lean_dec(v_unused_836_);
v___x_808_ = v___x_797_;
v_isShared_809_ = v_isSharedCheck_835_;
goto v_resetjp_807_;
}
else
{
lean_inc(v_snapshotTasks_806_);
lean_inc(v_infoState_805_);
lean_inc(v_messages_804_);
lean_inc(v_recordedDeps_803_);
lean_inc(v_traceState_802_);
lean_inc(v_auxDeclNGen_801_);
lean_inc(v_ngen_800_);
lean_inc(v_nextMacroScope_799_);
lean_inc(v_env_798_);
lean_dec(v___x_797_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_835_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
uint8_t v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_815_; 
v___x_810_ = 0;
v___x_811_ = lean_box(0);
v___x_812_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_798_, v_declName_792_, v_s_793_, v___x_810_, v___x_811_);
v___x_813_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 5, v___x_813_);
lean_ctor_set(v___x_808_, 0, v___x_812_);
v___x_815_ = v___x_808_;
goto v_reusejp_814_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v___x_812_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v_nextMacroScope_799_);
lean_ctor_set(v_reuseFailAlloc_834_, 2, v_ngen_800_);
lean_ctor_set(v_reuseFailAlloc_834_, 3, v_auxDeclNGen_801_);
lean_ctor_set(v_reuseFailAlloc_834_, 4, v_traceState_802_);
lean_ctor_set(v_reuseFailAlloc_834_, 5, v___x_813_);
lean_ctor_set(v_reuseFailAlloc_834_, 6, v_recordedDeps_803_);
lean_ctor_set(v_reuseFailAlloc_834_, 7, v_messages_804_);
lean_ctor_set(v_reuseFailAlloc_834_, 8, v_infoState_805_);
lean_ctor_set(v_reuseFailAlloc_834_, 9, v_snapshotTasks_806_);
v___x_815_ = v_reuseFailAlloc_834_;
goto v_reusejp_814_;
}
v_reusejp_814_:
{
lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v_mctx_818_; lean_object* v_zetaDeltaFVarIds_819_; lean_object* v_postponed_820_; lean_object* v_diag_821_; lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_832_; 
v___x_816_ = lean_st_ref_put(v___y_795_, v___x_815_);
v___x_817_ = lean_st_ref_take(v___y_794_);
v_mctx_818_ = lean_ctor_get(v___x_817_, 0);
v_zetaDeltaFVarIds_819_ = lean_ctor_get(v___x_817_, 2);
v_postponed_820_ = lean_ctor_get(v___x_817_, 3);
v_diag_821_ = lean_ctor_get(v___x_817_, 4);
v_isSharedCheck_832_ = !lean_is_exclusive(v___x_817_);
if (v_isSharedCheck_832_ == 0)
{
lean_object* v_unused_833_; 
v_unused_833_ = lean_ctor_get(v___x_817_, 1);
lean_dec(v_unused_833_);
v___x_823_ = v___x_817_;
v_isShared_824_ = v_isSharedCheck_832_;
goto v_resetjp_822_;
}
else
{
lean_inc(v_diag_821_);
lean_inc(v_postponed_820_);
lean_inc(v_zetaDeltaFVarIds_819_);
lean_inc(v_mctx_818_);
lean_dec(v___x_817_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_832_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_828_; 
v___x_825_ = lean_box(0);
v___x_826_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6);
if (v_isShared_824_ == 0)
{
lean_ctor_set(v___x_823_, 1, v___x_826_);
v___x_828_ = v___x_823_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v_mctx_818_);
lean_ctor_set(v_reuseFailAlloc_831_, 1, v___x_826_);
lean_ctor_set(v_reuseFailAlloc_831_, 2, v_zetaDeltaFVarIds_819_);
lean_ctor_set(v_reuseFailAlloc_831_, 3, v_postponed_820_);
lean_ctor_set(v_reuseFailAlloc_831_, 4, v_diag_821_);
v___x_828_ = v_reuseFailAlloc_831_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
lean_object* v___x_829_; uint8_t v_tag_830_; 
v___x_829_ = lean_st_ref_put(v___y_794_, v___x_828_);
v_tag_830_ = 0;
struct lean_results_1 _res = {v___x_825_, v_tag_830_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___boxed(lean_object* v_declName_837_, lean_object* v_s_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
uint8_t v_s_boxed_842_; lean_object* v_res_843_; 
v_s_boxed_842_ = lean_unbox(v_s_838_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg(v_declName_837_, v_s_boxed_842_, v___y_839_, v___y_840_);
v_res_843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_843_, 0, _res.v0);
}
lean_dec(v___y_840_);
lean_dec(v___y_839_);
return v_res_843_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(lean_object* v_declName_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_){
_start:
{
uint8_t v___x_850_; 
v___x_850_ = 0;
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg(v_declName_844_, v___x_850_, v___y_846_, v___y_848_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7___boxed(lean_object* v_declName_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
lean_object* v_res_859_; 
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(v_declName_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
return v_res_859_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0(void){
_start:
{
lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_860_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0);
v___x_861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_861_, 0, v___x_860_);
return v___x_861_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__1(void){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_862_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0);
v___x_863_ = lean_unsigned_to_nat(0u);
v___x_864_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
lean_ctor_set(v___x_864_, 1, v___x_863_);
lean_ctor_set(v___x_864_, 2, v___x_863_);
lean_ctor_set(v___x_864_, 3, v___x_863_);
lean_ctor_set(v___x_864_, 4, v___x_862_);
lean_ctor_set(v___x_864_, 5, v___x_862_);
lean_ctor_set(v___x_864_, 6, v___x_862_);
lean_ctor_set(v___x_864_, 7, v___x_862_);
lean_ctor_set(v___x_864_, 8, v___x_862_);
lean_ctor_set(v___x_864_, 9, v___x_862_);
lean_ctor_set(v___x_864_, 10, v___x_862_);
return v___x_864_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__2(void){
_start:
{
lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_865_ = lean_unsigned_to_nat(32u);
v___x_866_ = lean_mk_empty_array_with_capacity(v___x_865_);
v___x_867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_867_, 0, v___x_866_);
return v___x_867_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__3(void){
_start:
{
size_t v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_868_ = ((size_t)5ULL);
v___x_869_ = lean_unsigned_to_nat(0u);
v___x_870_ = lean_unsigned_to_nat(32u);
v___x_871_ = lean_mk_empty_array_with_capacity(v___x_870_);
v___x_872_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__2);
v___x_873_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_873_, 0, v___x_872_);
lean_ctor_set(v___x_873_, 1, v___x_871_);
lean_ctor_set(v___x_873_, 2, v___x_869_);
lean_ctor_set(v___x_873_, 3, v___x_869_);
lean_ctor_set_usize(v___x_873_, 4, v___x_868_);
return v___x_873_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__4(void){
_start:
{
lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v___x_874_ = lean_box(1);
v___x_875_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__3);
v___x_876_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0);
v___x_877_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_877_, 0, v___x_876_);
lean_ctor_set(v___x_877_, 1, v___x_875_);
lean_ctor_set(v___x_877_, 2, v___x_874_);
return v___x_877_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6(void){
_start:
{
lean_object* v___x_879_; lean_object* v___x_880_; 
v___x_879_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__5));
v___x_880_ = l_Lean_stringToMessageData(v___x_879_);
return v___x_880_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__8(void){
_start:
{
lean_object* v___x_882_; lean_object* v___x_883_; 
v___x_882_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__7));
v___x_883_ = l_Lean_stringToMessageData(v___x_882_);
return v___x_883_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__10(void){
_start:
{
lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_885_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__9));
v___x_886_ = l_Lean_stringToMessageData(v___x_885_);
return v___x_886_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__12(void){
_start:
{
lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_888_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__11));
v___x_889_ = l_Lean_stringToMessageData(v___x_888_);
return v___x_889_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__14(void){
_start:
{
lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_891_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__13));
v___x_892_ = l_Lean_stringToMessageData(v___x_891_);
return v___x_892_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__16(void){
_start:
{
lean_object* v___x_894_; lean_object* v___x_895_; 
v___x_894_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__15));
v___x_895_ = l_Lean_stringToMessageData(v___x_894_);
return v___x_895_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__18(void){
_start:
{
lean_object* v___x_897_; lean_object* v___x_898_; 
v___x_897_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__17));
v___x_898_ = l_Lean_stringToMessageData(v___x_897_);
return v___x_898_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__20(void){
_start:
{
lean_object* v___x_900_; lean_object* v___x_901_; 
v___x_900_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__19));
v___x_901_ = l_Lean_stringToMessageData(v___x_900_);
return v___x_901_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__22(void){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; 
v___x_903_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__21));
v___x_904_ = l_Lean_stringToMessageData(v___x_903_);
return v___x_904_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__24(void){
_start:
{
lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_906_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__23));
v___x_907_ = l_Lean_stringToMessageData(v___x_906_);
return v___x_907_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__26(void){
_start:
{
lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_909_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__25));
v___x_910_ = l_Lean_stringToMessageData(v___x_909_);
return v___x_910_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg(lean_object* v_msg_911_, lean_object* v_declHint_912_, lean_object* v___y_913_){
_start:
{
lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v_env_917_; uint8_t v___x_918_; 
v___x_915_ = lean_box(0);
v___x_916_ = lean_st_ref_get(v___y_913_);
v_env_917_ = lean_ctor_get(v___x_916_, 0);
lean_inc_ref(v_env_917_);
lean_dec(v___x_916_);
v___x_918_ = l_Lean_Name_isAnonymous(v_declHint_912_);
if (v___x_918_ == 0)
{
uint8_t v_isExporting_919_; 
v_isExporting_919_ = lean_ctor_get_uint8(v_env_917_, sizeof(void*)*13);
if (v_isExporting_919_ == 0)
{
uint8_t v_tag_920_; 
lean_dec_ref(v_env_917_);
lean_dec(v_declHint_912_);
v_tag_920_ = 0;
struct lean_results_1 _res = {v_msg_911_, v_tag_920_};
return _res;
}
else
{
lean_object* v___x_921_; uint8_t v___x_922_; 
lean_inc_ref(v_env_917_);
v___x_921_ = l_Lean_Environment_setExporting(v_env_917_, v___x_918_);
v___x_922_ = l_Lean_Environment_contains(v___x_921_, v_declHint_912_, v_isExporting_919_);
if (v___x_922_ == 0)
{
uint8_t v_tag_923_; 
lean_dec_ref(v___x_921_);
lean_dec_ref(v_env_917_);
lean_dec(v_declHint_912_);
v_tag_923_ = 0;
struct lean_results_1 _res = {v_msg_911_, v_tag_923_};
return _res;
}
else
{
lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v_c_929_; lean_object* v___x_930_; 
v___x_924_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__1);
v___x_925_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__4);
v___x_926_ = l_Lean_Options_empty;
lean_inc_ref(v___x_921_);
v___x_927_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_927_, 0, v___x_921_);
lean_ctor_set(v___x_927_, 1, v___x_924_);
lean_ctor_set(v___x_927_, 2, v___x_925_);
lean_ctor_set(v___x_927_, 3, v___x_926_);
lean_inc(v_declHint_912_);
v___x_928_ = l_Lean_MessageData_ofConstName(v_declHint_912_, v___x_918_);
v_c_929_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_929_, 0, v___x_927_);
lean_ctor_set(v_c_929_, 1, v___x_928_);
v___x_930_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_921_, v_declHint_912_);
lean_dec_ref(v___x_921_);
if (!lean_is_scalar(v___x_930_))
{
lean_object* v_val_938_; lean_object* v___x_939_; lean_object* v_modules_940_; lean_object* v_moduleNames_941_; lean_object* v_mod_942_; uint8_t v___x_955_; 
v_val_938_ = lean_ctor_get(v___x_930_, 0);
lean_inc(v_val_938_);
lean_dec_ref_known(v___x_930_, 1);
v___x_939_ = l_Lean_Environment_header(v_env_917_);
lean_dec_ref(v_env_917_);
v_modules_940_ = lean_ctor_get(v___x_939_, 3);
lean_inc_ref(v_modules_940_);
v_moduleNames_941_ = lean_ctor_get(v___x_939_, 4);
lean_inc_ref(v_moduleNames_941_);
lean_dec_ref(v___x_939_);
v_mod_942_ = lean_array_get(v___x_915_, v_moduleNames_941_, v_val_938_);
lean_dec_ref(v_moduleNames_941_);
v___x_955_ = l_Lean_isPrivateName(v_declHint_912_);
lean_dec(v_declHint_912_);
if (v___x_955_ == 0)
{
lean_object* v___x_956_; uint8_t v___x_957_; 
v___x_956_ = lean_array_get_size(v_modules_940_);
v___x_957_ = lean_nat_dec_lt(v_val_938_, v___x_956_);
if (v___x_957_ == 0)
{
lean_dec_ref(v_modules_940_);
lean_dec(v_val_938_);
goto v___jp_943_;
}
else
{
lean_object* v___x_958_; lean_object* v_toImport_959_; uint8_t v_isExported_960_; 
v___x_958_ = lean_array_fget(v_modules_940_, v_val_938_);
lean_dec(v_val_938_);
lean_dec_ref(v_modules_940_);
v_toImport_959_ = lean_ctor_get(v___x_958_, 0);
lean_inc_ref(v_toImport_959_);
lean_dec(v___x_958_);
v_isExported_960_ = lean_ctor_get_uint8(v_toImport_959_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_959_);
if (v_isExported_960_ == 0)
{
goto v___jp_943_;
}
else
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; uint8_t v_tag_974_; 
v___x_961_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__16);
v___x_962_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_962_, 0, v___x_961_);
lean_ctor_set(v___x_962_, 1, v_c_929_);
v___x_963_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__18);
v___x_964_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_964_, 0, v___x_962_);
lean_ctor_set(v___x_964_, 1, v___x_963_);
v___x_965_ = l_Lean_MessageData_ofName(v_mod_942_);
lean_inc_ref(v___x_965_);
v___x_966_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_966_, 0, v___x_964_);
lean_ctor_set(v___x_966_, 1, v___x_965_);
v___x_967_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__20);
v___x_968_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_968_, 0, v___x_966_);
lean_ctor_set(v___x_968_, 1, v___x_967_);
v___x_969_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_969_, 0, v___x_968_);
lean_ctor_set(v___x_969_, 1, v___x_965_);
v___x_970_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__22);
v___x_971_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_971_, 0, v___x_969_);
lean_ctor_set(v___x_971_, 1, v___x_970_);
v___x_972_ = l_Lean_MessageData_note(v___x_971_);
v___x_973_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_973_, 0, v_msg_911_);
lean_ctor_set(v___x_973_, 1, v___x_972_);
v_tag_974_ = 0;
struct lean_results_1 _res = {v___x_973_, v_tag_974_};
return _res;
}
}
}
else
{
lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; uint8_t v_tag_985_; 
lean_dec_ref(v_modules_940_);
lean_dec(v_val_938_);
v___x_975_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6);
v___x_976_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_975_);
lean_ctor_set(v___x_976_, 1, v_c_929_);
v___x_977_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__24);
v___x_978_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_978_, 0, v___x_976_);
lean_ctor_set(v___x_978_, 1, v___x_977_);
v___x_979_ = l_Lean_MessageData_ofName(v_mod_942_);
v___x_980_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_980_, 0, v___x_978_);
lean_ctor_set(v___x_980_, 1, v___x_979_);
v___x_981_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__26);
v___x_982_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_982_, 0, v___x_980_);
lean_ctor_set(v___x_982_, 1, v___x_981_);
v___x_983_ = l_Lean_MessageData_note(v___x_982_);
v___x_984_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_984_, 0, v_msg_911_);
lean_ctor_set(v___x_984_, 1, v___x_983_);
v_tag_985_ = 0;
struct lean_results_1 _res = {v___x_984_, v_tag_985_};
return _res;
}
v___jp_943_:
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; uint8_t v_tag_954_; 
v___x_944_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__10);
v___x_945_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_945_, 0, v___x_944_);
lean_ctor_set(v___x_945_, 1, v_c_929_);
v___x_946_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__12);
v___x_947_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_947_, 0, v___x_945_);
lean_ctor_set(v___x_947_, 1, v___x_946_);
v___x_948_ = l_Lean_MessageData_ofName(v_mod_942_);
v___x_949_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_949_, 0, v___x_947_);
lean_ctor_set(v___x_949_, 1, v___x_948_);
v___x_950_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__14);
v___x_951_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_951_, 0, v___x_949_);
lean_ctor_set(v___x_951_, 1, v___x_950_);
v___x_952_ = l_Lean_MessageData_note(v___x_951_);
v___x_953_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_953_, 0, v_msg_911_);
lean_ctor_set(v___x_953_, 1, v___x_952_);
v_tag_954_ = 0;
struct lean_results_1 _res = {v___x_953_, v_tag_954_};
return _res;
}
}
else
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; uint8_t v_tag_937_; 
lean_dec_ref(v_env_917_);
lean_dec(v_declHint_912_);
v___x_931_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6);
v___x_932_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
lean_ctor_set(v___x_932_, 1, v_c_929_);
v___x_933_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__8);
v___x_934_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_934_, 0, v___x_932_);
lean_ctor_set(v___x_934_, 1, v___x_933_);
v___x_935_ = l_Lean_MessageData_note(v___x_934_);
v___x_936_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_936_, 0, v_msg_911_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
v_tag_937_ = 0;
struct lean_results_1 _res = {v___x_936_, v_tag_937_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_986_; 
lean_dec_ref(v_env_917_);
lean_dec(v_declHint_912_);
v_tag_986_ = 0;
struct lean_results_1 _res = {v_msg_911_, v_tag_986_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___boxed(lean_object* v_msg_987_, lean_object* v_declHint_988_, lean_object* v___y_989_, lean_object* v___y_990_){
_start:
{
lean_object* v_res_991_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg(v_msg_987_, v_declHint_988_, v___y_989_);
v_res_991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_991_, 0, _res.v0);
}
lean_dec(v___y_989_);
return v_res_991_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15(lean_object* v_msg_992_, lean_object* v_declHint_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_){
_start:
{
lean_object* v___y_999_; uint8_t v___y_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; uint8_t v_tag_1003_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg(v_msg_992_, v_declHint_993_, v___y_997_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
v___x_1001_ = l_Lean_unknownIdentifierMessageTag;
v___x_1002_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1002_, 0, v___x_1001_);
lean_ctor_set(v___x_1002_, 1, v___y_999_);
v_tag_1003_ = 0;
struct lean_results_1 _res = {v___x_1002_, v_tag_1003_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15___boxed(lean_object* v_msg_1004_, lean_object* v_declHint_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_){
_start:
{
lean_object* v_res_1011_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15(v_msg_1004_, v_declHint_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_);
v_res_1011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1011_, 0, _res.v0);
}
lean_dec(v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec(v___y_1007_);
lean_dec_ref(v___y_1006_);
return v_res_1011_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg(lean_object* v_ref_1012_, lean_object* v_msg_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_){
_start:
{
lean_object* v_toCold_1019_; lean_object* v_currRecDepth_1020_; lean_object* v_ref_1021_; uint16_t v_optionFlags_1022_; uint8_t v_suppressElabErrors_1023_; uint8_t v_checkDeprecated_1024_; uint8_t v_isRecordingDeps_1025_; lean_object* v_ref_1026_; lean_object* v___x_1027_; lean_object* v___y_1028_; uint8_t v___y_1029_; 
v_toCold_1019_ = lean_ctor_get(v___y_1016_, 0);
v_currRecDepth_1020_ = lean_ctor_get(v___y_1016_, 1);
v_ref_1021_ = lean_ctor_get(v___y_1016_, 2);
v_optionFlags_1022_ = lean_ctor_get_uint16(v___y_1016_, sizeof(void*)*3);
v_suppressElabErrors_1023_ = lean_ctor_get_uint8(v___y_1016_, sizeof(void*)*3 + 2);
v_checkDeprecated_1024_ = lean_ctor_get_uint8(v___y_1016_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1025_ = lean_ctor_get_uint8(v___y_1016_, sizeof(void*)*3 + 4);
v_ref_1026_ = l_Lean_replaceRef(v_ref_1012_, v_ref_1021_);
lean_inc(v_currRecDepth_1020_);
lean_inc_ref(v_toCold_1019_);
v___x_1027_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1027_, 0, v_toCold_1019_);
lean_ctor_set(v___x_1027_, 1, v_currRecDepth_1020_);
lean_ctor_set(v___x_1027_, 2, v_ref_1026_);
lean_ctor_set_uint16(v___x_1027_, sizeof(void*)*3, v_optionFlags_1022_);
lean_ctor_set_uint8(v___x_1027_, sizeof(void*)*3 + 2, v_suppressElabErrors_1023_);
lean_ctor_set_uint8(v___x_1027_, sizeof(void*)*3 + 3, v_checkDeprecated_1024_);
lean_ctor_set_uint8(v___x_1027_, sizeof(void*)*3 + 4, v_isRecordingDeps_1025_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v_msg_1013_, v___y_1014_, v___y_1015_, v___x_1027_, v___y_1017_);
v___y_1028_ = _res.v0;
v___y_1029_ = _res.v1;
}
lean_dec_ref_known(v___x_1027_, 3);
struct lean_results_1 _res = {v___y_1028_, v___y_1029_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg___boxed(lean_object* v_ref_1030_, lean_object* v_msg_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_){
_start:
{
lean_object* v_res_1037_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg(v_ref_1030_, v_msg_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_);
v_res_1037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1037_, 0, _res.v0);
}
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v_ref_1030_);
return v_res_1037_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg(lean_object* v_ref_1038_, lean_object* v_msg_1039_, lean_object* v_declHint_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_){
_start:
{
lean_object* v___y_1046_; uint8_t v___y_1047_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15(v_msg_1039_, v_declHint_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_);
v___y_1046_ = _res.v0;
v___y_1047_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg(v_ref_1038_, v___y_1046_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg___boxed(lean_object* v_ref_1050_, lean_object* v_msg_1051_, lean_object* v_declHint_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v_res_1058_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg(v_ref_1050_, v_msg_1051_, v_declHint_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
v_res_1058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1058_, 0, _res.v0);
}
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v_ref_1050_);
return v_res_1058_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1060_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__0));
v___x_1061_ = l_Lean_stringToMessageData(v___x_1060_);
return v___x_1061_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1063_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__2));
v___x_1064_ = l_Lean_stringToMessageData(v___x_1063_);
return v___x_1064_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg(lean_object* v_ref_1065_, lean_object* v_constName_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v___x_1072_; uint8_t v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1072_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1);
v___x_1073_ = 0;
lean_inc(v_constName_1066_);
v___x_1074_ = l_Lean_MessageData_ofConstName(v_constName_1066_, v___x_1073_);
v___x_1075_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1072_);
lean_ctor_set(v___x_1075_, 1, v___x_1074_);
v___x_1076_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3);
v___x_1077_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1075_);
lean_ctor_set(v___x_1077_, 1, v___x_1076_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg(v_ref_1065_, v___x_1077_, v_constName_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_ref_1080_, lean_object* v_constName_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_){
_start:
{
lean_object* v_res_1087_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg(v_ref_1080_, v_constName_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
v_res_1087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1087_, 0, _res.v0);
}
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v___y_1083_);
lean_dec_ref(v___y_1082_);
lean_dec(v_ref_1080_);
return v_res_1087_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg(lean_object* v_constName_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v_ref_1094_; 
v_ref_1094_ = lean_ctor_get(v___y_1091_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg(v_ref_1094_, v_constName_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v_res_1103_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg(v_constName_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
v_res_1103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1103_, 0, _res.v0);
}
lean_dec(v___y_1101_);
lean_dec_ref(v___y_1100_);
lean_dec(v___y_1099_);
lean_dec_ref(v___y_1098_);
return v_res_1103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(lean_object* v_constName_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v___x_1110_; lean_object* v_env_1111_; uint8_t v___x_1112_; lean_object* v___x_1113_; 
v___x_1110_ = lean_st_ref_get(v___y_1108_);
v_env_1111_ = lean_ctor_get(v___x_1110_, 0);
lean_inc_ref(v_env_1111_);
lean_dec(v___x_1110_);
v___x_1112_ = 0;
v___x_1113_ = l_Lean_Environment_find_x3f(v_env_1111_, v_constName_1104_, v___x_1112_);
lean_dec_ref(v_env_1111_);
if (!lean_is_scalar(v___x_1113_))
{
lean_object* v_val_1116_; uint8_t v_tag_1117_; 
lean_dec(v_constName_1104_);
v_val_1116_ = lean_ctor_get(v___x_1113_, 0);
lean_inc(v_val_1116_);
lean_dec_ref_known(v___x_1113_, 1);
v_tag_1117_ = 0;
struct lean_results_1 _res = {v_val_1116_, v_tag_1117_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg(v_constName_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0___boxed(lean_object* v_constName_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
lean_object* v_res_1124_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_constName_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_);
v_res_1124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1124_, 0, _res.v0);
}
lean_dec(v___y_1122_);
lean_dec_ref(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec_ref(v___y_1119_);
return v_res_1124_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1(void){
_start:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1126_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__0));
v___x_1127_ = l_Lean_stringToMessageData(v___x_1126_);
return v___x_1127_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3(void){
_start:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1129_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__2));
v___x_1130_ = l_Lean_stringToMessageData(v___x_1129_);
return v___x_1130_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__5(void){
_start:
{
lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1132_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__4));
v___x_1133_ = l_Lean_stringToMessageData(v___x_1132_);
return v___x_1133_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(lean_object* v_recName_1134_, lean_object* v_nParams_1135_, lean_object* v_belowName_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_){
_start:
{
lean_object* v___x_1142_; lean_object* v___y_1143_; uint8_t v___y_1144_; 
v___x_1142_ = l_Lean_instInhabitedExpr;
lean_inc(v_recName_1134_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_recName_1134_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_);
v___y_1143_ = _res.v0;
v___y_1144_ = _res.v1;
}
if (v___y_1144_ == 0)
{
if (lean_obj_tag(v___y_1143_) == 7)
{
lean_object* v_val_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1251_; 
v_val_1145_ = lean_ctor_get(v___y_1143_, 0);
v_isSharedCheck_1251_ = !lean_is_exclusive(v___y_1143_);
if (v_isSharedCheck_1251_ == 0)
{
v___x_1147_ = v___y_1143_;
v_isShared_1148_ = v_isSharedCheck_1251_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_val_1145_);
lean_dec(v___y_1143_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1251_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v_toConstantVal_1149_; lean_object* v_numMotives_1150_; lean_object* v_numMinors_1151_; lean_object* v_levelParams_1152_; lean_object* v_type_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v_toConstantVal_1149_ = lean_ctor_get(v_val_1145_, 0);
lean_inc_ref(v_toConstantVal_1149_);
v_numMotives_1150_ = lean_ctor_get(v_val_1145_, 4);
lean_inc(v_numMotives_1150_);
v_numMinors_1151_ = lean_ctor_get(v_val_1145_, 5);
lean_inc(v_numMinors_1151_);
lean_dec_ref(v_val_1145_);
v_levelParams_1152_ = lean_ctor_get(v_toConstantVal_1149_, 1);
lean_inc_n(v_levelParams_1152_, 2);
v_type_1153_ = lean_ctor_get(v_toConstantVal_1149_, 2);
lean_inc_ref(v_type_1153_);
lean_dec_ref(v_toConstantVal_1149_);
v___x_1154_ = lean_box(0);
v___x_1155_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__1(v_levelParams_1152_, v___x_1154_);
if (lean_obj_tag(v___x_1155_) == 1)
{
lean_object* v_head_1156_; lean_object* v_tail_1157_; lean_object* v___f_1158_; uint8_t v___x_1159_; lean_object* v___y_1160_; uint8_t v___y_1161_; 
v_head_1156_ = lean_ctor_get(v___x_1155_, 0);
lean_inc(v_head_1156_);
v_tail_1157_ = lean_ctor_get(v___x_1155_, 1);
lean_inc(v_tail_1157_);
lean_dec_ref_known(v___x_1155_, 2);
v___f_1158_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___boxed), 16, 9);
lean_closure_set(v___f_1158_, 0, v_nParams_1135_);
lean_closure_set(v___f_1158_, 1, v_numMotives_1150_);
lean_closure_set(v___f_1158_, 2, v_numMinors_1151_);
lean_closure_set(v___f_1158_, 3, v___x_1142_);
lean_closure_set(v___f_1158_, 4, v_head_1156_);
lean_closure_set(v___f_1158_, 5, v_tail_1157_);
lean_closure_set(v___f_1158_, 6, v_recName_1134_);
lean_closure_set(v___f_1158_, 7, v_belowName_1136_);
lean_closure_set(v___f_1158_, 8, v_levelParams_1152_);
v___x_1159_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_type_1153_, v___f_1158_, v___x_1159_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_);
v___y_1160_ = _res.v0;
v___y_1161_ = _res.v1;
}
if (v___y_1161_ == 0)
{
lean_object* v___x_1163_; 
lean_inc(v___y_1160_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set_tag(v___x_1147_, 1);
lean_ctor_set(v___x_1147_, 0, v___y_1160_);
v___x_1163_ = v___x_1147_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v___y_1160_);
v___x_1163_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
lean_object* v___y_1164_; uint8_t v___y_1165_; 
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_1163_, v___x_1159_, v_a_1139_, v_a_1140_);
v___y_1164_ = _res.v0;
v___y_1165_ = _res.v1;
}
if (v___y_1165_ == 0)
{
lean_object* v_toConstantVal_1166_; lean_object* v_name_1167_; lean_object* v___y_1168_; uint8_t v___y_1169_; lean_object* v___x_1170_; lean_object* v_env_1171_; lean_object* v_nextMacroScope_1172_; lean_object* v_ngen_1173_; lean_object* v_auxDeclNGen_1174_; lean_object* v_traceState_1175_; lean_object* v_recordedDeps_1176_; lean_object* v_messages_1177_; lean_object* v_infoState_1178_; lean_object* v_snapshotTasks_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1240_; 
lean_dec(v___y_1164_);
v_toConstantVal_1166_ = lean_ctor_get(v___y_1160_, 0);
lean_inc_ref(v_toConstantVal_1166_);
lean_dec(v___y_1160_);
v_name_1167_ = lean_ctor_get(v_toConstantVal_1166_, 0);
lean_inc_n(v_name_1167_, 2);
lean_dec_ref(v_toConstantVal_1166_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(v_name_1167_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_);
v___y_1168_ = _res.v0;
v___y_1169_ = _res.v1;
}
lean_dec(v___y_1168_);
v___x_1170_ = lean_st_ref_take(v_a_1140_);
v_env_1171_ = lean_ctor_get(v___x_1170_, 0);
v_nextMacroScope_1172_ = lean_ctor_get(v___x_1170_, 1);
v_ngen_1173_ = lean_ctor_get(v___x_1170_, 2);
v_auxDeclNGen_1174_ = lean_ctor_get(v___x_1170_, 3);
v_traceState_1175_ = lean_ctor_get(v___x_1170_, 4);
v_recordedDeps_1176_ = lean_ctor_get(v___x_1170_, 6);
v_messages_1177_ = lean_ctor_get(v___x_1170_, 7);
v_infoState_1178_ = lean_ctor_get(v___x_1170_, 8);
v_snapshotTasks_1179_ = lean_ctor_get(v___x_1170_, 9);
v_isSharedCheck_1240_ = !lean_is_exclusive(v___x_1170_);
if (v_isSharedCheck_1240_ == 0)
{
lean_object* v_unused_1241_; 
v_unused_1241_ = lean_ctor_get(v___x_1170_, 5);
lean_dec(v_unused_1241_);
v___x_1181_ = v___x_1170_;
v_isShared_1182_ = v_isSharedCheck_1240_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_snapshotTasks_1179_);
lean_inc(v_infoState_1178_);
lean_inc(v_messages_1177_);
lean_inc(v_recordedDeps_1176_);
lean_inc(v_traceState_1175_);
lean_inc(v_auxDeclNGen_1174_);
lean_inc(v_ngen_1173_);
lean_inc(v_nextMacroScope_1172_);
lean_inc(v_env_1171_);
lean_dec(v___x_1170_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1240_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1186_; 
lean_inc(v_name_1167_);
v___x_1183_ = l_Lean_markAuxRecursor(v_env_1171_, v_name_1167_);
v___x_1184_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1);
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 5, v___x_1184_);
lean_ctor_set(v___x_1181_, 0, v___x_1183_);
v___x_1186_ = v___x_1181_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v___x_1183_);
lean_ctor_set(v_reuseFailAlloc_1239_, 1, v_nextMacroScope_1172_);
lean_ctor_set(v_reuseFailAlloc_1239_, 2, v_ngen_1173_);
lean_ctor_set(v_reuseFailAlloc_1239_, 3, v_auxDeclNGen_1174_);
lean_ctor_set(v_reuseFailAlloc_1239_, 4, v_traceState_1175_);
lean_ctor_set(v_reuseFailAlloc_1239_, 5, v___x_1184_);
lean_ctor_set(v_reuseFailAlloc_1239_, 6, v_recordedDeps_1176_);
lean_ctor_set(v_reuseFailAlloc_1239_, 7, v_messages_1177_);
lean_ctor_set(v_reuseFailAlloc_1239_, 8, v_infoState_1178_);
lean_ctor_set(v_reuseFailAlloc_1239_, 9, v_snapshotTasks_1179_);
v___x_1186_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v_mctx_1189_; lean_object* v_zetaDeltaFVarIds_1190_; lean_object* v_postponed_1191_; lean_object* v_diag_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1237_; 
v___x_1187_ = lean_st_ref_put(v_a_1140_, v___x_1186_);
v___x_1188_ = lean_st_ref_take(v_a_1138_);
v_mctx_1189_ = lean_ctor_get(v___x_1188_, 0);
v_zetaDeltaFVarIds_1190_ = lean_ctor_get(v___x_1188_, 2);
v_postponed_1191_ = lean_ctor_get(v___x_1188_, 3);
v_diag_1192_ = lean_ctor_get(v___x_1188_, 4);
v_isSharedCheck_1237_ = !lean_is_exclusive(v___x_1188_);
if (v_isSharedCheck_1237_ == 0)
{
lean_object* v_unused_1238_; 
v_unused_1238_ = lean_ctor_get(v___x_1188_, 1);
lean_dec(v_unused_1238_);
v___x_1194_ = v___x_1188_;
v_isShared_1195_ = v_isSharedCheck_1237_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_diag_1192_);
lean_inc(v_postponed_1191_);
lean_inc(v_zetaDeltaFVarIds_1190_);
lean_inc(v_mctx_1189_);
lean_dec(v___x_1188_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1237_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___x_1196_; lean_object* v___x_1198_; 
v___x_1196_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6);
if (v_isShared_1195_ == 0)
{
lean_ctor_set(v___x_1194_, 1, v___x_1196_);
v___x_1198_ = v___x_1194_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_mctx_1189_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v___x_1196_);
lean_ctor_set(v_reuseFailAlloc_1236_, 2, v_zetaDeltaFVarIds_1190_);
lean_ctor_set(v_reuseFailAlloc_1236_, 3, v_postponed_1191_);
lean_ctor_set(v_reuseFailAlloc_1236_, 4, v_diag_1192_);
v___x_1198_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v_env_1201_; lean_object* v_nextMacroScope_1202_; lean_object* v_ngen_1203_; lean_object* v_auxDeclNGen_1204_; lean_object* v_traceState_1205_; lean_object* v_recordedDeps_1206_; lean_object* v_messages_1207_; lean_object* v_infoState_1208_; lean_object* v_snapshotTasks_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1234_; 
v___x_1199_ = lean_st_ref_put(v_a_1138_, v___x_1198_);
v___x_1200_ = lean_st_ref_take(v_a_1140_);
v_env_1201_ = lean_ctor_get(v___x_1200_, 0);
v_nextMacroScope_1202_ = lean_ctor_get(v___x_1200_, 1);
v_ngen_1203_ = lean_ctor_get(v___x_1200_, 2);
v_auxDeclNGen_1204_ = lean_ctor_get(v___x_1200_, 3);
v_traceState_1205_ = lean_ctor_get(v___x_1200_, 4);
v_recordedDeps_1206_ = lean_ctor_get(v___x_1200_, 6);
v_messages_1207_ = lean_ctor_get(v___x_1200_, 7);
v_infoState_1208_ = lean_ctor_get(v___x_1200_, 8);
v_snapshotTasks_1209_ = lean_ctor_get(v___x_1200_, 9);
v_isSharedCheck_1234_ = !lean_is_exclusive(v___x_1200_);
if (v_isSharedCheck_1234_ == 0)
{
lean_object* v_unused_1235_; 
v_unused_1235_ = lean_ctor_get(v___x_1200_, 5);
lean_dec(v_unused_1235_);
v___x_1211_ = v___x_1200_;
v_isShared_1212_ = v_isSharedCheck_1234_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_snapshotTasks_1209_);
lean_inc(v_infoState_1208_);
lean_inc(v_messages_1207_);
lean_inc(v_recordedDeps_1206_);
lean_inc(v_traceState_1205_);
lean_inc(v_auxDeclNGen_1204_);
lean_inc(v_ngen_1203_);
lean_inc(v_nextMacroScope_1202_);
lean_inc(v_env_1201_);
lean_dec(v___x_1200_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1234_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1213_; lean_object* v___x_1215_; 
v___x_1213_ = l_Lean_addProtected(v_env_1201_, v_name_1167_);
if (v_isShared_1212_ == 0)
{
lean_ctor_set(v___x_1211_, 5, v___x_1184_);
lean_ctor_set(v___x_1211_, 0, v___x_1213_);
v___x_1215_ = v___x_1211_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v___x_1213_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v_nextMacroScope_1202_);
lean_ctor_set(v_reuseFailAlloc_1233_, 2, v_ngen_1203_);
lean_ctor_set(v_reuseFailAlloc_1233_, 3, v_auxDeclNGen_1204_);
lean_ctor_set(v_reuseFailAlloc_1233_, 4, v_traceState_1205_);
lean_ctor_set(v_reuseFailAlloc_1233_, 5, v___x_1184_);
lean_ctor_set(v_reuseFailAlloc_1233_, 6, v_recordedDeps_1206_);
lean_ctor_set(v_reuseFailAlloc_1233_, 7, v_messages_1207_);
lean_ctor_set(v_reuseFailAlloc_1233_, 8, v_infoState_1208_);
lean_ctor_set(v_reuseFailAlloc_1233_, 9, v_snapshotTasks_1209_);
v___x_1215_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v_mctx_1218_; lean_object* v_zetaDeltaFVarIds_1219_; lean_object* v_postponed_1220_; lean_object* v_diag_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1231_; 
v___x_1216_ = lean_st_ref_put(v_a_1140_, v___x_1215_);
v___x_1217_ = lean_st_ref_take(v_a_1138_);
v_mctx_1218_ = lean_ctor_get(v___x_1217_, 0);
v_zetaDeltaFVarIds_1219_ = lean_ctor_get(v___x_1217_, 2);
v_postponed_1220_ = lean_ctor_get(v___x_1217_, 3);
v_diag_1221_ = lean_ctor_get(v___x_1217_, 4);
v_isSharedCheck_1231_ = !lean_is_exclusive(v___x_1217_);
if (v_isSharedCheck_1231_ == 0)
{
lean_object* v_unused_1232_; 
v_unused_1232_ = lean_ctor_get(v___x_1217_, 1);
lean_dec(v_unused_1232_);
v___x_1223_ = v___x_1217_;
v_isShared_1224_ = v_isSharedCheck_1231_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_diag_1221_);
lean_inc(v_postponed_1220_);
lean_inc(v_zetaDeltaFVarIds_1219_);
lean_inc(v_mctx_1218_);
lean_dec(v___x_1217_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1231_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1225_; lean_object* v___x_1227_; 
v___x_1225_ = lean_box(0);
if (v_isShared_1224_ == 0)
{
lean_ctor_set(v___x_1223_, 1, v___x_1196_);
v___x_1227_ = v___x_1223_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1230_; 
v_reuseFailAlloc_1230_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1230_, 0, v_mctx_1218_);
lean_ctor_set(v_reuseFailAlloc_1230_, 1, v___x_1196_);
lean_ctor_set(v_reuseFailAlloc_1230_, 2, v_zetaDeltaFVarIds_1219_);
lean_ctor_set(v_reuseFailAlloc_1230_, 3, v_postponed_1220_);
lean_ctor_set(v_reuseFailAlloc_1230_, 4, v_diag_1221_);
v___x_1227_ = v_reuseFailAlloc_1230_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
lean_object* v___x_1228_; uint8_t v_tag_1229_; 
v___x_1228_ = lean_st_ref_put(v_a_1138_, v___x_1227_);
v_tag_1229_ = 0;
struct lean_results_1 _res = {v___x_1225_, v_tag_1229_};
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
else
{
lean_dec(v___y_1160_);
struct lean_results_1 _res = {v___y_1164_, v___y_1165_};
return _res;
}
}
}
else
{
uint8_t v_tag_1243_; 
lean_del_object(v___x_1147_);
v_tag_1243_ = 1;
struct lean_results_1 _res = {v___y_1160_, v_tag_1243_};
return _res;
}
}
else
{
lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; 
lean_dec(v___x_1155_);
lean_dec_ref(v_type_1153_);
lean_dec(v_levelParams_1152_);
lean_dec(v_numMinors_1151_);
lean_dec(v_numMotives_1150_);
lean_del_object(v___x_1147_);
lean_dec(v_belowName_1136_);
lean_dec(v_nParams_1135_);
v___x_1244_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1);
v___x_1245_ = l_Lean_MessageData_ofName(v_recName_1134_);
v___x_1246_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1246_, 0, v___x_1244_);
lean_ctor_set(v___x_1246_, 1, v___x_1245_);
v___x_1247_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3);
v___x_1248_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1248_, 0, v___x_1246_);
lean_ctor_set(v___x_1248_, 1, v___x_1247_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_1248_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_);
}
}
}
else
{
lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; 
lean_dec(v___y_1143_);
lean_dec(v_belowName_1136_);
lean_dec(v_nParams_1135_);
v___x_1252_ = l_Lean_MessageData_ofName(v_recName_1134_);
v___x_1253_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__5, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__5_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__5);
v___x_1254_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1254_, 0, v___x_1252_);
lean_ctor_set(v___x_1254_, 1, v___x_1253_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_1254_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_);
}
}
else
{
uint8_t v_tag_1257_; 
lean_dec(v_belowName_1136_);
lean_dec(v_nParams_1135_);
lean_dec(v_recName_1134_);
v_tag_1257_ = 1;
struct lean_results_1 _res = {v___y_1143_, v_tag_1257_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___boxed(lean_object* v_recName_1258_, lean_object* v_nParams_1259_, lean_object* v_belowName_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_){
_start:
{
lean_object* v_res_1266_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v_recName_1258_, v_nParams_1259_, v_belowName_1260_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_);
v_res_1266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1266_, 0, _res.v0);
}
lean_dec(v_a_1264_);
lean_dec_ref(v_a_1263_);
lean_dec(v_a_1262_);
lean_dec_ref(v_a_1261_);
return v_res_1266_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6(lean_object* v_00_u03b1_1267_, lean_object* v_msg_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v_msg_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___boxed(lean_object* v_00_u03b1_1276_, lean_object* v_msg_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v_res_1283_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6(v_00_u03b1_1276_, v_msg_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_);
v_res_1283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1283_, 0, _res.v0);
}
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11(lean_object* v_00_u03b2_1284_){
_start:
{
lean_object* v___x_1285_; 
v___x_1285_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2);
return v___x_1285_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8___redArg(){
_start:
{
lean_object* v___x_1287_; 
v___x_1287_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2);
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8___redArg___boxed(lean_object* v___dummy_1288_){
_start:
{
lean_object* v_res_1289_; 
v_res_1289_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8___redArg();
return v_res_1289_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8(lean_object* v_00_u03b2_1290_){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2);
return v___x_1291_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0(lean_object* v_00_u03b1_1292_, lean_object* v_constName_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg(v_constName_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1301_, lean_object* v_constName_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
lean_object* v_res_1308_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0(v_00_u03b1_1301_, v_constName_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_);
v_res_1308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1308_, 0, _res.v0);
}
lean_dec(v___y_1306_);
lean_dec_ref(v___y_1305_);
lean_dec(v___y_1304_);
lean_dec_ref(v___y_1303_);
return v_res_1308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9(lean_object* v_declName_1309_, uint8_t v_s_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg(v_declName_1309_, v_s_1310_, v___y_1312_, v___y_1314_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___boxed(lean_object* v_declName_1318_, lean_object* v_s_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_){
_start:
{
uint8_t v_s_boxed_1325_; lean_object* v_res_1326_; 
v_s_boxed_1325_ = lean_unbox(v_s_1319_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9(v_declName_1318_, v_s_boxed_1325_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_);
v_res_1326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1326_, 0, _res.v0);
}
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
return v_res_1326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_1327_, lean_object* v_ref_1328_, lean_object* v_constName_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg(v_ref_1328_, v_constName_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_1337_, lean_object* v_ref_1338_, lean_object* v_constName_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_){
_start:
{
lean_object* v_res_1345_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4(v_00_u03b1_1337_, v_ref_1338_, v_constName_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
v_res_1345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1345_, 0, _res.v0);
}
lean_dec(v___y_1343_);
lean_dec_ref(v___y_1342_);
lean_dec(v___y_1341_);
lean_dec_ref(v___y_1340_);
lean_dec(v_ref_1338_);
return v_res_1345_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13(lean_object* v_00_u03b1_1346_, lean_object* v_ref_1347_, lean_object* v_msg_1348_, lean_object* v_declHint_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg(v_ref_1347_, v_msg_1348_, v_declHint_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___boxed(lean_object* v_00_u03b1_1357_, lean_object* v_ref_1358_, lean_object* v_msg_1359_, lean_object* v_declHint_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v_res_1366_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13(v_00_u03b1_1357_, v_ref_1358_, v_msg_1359_, v_declHint_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
v_res_1366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1366_, 0, _res.v0);
}
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
lean_dec(v_ref_1358_);
return v_res_1366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16(lean_object* v_msg_1367_, lean_object* v_declHint_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg(v_msg_1367_, v_declHint_1368_, v___y_1372_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___boxed(lean_object* v_msg_1376_, lean_object* v_declHint_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
lean_object* v_res_1383_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16(v_msg_1376_, v_declHint_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_);
v_res_1383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1383_, 0, _res.v0);
}
lean_dec(v___y_1381_);
lean_dec_ref(v___y_1380_);
lean_dec(v___y_1379_);
lean_dec_ref(v___y_1378_);
return v_res_1383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16(lean_object* v_00_u03b1_1384_, lean_object* v_ref_1385_, lean_object* v_msg_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg(v_ref_1385_, v_msg_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___boxed(lean_object* v_00_u03b1_1394_, lean_object* v_ref_1395_, lean_object* v_msg_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_){
_start:
{
lean_object* v_res_1402_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16(v_00_u03b1_1394_, v_ref_1395_, v_msg_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
v_res_1402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1402_, 0, _res.v0);
}
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
lean_dec(v_ref_1395_);
return v_res_1402_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
v___x_1403_ = lean_unsigned_to_nat(32u);
v___x_1404_ = lean_mk_empty_array_with_capacity(v___x_1403_);
v___x_1405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1404_);
return v___x_1405_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1(void){
_start:
{
size_t v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1406_ = ((size_t)5ULL);
v___x_1407_ = lean_unsigned_to_nat(0u);
v___x_1408_ = lean_unsigned_to_nat(32u);
v___x_1409_ = lean_mk_empty_array_with_capacity(v___x_1408_);
v___x_1410_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0);
v___x_1411_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1411_, 0, v___x_1410_);
lean_ctor_set(v___x_1411_, 1, v___x_1409_);
lean_ctor_set(v___x_1411_, 2, v___x_1407_);
lean_ctor_set(v___x_1411_, 3, v___x_1407_);
lean_ctor_set_usize(v___x_1411_, 4, v___x_1406_);
return v___x_1411_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(lean_object* v___y_1412_){
_start:
{
lean_object* v___x_1414_; lean_object* v_traceState_1415_; lean_object* v_traces_1416_; lean_object* v___x_1417_; lean_object* v_traceState_1418_; lean_object* v_env_1419_; lean_object* v_nextMacroScope_1420_; lean_object* v_ngen_1421_; lean_object* v_auxDeclNGen_1422_; lean_object* v_cache_1423_; lean_object* v_recordedDeps_1424_; lean_object* v_messages_1425_; lean_object* v_infoState_1426_; lean_object* v_snapshotTasks_1427_; lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1446_; 
v___x_1414_ = lean_st_ref_get(v___y_1412_);
v_traceState_1415_ = lean_ctor_get(v___x_1414_, 4);
lean_inc_ref(v_traceState_1415_);
lean_dec(v___x_1414_);
v_traces_1416_ = lean_ctor_get(v_traceState_1415_, 0);
lean_inc_ref(v_traces_1416_);
lean_dec_ref(v_traceState_1415_);
v___x_1417_ = lean_st_ref_take(v___y_1412_);
v_traceState_1418_ = lean_ctor_get(v___x_1417_, 4);
v_env_1419_ = lean_ctor_get(v___x_1417_, 0);
v_nextMacroScope_1420_ = lean_ctor_get(v___x_1417_, 1);
v_ngen_1421_ = lean_ctor_get(v___x_1417_, 2);
v_auxDeclNGen_1422_ = lean_ctor_get(v___x_1417_, 3);
v_cache_1423_ = lean_ctor_get(v___x_1417_, 5);
v_recordedDeps_1424_ = lean_ctor_get(v___x_1417_, 6);
v_messages_1425_ = lean_ctor_get(v___x_1417_, 7);
v_infoState_1426_ = lean_ctor_get(v___x_1417_, 8);
v_snapshotTasks_1427_ = lean_ctor_get(v___x_1417_, 9);
v_isSharedCheck_1446_ = !lean_is_exclusive(v___x_1417_);
if (v_isSharedCheck_1446_ == 0)
{
v___x_1429_ = v___x_1417_;
v_isShared_1430_ = v_isSharedCheck_1446_;
goto v_resetjp_1428_;
}
else
{
lean_inc(v_snapshotTasks_1427_);
lean_inc(v_infoState_1426_);
lean_inc(v_messages_1425_);
lean_inc(v_recordedDeps_1424_);
lean_inc(v_cache_1423_);
lean_inc(v_traceState_1418_);
lean_inc(v_auxDeclNGen_1422_);
lean_inc(v_ngen_1421_);
lean_inc(v_nextMacroScope_1420_);
lean_inc(v_env_1419_);
lean_dec(v___x_1417_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1446_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
uint64_t v_tid_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1444_; 
v_tid_1431_ = lean_ctor_get_uint64(v_traceState_1418_, sizeof(void*)*1);
v_isSharedCheck_1444_ = !lean_is_exclusive(v_traceState_1418_);
if (v_isSharedCheck_1444_ == 0)
{
lean_object* v_unused_1445_; 
v_unused_1445_ = lean_ctor_get(v_traceState_1418_, 0);
lean_dec(v_unused_1445_);
v___x_1433_ = v_traceState_1418_;
v_isShared_1434_ = v_isSharedCheck_1444_;
goto v_resetjp_1432_;
}
else
{
lean_dec(v_traceState_1418_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1444_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v___x_1435_; lean_object* v___x_1437_; 
v___x_1435_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1);
if (v_isShared_1434_ == 0)
{
lean_ctor_set(v___x_1433_, 0, v___x_1435_);
v___x_1437_ = v___x_1433_;
goto v_reusejp_1436_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v___x_1435_);
lean_ctor_set_uint64(v_reuseFailAlloc_1443_, sizeof(void*)*1, v_tid_1431_);
v___x_1437_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1436_;
}
v_reusejp_1436_:
{
lean_object* v___x_1439_; 
if (v_isShared_1430_ == 0)
{
lean_ctor_set(v___x_1429_, 4, v___x_1437_);
v___x_1439_ = v___x_1429_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v_env_1419_);
lean_ctor_set(v_reuseFailAlloc_1442_, 1, v_nextMacroScope_1420_);
lean_ctor_set(v_reuseFailAlloc_1442_, 2, v_ngen_1421_);
lean_ctor_set(v_reuseFailAlloc_1442_, 3, v_auxDeclNGen_1422_);
lean_ctor_set(v_reuseFailAlloc_1442_, 4, v___x_1437_);
lean_ctor_set(v_reuseFailAlloc_1442_, 5, v_cache_1423_);
lean_ctor_set(v_reuseFailAlloc_1442_, 6, v_recordedDeps_1424_);
lean_ctor_set(v_reuseFailAlloc_1442_, 7, v_messages_1425_);
lean_ctor_set(v_reuseFailAlloc_1442_, 8, v_infoState_1426_);
lean_ctor_set(v_reuseFailAlloc_1442_, 9, v_snapshotTasks_1427_);
v___x_1439_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
lean_object* v___x_1440_; uint8_t v_tag_1441_; 
v___x_1440_ = lean_st_ref_put(v___y_1412_, v___x_1439_);
v_tag_1441_ = 0;
struct lean_results_1 _res = {v_traces_1416_, v_tag_1441_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___boxed(lean_object* v___y_1447_, lean_object* v___y_1448_){
_start:
{
lean_object* v_res_1449_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(v___y_1447_);
v_res_1449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1449_, 0, _res.v0);
}
lean_dec(v___y_1447_);
return v_res_1449_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2(lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(v___y_1453_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___boxed(lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v_res_1462_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2(v___y_1457_, v___y_1458_, v___y_1459_, v___y_1460_);
v_res_1462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1462_, 0, _res.v0);
}
lean_dec(v___y_1460_);
lean_dec_ref(v___y_1459_);
lean_dec(v___y_1458_);
lean_dec_ref(v___y_1457_);
return v_res_1462_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_mkBelow_spec__3(lean_object* v_opts_1463_, lean_object* v_opt_1464_){
_start:
{
lean_object* v_name_1465_; lean_object* v_defValue_1466_; lean_object* v_map_1467_; lean_object* v___x_1468_; 
v_name_1465_ = lean_ctor_get(v_opt_1464_, 0);
v_defValue_1466_ = lean_ctor_get(v_opt_1464_, 1);
v_map_1467_ = lean_ctor_get(v_opts_1463_, 0);
v___x_1468_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1467_, v_name_1465_);
if (!lean_is_scalar(v___x_1468_))
{
lean_object* v_val_1470_; 
v_val_1470_ = lean_ctor_get(v___x_1468_, 0);
lean_inc(v_val_1470_);
lean_dec_ref_known(v___x_1468_, 1);
if (lean_obj_tag(v_val_1470_) == 1)
{
uint8_t v_v_1471_; 
v_v_1471_ = lean_ctor_get_uint8(v_val_1470_, 0);
lean_dec_ref_known(v_val_1470_, 0);
return v_v_1471_;
}
else
{
uint8_t v___x_1472_; 
lean_dec(v_val_1470_);
v___x_1472_ = lean_unbox(v_defValue_1466_);
return v___x_1472_;
}
}
else
{
uint8_t v___x_1469_; 
v___x_1469_ = lean_unbox(v_defValue_1466_);
return v___x_1469_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_mkBelow_spec__3___boxed(lean_object* v_opts_1473_, lean_object* v_opt_1474_){
_start:
{
uint8_t v_res_1475_; lean_object* v_r_1476_; 
v_res_1475_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_opts_1473_, v_opt_1474_);
lean_dec_ref(v_opt_1474_);
lean_dec_ref(v_opts_1473_);
v_r_1476_ = lean_box(v_res_1475_);
return v_r_1476_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkBelow___lam__0(lean_object* v_indName_1477_, lean_object* v_x_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_){
_start:
{
lean_object* v___x_1484_; uint8_t v_tag_1485_; 
v___x_1484_ = l_Lean_MessageData_ofName(v_indName_1477_);
v_tag_1485_ = 0;
struct lean_results_1 _res = {v___x_1484_, v_tag_1485_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkBelow___lam__0___boxed(lean_object* v_indName_1486_, lean_object* v_x_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
lean_object* v_res_1493_; 
{
struct lean_results_1 _res = l_Lean_mkBelow___lam__0(v_indName_1486_, v_x_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_);
v_res_1493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1493_, 0, _res.v0);
}
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1488_);
lean_dec_ref(v_x_1487_);
return v_res_1493_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(lean_object* v_upperBound_1494_, lean_object* v___x_1495_, lean_object* v___x_1496_, lean_object* v___x_1497_, lean_object* v_a_1498_, lean_object* v_b_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
uint8_t v___x_1505_; 
v___x_1505_ = lean_nat_dec_lt(v_a_1498_, v_upperBound_1494_);
if (v___x_1505_ == 0)
{
uint8_t v_tag_1506_; 
lean_dec(v_a_1498_);
lean_dec(v___x_1497_);
lean_dec(v___x_1496_);
lean_dec(v___x_1495_);
v_tag_1506_ = 0;
struct lean_results_1 _res = {v_b_1499_, v_tag_1506_};
return _res;
}
else
{
lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___y_1512_; uint8_t v___y_1513_; 
v___x_1507_ = lean_box(0);
v___x_1508_ = lean_unsigned_to_nat(1u);
v___x_1509_ = lean_nat_add(v_a_1498_, v___x_1508_);
lean_dec(v_a_1498_);
lean_inc_n(v___x_1509_, 2);
lean_inc(v___x_1495_);
v___x_1510_ = lean_name_append_index_after(v___x_1495_, v___x_1509_);
lean_inc(v___x_1496_);
v___x_1511_ = lean_name_append_index_after(v___x_1496_, v___x_1509_);
lean_inc(v___x_1497_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v___x_1510_, v___x_1497_, v___x_1511_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_);
v___y_1512_ = _res.v0;
v___y_1513_ = _res.v1;
}
if (v___y_1513_ == 0)
{
lean_dec(v___y_1512_);
v_a_1498_ = v___x_1509_;
v_b_1499_ = v___x_1507_;
goto _start;
}
else
{
lean_dec(v___x_1509_);
lean_dec(v___x_1497_);
lean_dec(v___x_1496_);
lean_dec(v___x_1495_);
struct lean_results_1 _res = {v___y_1512_, v___y_1513_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg___boxed(lean_object* v_upperBound_1516_, lean_object* v___x_1517_, lean_object* v___x_1518_, lean_object* v___x_1519_, lean_object* v_a_1520_, lean_object* v_b_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
lean_object* v_res_1527_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_upperBound_1516_, v___x_1517_, v___x_1518_, v___x_1519_, v_a_1520_, v_b_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_);
v_res_1527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1527_, 0, _res.v0);
}
lean_dec(v___y_1525_);
lean_dec_ref(v___y_1524_);
lean_dec(v___y_1523_);
lean_dec_ref(v___y_1522_);
lean_dec(v_upperBound_1516_);
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7(lean_object* v_opts_1528_, lean_object* v_opt_1529_){
_start:
{
lean_object* v_name_1530_; lean_object* v_defValue_1531_; lean_object* v_map_1532_; lean_object* v___x_1533_; 
v_name_1530_ = lean_ctor_get(v_opt_1529_, 0);
v_defValue_1531_ = lean_ctor_get(v_opt_1529_, 1);
v_map_1532_ = lean_ctor_get(v_opts_1528_, 0);
v___x_1533_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1532_, v_name_1530_);
if (!lean_is_scalar(v___x_1533_))
{
lean_object* v_val_1534_; 
v_val_1534_ = lean_ctor_get(v___x_1533_, 0);
lean_inc(v_val_1534_);
lean_dec_ref_known(v___x_1533_, 1);
if (lean_obj_tag(v_val_1534_) == 3)
{
lean_object* v_v_1535_; 
v_v_1535_ = lean_ctor_get(v_val_1534_, 0);
lean_inc(v_v_1535_);
lean_dec_ref_known(v_val_1534_, 1);
return v_v_1535_;
}
else
{
lean_dec(v_val_1534_);
lean_inc(v_defValue_1531_);
return v_defValue_1531_;
}
}
else
{
lean_inc(v_defValue_1531_);
return v_defValue_1531_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7___boxed(lean_object* v_opts_1536_, lean_object* v_opt_1537_){
_start:
{
lean_object* v_res_1538_; 
v_res_1538_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7(v_opts_1536_, v_opt_1537_);
lean_dec_ref(v_opt_1537_);
lean_dec_ref(v_opts_1536_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5(size_t v_sz_1539_, size_t v_i_1540_, lean_object* v_bs_1541_){
_start:
{
uint8_t v___x_1542_; 
v___x_1542_ = lean_usize_dec_lt(v_i_1540_, v_sz_1539_);
if (v___x_1542_ == 0)
{
return v_bs_1541_;
}
else
{
lean_object* v_v_1543_; lean_object* v_msg_1544_; lean_object* v___x_1545_; lean_object* v_bs_x27_1546_; size_t v___x_1547_; size_t v___x_1548_; lean_object* v___x_1549_; 
v_v_1543_ = lean_array_uget_borrowed(v_bs_1541_, v_i_1540_);
v_msg_1544_ = lean_ctor_get(v_v_1543_, 1);
lean_inc_ref(v_msg_1544_);
v___x_1545_ = lean_unsigned_to_nat(0u);
v_bs_x27_1546_ = lean_array_uset(v_bs_1541_, v_i_1540_, v___x_1545_);
v___x_1547_ = ((size_t)1ULL);
v___x_1548_ = lean_usize_add(v_i_1540_, v___x_1547_);
v___x_1549_ = lean_array_uset(v_bs_x27_1546_, v_i_1540_, v_msg_1544_);
v_i_1540_ = v___x_1548_;
v_bs_1541_ = v___x_1549_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5___boxed(lean_object* v_sz_1551_, lean_object* v_i_1552_, lean_object* v_bs_1553_){
_start:
{
size_t v_sz_boxed_1554_; size_t v_i_boxed_1555_; lean_object* v_res_1556_; 
v_sz_boxed_1554_ = lean_unbox_usize(v_sz_1551_);
lean_dec(v_sz_1551_);
v_i_boxed_1555_ = lean_unbox_usize(v_i_1552_);
lean_dec(v_i_1552_);
v_res_1556_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5(v_sz_boxed_1554_, v_i_boxed_1555_, v_bs_1553_);
return v_res_1556_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4(lean_object* v_oldTraces_1557_, lean_object* v_data_1558_, lean_object* v_ref_1559_, lean_object* v_msg_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_){
_start:
{
lean_object* v_toCold_1566_; lean_object* v_currRecDepth_1567_; lean_object* v_ref_1568_; uint16_t v_optionFlags_1569_; uint8_t v_suppressElabErrors_1570_; uint8_t v_checkDeprecated_1571_; uint8_t v_isRecordingDeps_1572_; lean_object* v_ref_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v_traceState_1576_; lean_object* v_traces_1577_; lean_object* v___x_1578_; size_t v_sz_1579_; size_t v___x_1580_; lean_object* v___x_1581_; lean_object* v_msg_1582_; lean_object* v___y_1583_; uint8_t v___y_1584_; lean_object* v___x_1585_; lean_object* v_traceState_1586_; lean_object* v_env_1587_; lean_object* v_nextMacroScope_1588_; lean_object* v_ngen_1589_; lean_object* v_auxDeclNGen_1590_; lean_object* v_cache_1591_; lean_object* v_recordedDeps_1592_; lean_object* v_messages_1593_; lean_object* v_infoState_1594_; lean_object* v_snapshotTasks_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1616_; 
v_toCold_1566_ = lean_ctor_get(v___y_1563_, 0);
v_currRecDepth_1567_ = lean_ctor_get(v___y_1563_, 1);
v_ref_1568_ = lean_ctor_get(v___y_1563_, 2);
v_optionFlags_1569_ = lean_ctor_get_uint16(v___y_1563_, sizeof(void*)*3);
v_suppressElabErrors_1570_ = lean_ctor_get_uint8(v___y_1563_, sizeof(void*)*3 + 2);
v_checkDeprecated_1571_ = lean_ctor_get_uint8(v___y_1563_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1572_ = lean_ctor_get_uint8(v___y_1563_, sizeof(void*)*3 + 4);
v_ref_1573_ = l_Lean_replaceRef(v_ref_1559_, v_ref_1568_);
lean_inc(v_currRecDepth_1567_);
lean_inc_ref(v_toCold_1566_);
v___x_1574_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1574_, 0, v_toCold_1566_);
lean_ctor_set(v___x_1574_, 1, v_currRecDepth_1567_);
lean_ctor_set(v___x_1574_, 2, v_ref_1573_);
lean_ctor_set_uint16(v___x_1574_, sizeof(void*)*3, v_optionFlags_1569_);
lean_ctor_set_uint8(v___x_1574_, sizeof(void*)*3 + 2, v_suppressElabErrors_1570_);
lean_ctor_set_uint8(v___x_1574_, sizeof(void*)*3 + 3, v_checkDeprecated_1571_);
lean_ctor_set_uint8(v___x_1574_, sizeof(void*)*3 + 4, v_isRecordingDeps_1572_);
v___x_1575_ = lean_st_ref_get(v___y_1564_);
v_traceState_1576_ = lean_ctor_get(v___x_1575_, 4);
lean_inc_ref(v_traceState_1576_);
lean_dec(v___x_1575_);
v_traces_1577_ = lean_ctor_get(v_traceState_1576_, 0);
lean_inc_ref(v_traces_1577_);
lean_dec_ref(v_traceState_1576_);
v___x_1578_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1577_);
lean_dec_ref(v_traces_1577_);
v_sz_1579_ = lean_array_size(v___x_1578_);
v___x_1580_ = ((size_t)0ULL);
v___x_1581_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5(v_sz_1579_, v___x_1580_, v___x_1578_);
v_msg_1582_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1582_, 0, v_data_1558_);
lean_ctor_set(v_msg_1582_, 1, v_msg_1560_);
lean_ctor_set(v_msg_1582_, 2, v___x_1581_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7(v_msg_1582_, v___y_1561_, v___y_1562_, v___x_1574_, v___y_1564_);
v___y_1583_ = _res.v0;
v___y_1584_ = _res.v1;
}
lean_dec_ref_known(v___x_1574_, 3);
v___x_1585_ = lean_st_ref_take(v___y_1564_);
v_traceState_1586_ = lean_ctor_get(v___x_1585_, 4);
v_env_1587_ = lean_ctor_get(v___x_1585_, 0);
v_nextMacroScope_1588_ = lean_ctor_get(v___x_1585_, 1);
v_ngen_1589_ = lean_ctor_get(v___x_1585_, 2);
v_auxDeclNGen_1590_ = lean_ctor_get(v___x_1585_, 3);
v_cache_1591_ = lean_ctor_get(v___x_1585_, 5);
v_recordedDeps_1592_ = lean_ctor_get(v___x_1585_, 6);
v_messages_1593_ = lean_ctor_get(v___x_1585_, 7);
v_infoState_1594_ = lean_ctor_get(v___x_1585_, 8);
v_snapshotTasks_1595_ = lean_ctor_get(v___x_1585_, 9);
v_isSharedCheck_1616_ = !lean_is_exclusive(v___x_1585_);
if (v_isSharedCheck_1616_ == 0)
{
v___x_1597_ = v___x_1585_;
v_isShared_1598_ = v_isSharedCheck_1616_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_snapshotTasks_1595_);
lean_inc(v_infoState_1594_);
lean_inc(v_messages_1593_);
lean_inc(v_recordedDeps_1592_);
lean_inc(v_cache_1591_);
lean_inc(v_traceState_1586_);
lean_inc(v_auxDeclNGen_1590_);
lean_inc(v_ngen_1589_);
lean_inc(v_nextMacroScope_1588_);
lean_inc(v_env_1587_);
lean_dec(v___x_1585_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1616_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
uint64_t v_tid_1599_; lean_object* v___x_1601_; uint8_t v_isShared_1602_; uint8_t v_isSharedCheck_1614_; 
v_tid_1599_ = lean_ctor_get_uint64(v_traceState_1586_, sizeof(void*)*1);
v_isSharedCheck_1614_ = !lean_is_exclusive(v_traceState_1586_);
if (v_isSharedCheck_1614_ == 0)
{
lean_object* v_unused_1615_; 
v_unused_1615_ = lean_ctor_get(v_traceState_1586_, 0);
lean_dec(v_unused_1615_);
v___x_1601_ = v_traceState_1586_;
v_isShared_1602_ = v_isSharedCheck_1614_;
goto v_resetjp_1600_;
}
else
{
lean_dec(v_traceState_1586_);
v___x_1601_ = lean_box(0);
v_isShared_1602_ = v_isSharedCheck_1614_;
goto v_resetjp_1600_;
}
v_resetjp_1600_:
{
lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1607_; 
v___x_1603_ = lean_box(0);
v___x_1604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1604_, 0, v_ref_1559_);
lean_ctor_set(v___x_1604_, 1, v___y_1583_);
v___x_1605_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1557_, v___x_1604_);
if (v_isShared_1602_ == 0)
{
lean_ctor_set(v___x_1601_, 0, v___x_1605_);
v___x_1607_ = v___x_1601_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1613_; 
v_reuseFailAlloc_1613_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1613_, 0, v___x_1605_);
lean_ctor_set_uint64(v_reuseFailAlloc_1613_, sizeof(void*)*1, v_tid_1599_);
v___x_1607_ = v_reuseFailAlloc_1613_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
lean_object* v___x_1609_; 
if (v_isShared_1598_ == 0)
{
lean_ctor_set(v___x_1597_, 4, v___x_1607_);
v___x_1609_ = v___x_1597_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v_env_1587_);
lean_ctor_set(v_reuseFailAlloc_1612_, 1, v_nextMacroScope_1588_);
lean_ctor_set(v_reuseFailAlloc_1612_, 2, v_ngen_1589_);
lean_ctor_set(v_reuseFailAlloc_1612_, 3, v_auxDeclNGen_1590_);
lean_ctor_set(v_reuseFailAlloc_1612_, 4, v___x_1607_);
lean_ctor_set(v_reuseFailAlloc_1612_, 5, v_cache_1591_);
lean_ctor_set(v_reuseFailAlloc_1612_, 6, v_recordedDeps_1592_);
lean_ctor_set(v_reuseFailAlloc_1612_, 7, v_messages_1593_);
lean_ctor_set(v_reuseFailAlloc_1612_, 8, v_infoState_1594_);
lean_ctor_set(v_reuseFailAlloc_1612_, 9, v_snapshotTasks_1595_);
v___x_1609_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
lean_object* v___x_1610_; uint8_t v_tag_1611_; 
v___x_1610_ = lean_st_ref_put(v___y_1564_, v___x_1609_);
v_tag_1611_ = 0;
struct lean_results_1 _res = {v___x_1603_, v_tag_1611_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4___boxed(lean_object* v_oldTraces_1617_, lean_object* v_data_1618_, lean_object* v_ref_1619_, lean_object* v_msg_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_){
_start:
{
lean_object* v_res_1626_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4(v_oldTraces_1617_, v_data_1618_, v_ref_1619_, v_msg_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_);
v_res_1626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1626_, 0, _res.v0);
}
lean_dec(v___y_1624_);
lean_dec_ref(v___y_1623_);
lean_dec(v___y_1622_);
lean_dec_ref(v___y_1621_);
return v_res_1626_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(lean_object* v_x_1627_){
_start:
{
if (lean_ptr_tag(v_x_1627_) == 0)
{
lean_object* v_a_1629_; uint8_t v_tag_1630_; 
v_a_1629_ = lean_ctor_get(v_x_1627_, 0);
v_tag_1630_ = 1;
lean_inc(v_a_1629_);
struct lean_results_1 _res = {v_a_1629_, v_tag_1630_};
return _res;
}
else
{
lean_object* v_a_1631_; uint8_t v_tag_1632_; 
v_a_1631_ = lean_ctor_get(v_x_1627_, 0);
v_tag_1632_ = 0;
lean_inc(v_a_1631_);
struct lean_results_1 _res = {v_a_1631_, v_tag_1632_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg___boxed(lean_object* v_x_1633_, lean_object* v___y_1634_){
_start:
{
lean_object* v_res_1635_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(v_x_1633_);
v_res_1635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1635_, 0, _res.v0);
}
lean_dec_ref(v_x_1633_);
return v_res_1635_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6(lean_object* v_e_1636_){
_start:
{
if (lean_ptr_tag(v_e_1636_) == 0)
{
uint8_t v___x_1637_; 
v___x_1637_ = 2;
return v___x_1637_;
}
else
{
uint8_t v___x_1638_; 
v___x_1638_ = 0;
return v___x_1638_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6___boxed(lean_object* v_e_1639_){
_start:
{
uint8_t v_res_1640_; lean_object* v_r_1641_; 
v_res_1640_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6(v_e_1639_);
lean_dec_ref(v_e_1639_);
v_r_1641_ = lean_box(v_res_1640_);
return v_r_1641_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1643_; lean_object* v___x_1644_; 
v___x_1643_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__0));
v___x_1644_ = l_Lean_stringToMessageData(v___x_1643_);
return v___x_1644_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(lean_object* v_cls_1645_, uint8_t v_collapsed_1646_, lean_object* v_tag_1647_, lean_object* v_opts_1648_, uint8_t v_clsEnabled_1649_, lean_object* v_oldTraces_1650_, lean_object* v_msg_1651_, lean_object* v_resStartStop_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_){
_start:
{
lean_object* v_fst_1658_; lean_object* v_snd_1659_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v_data_1663_; lean_object* v_fst_1668_; lean_object* v_snd_1669_; lean_object* v___x_1670_; uint8_t v___x_1671_; lean_object* v___y_1673_; lean_object* v_a_1674_; uint8_t v___y_1689_; double v___y_1722_; 
v_fst_1658_ = lean_ctor_get(v_resStartStop_1652_, 0);
lean_inc(v_fst_1658_);
v_snd_1659_ = lean_ctor_get(v_resStartStop_1652_, 1);
lean_inc(v_snd_1659_);
lean_dec_ref(v_resStartStop_1652_);
v_fst_1668_ = lean_ctor_get(v_snd_1659_, 0);
lean_inc(v_fst_1668_);
v_snd_1669_ = lean_ctor_get(v_snd_1659_, 1);
lean_inc(v_snd_1669_);
lean_dec(v_snd_1659_);
v___x_1670_ = l_Lean_trace_profiler;
v___x_1671_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_opts_1648_, v___x_1670_);
if (v___x_1671_ == 0)
{
v___y_1689_ = v___x_1671_;
goto v___jp_1688_;
}
else
{
lean_object* v___x_1727_; uint8_t v___x_1728_; 
v___x_1727_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1728_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_opts_1648_, v___x_1727_);
if (v___x_1728_ == 0)
{
lean_object* v___x_1729_; lean_object* v___x_1730_; double v___x_1731_; double v___x_1732_; double v___x_1733_; 
v___x_1729_ = l_Lean_trace_profiler_threshold;
v___x_1730_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7(v_opts_1648_, v___x_1729_);
v___x_1731_ = lean_float_of_nat(v___x_1730_);
lean_dec(v___x_1730_);
v___x_1732_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1733_ = lean_float_div(v___x_1731_, v___x_1732_);
v___y_1722_ = v___x_1733_;
goto v___jp_1721_;
}
else
{
lean_object* v___x_1734_; lean_object* v___x_1735_; double v___x_1736_; 
v___x_1734_ = l_Lean_trace_profiler_threshold;
v___x_1735_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7(v_opts_1648_, v___x_1734_);
v___x_1736_ = lean_float_of_nat(v___x_1735_);
lean_dec(v___x_1735_);
v___y_1722_ = v___x_1736_;
goto v___jp_1721_;
}
}
v___jp_1660_:
{
lean_object* v___y_1664_; uint8_t v___y_1665_; 
lean_inc(v___y_1662_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4(v_oldTraces_1650_, v_data_1663_, v___y_1662_, v___y_1661_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_);
v___y_1664_ = _res.v0;
v___y_1665_ = _res.v1;
}
if (v___y_1665_ == 0)
{
lean_object* v___y_1666_; uint8_t v___y_1667_; 
lean_dec(v___y_1664_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(v_fst_1658_);
v___y_1666_ = _res.v0;
v___y_1667_ = _res.v1;
}
lean_dec(v_fst_1658_);
struct lean_results_1 _res = {v___y_1666_, v___y_1667_};
return _res;
}
else
{
lean_dec(v_fst_1658_);
struct lean_results_1 _res = {v___y_1664_, v___y_1665_};
return _res;
}
}
v___jp_1672_:
{
uint8_t v_result_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; double v___x_1678_; lean_object* v_data_1679_; 
v_result_1675_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6(v_fst_1658_);
v___x_1676_ = lean_box(v_result_1675_);
v___x_1677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1676_);
v___x_1678_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1647_);
lean_inc_ref(v___x_1677_);
lean_inc(v_cls_1645_);
v_data_1679_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1679_, 0, v_cls_1645_);
lean_ctor_set(v_data_1679_, 1, v___x_1677_);
lean_ctor_set(v_data_1679_, 2, v_tag_1647_);
lean_ctor_set_float(v_data_1679_, sizeof(void*)*3, v___x_1678_);
lean_ctor_set_float(v_data_1679_, sizeof(void*)*3 + 8, v___x_1678_);
lean_ctor_set_uint8(v_data_1679_, sizeof(void*)*3 + 16, v_collapsed_1646_);
if (v___x_1671_ == 0)
{
lean_dec_ref_known(v___x_1677_, 1);
lean_dec(v_snd_1669_);
lean_dec(v_fst_1668_);
lean_dec_ref(v_tag_1647_);
lean_dec(v_cls_1645_);
v___y_1661_ = v_a_1674_;
v___y_1662_ = v___y_1673_;
v_data_1663_ = v_data_1679_;
goto v___jp_1660_;
}
else
{
lean_object* v_data_1680_; double v___x_1681_; double v___x_1682_; 
lean_dec_ref_known(v_data_1679_, 3);
v_data_1680_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1680_, 0, v_cls_1645_);
lean_ctor_set(v_data_1680_, 1, v___x_1677_);
lean_ctor_set(v_data_1680_, 2, v_tag_1647_);
v___x_1681_ = lean_unbox_float(v_fst_1668_);
lean_dec(v_fst_1668_);
lean_ctor_set_float(v_data_1680_, sizeof(void*)*3, v___x_1681_);
v___x_1682_ = lean_unbox_float(v_snd_1669_);
lean_dec(v_snd_1669_);
lean_ctor_set_float(v_data_1680_, sizeof(void*)*3 + 8, v___x_1682_);
lean_ctor_set_uint8(v_data_1680_, sizeof(void*)*3 + 16, v_collapsed_1646_);
v___y_1661_ = v_a_1674_;
v___y_1662_ = v___y_1673_;
v_data_1663_ = v_data_1680_;
goto v___jp_1660_;
}
}
v___jp_1683_:
{
lean_object* v_ref_1684_; lean_object* v___x_1685_; 
v_ref_1684_ = lean_ctor_get(v___y_1655_, 2);
lean_inc(v___y_1656_);
lean_inc_ref(v___y_1655_);
lean_inc(v___y_1654_);
lean_inc_ref(v___y_1653_);
lean_inc(v_fst_1658_);
v___x_1685_ = lean_apply_6(v_msg_1651_, v_fst_1658_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_, lean_box(0));
if (lean_ptr_tag(v___x_1685_) == 0)
{
lean_object* v_a_1686_; 
v_a_1686_ = lean_ctor_get(v___x_1685_, 0);
lean_inc(v_a_1686_);
lean_dec_ref_known(v___x_1685_, 1);
v___y_1673_ = v_ref_1684_;
v_a_1674_ = v_a_1686_;
goto v___jp_1672_;
}
else
{
lean_object* v___x_1687_; 
lean_dec_ref_known(v___x_1685_, 1);
v___x_1687_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1);
v___y_1673_ = v_ref_1684_;
v_a_1674_ = v___x_1687_;
goto v___jp_1672_;
}
}
v___jp_1688_:
{
if (v_clsEnabled_1649_ == 0)
{
if (v___y_1689_ == 0)
{
lean_object* v___x_1690_; lean_object* v_traceState_1691_; lean_object* v_env_1692_; lean_object* v_nextMacroScope_1693_; lean_object* v_ngen_1694_; lean_object* v_auxDeclNGen_1695_; lean_object* v_cache_1696_; lean_object* v_recordedDeps_1697_; lean_object* v_messages_1698_; lean_object* v_infoState_1699_; lean_object* v_snapshotTasks_1700_; lean_object* v___x_1702_; uint8_t v_isShared_1703_; uint8_t v_isSharedCheck_1720_; 
lean_dec(v_snd_1669_);
lean_dec(v_fst_1668_);
lean_dec_ref(v_msg_1651_);
lean_dec_ref(v_tag_1647_);
lean_dec(v_cls_1645_);
v___x_1690_ = lean_st_ref_take(v___y_1656_);
v_traceState_1691_ = lean_ctor_get(v___x_1690_, 4);
v_env_1692_ = lean_ctor_get(v___x_1690_, 0);
v_nextMacroScope_1693_ = lean_ctor_get(v___x_1690_, 1);
v_ngen_1694_ = lean_ctor_get(v___x_1690_, 2);
v_auxDeclNGen_1695_ = lean_ctor_get(v___x_1690_, 3);
v_cache_1696_ = lean_ctor_get(v___x_1690_, 5);
v_recordedDeps_1697_ = lean_ctor_get(v___x_1690_, 6);
v_messages_1698_ = lean_ctor_get(v___x_1690_, 7);
v_infoState_1699_ = lean_ctor_get(v___x_1690_, 8);
v_snapshotTasks_1700_ = lean_ctor_get(v___x_1690_, 9);
v_isSharedCheck_1720_ = !lean_is_exclusive(v___x_1690_);
if (v_isSharedCheck_1720_ == 0)
{
v___x_1702_ = v___x_1690_;
v_isShared_1703_ = v_isSharedCheck_1720_;
goto v_resetjp_1701_;
}
else
{
lean_inc(v_snapshotTasks_1700_);
lean_inc(v_infoState_1699_);
lean_inc(v_messages_1698_);
lean_inc(v_recordedDeps_1697_);
lean_inc(v_cache_1696_);
lean_inc(v_traceState_1691_);
lean_inc(v_auxDeclNGen_1695_);
lean_inc(v_ngen_1694_);
lean_inc(v_nextMacroScope_1693_);
lean_inc(v_env_1692_);
lean_dec(v___x_1690_);
v___x_1702_ = lean_box(0);
v_isShared_1703_ = v_isSharedCheck_1720_;
goto v_resetjp_1701_;
}
v_resetjp_1701_:
{
uint64_t v_tid_1704_; lean_object* v_traces_1705_; lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1719_; 
v_tid_1704_ = lean_ctor_get_uint64(v_traceState_1691_, sizeof(void*)*1);
v_traces_1705_ = lean_ctor_get(v_traceState_1691_, 0);
v_isSharedCheck_1719_ = !lean_is_exclusive(v_traceState_1691_);
if (v_isSharedCheck_1719_ == 0)
{
v___x_1707_ = v_traceState_1691_;
v_isShared_1708_ = v_isSharedCheck_1719_;
goto v_resetjp_1706_;
}
else
{
lean_inc(v_traces_1705_);
lean_dec(v_traceState_1691_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1719_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1709_; lean_object* v___x_1711_; 
v___x_1709_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1650_, v_traces_1705_);
lean_dec_ref(v_traces_1705_);
if (v_isShared_1708_ == 0)
{
lean_ctor_set(v___x_1707_, 0, v___x_1709_);
v___x_1711_ = v___x_1707_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v___x_1709_);
lean_ctor_set_uint64(v_reuseFailAlloc_1718_, sizeof(void*)*1, v_tid_1704_);
v___x_1711_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
lean_object* v___x_1713_; 
if (v_isShared_1703_ == 0)
{
lean_ctor_set(v___x_1702_, 4, v___x_1711_);
v___x_1713_ = v___x_1702_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v_env_1692_);
lean_ctor_set(v_reuseFailAlloc_1717_, 1, v_nextMacroScope_1693_);
lean_ctor_set(v_reuseFailAlloc_1717_, 2, v_ngen_1694_);
lean_ctor_set(v_reuseFailAlloc_1717_, 3, v_auxDeclNGen_1695_);
lean_ctor_set(v_reuseFailAlloc_1717_, 4, v___x_1711_);
lean_ctor_set(v_reuseFailAlloc_1717_, 5, v_cache_1696_);
lean_ctor_set(v_reuseFailAlloc_1717_, 6, v_recordedDeps_1697_);
lean_ctor_set(v_reuseFailAlloc_1717_, 7, v_messages_1698_);
lean_ctor_set(v_reuseFailAlloc_1717_, 8, v_infoState_1699_);
lean_ctor_set(v_reuseFailAlloc_1717_, 9, v_snapshotTasks_1700_);
v___x_1713_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
lean_object* v___x_1714_; lean_object* v___y_1715_; uint8_t v___y_1716_; 
v___x_1714_ = lean_st_ref_put(v___y_1656_, v___x_1713_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(v_fst_1658_);
v___y_1715_ = _res.v0;
v___y_1716_ = _res.v1;
}
lean_dec(v_fst_1658_);
struct lean_results_1 _res = {v___y_1715_, v___y_1716_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1683_;
}
}
else
{
goto v___jp_1683_;
}
}
v___jp_1721_:
{
double v___x_1723_; double v___x_1724_; double v___x_1725_; uint8_t v___x_1726_; 
v___x_1723_ = lean_unbox_float(v_snd_1669_);
v___x_1724_ = lean_unbox_float(v_fst_1668_);
v___x_1725_ = lean_float_sub(v___x_1723_, v___x_1724_);
v___x_1726_ = lean_float_decLt(v___y_1722_, v___x_1725_);
v___y_1689_ = v___x_1726_;
goto v___jp_1688_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___boxed(lean_object* v_cls_1737_, lean_object* v_collapsed_1738_, lean_object* v_tag_1739_, lean_object* v_opts_1740_, lean_object* v_clsEnabled_1741_, lean_object* v_oldTraces_1742_, lean_object* v_msg_1743_, lean_object* v_resStartStop_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
uint8_t v_collapsed_boxed_1750_; uint8_t v_clsEnabled_boxed_1751_; lean_object* v_res_1752_; 
v_collapsed_boxed_1750_ = lean_unbox(v_collapsed_1738_);
v_clsEnabled_boxed_1751_ = lean_unbox(v_clsEnabled_1741_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(v_cls_1737_, v_collapsed_boxed_1750_, v_tag_1739_, v_opts_1740_, v_clsEnabled_boxed_1751_, v_oldTraces_1742_, v_msg_1743_, v_resStartStop_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_);
v_res_1752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1752_, 0, _res.v0);
}
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
lean_dec_ref(v_opts_1740_);
return v_res_1752_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(lean_object* v_declName_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_){
_start:
{
lean_object* v___y_1759_; uint8_t v___y_1760_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_declName_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
v___y_1759_ = _res.v0;
v___y_1760_ = _res.v1;
}
if (v___y_1760_ == 0)
{
if (lean_obj_tag(v___y_1759_) == 5)
{
lean_object* v_val_1761_; uint8_t v_hasLargeElim_1762_; uint8_t v_tag_1763_; lean_object* v___x_1764_; 
v_val_1761_ = lean_ctor_get(v___y_1759_, 0);
lean_inc_ref(v_val_1761_);
lean_dec_ref_known(v___y_1759_, 1);
v_hasLargeElim_1762_ = lean_ctor_get_uint8(v_val_1761_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_1761_);
v_tag_1763_ = 0;
v___x_1764_ = lean_box(v_hasLargeElim_1762_);
struct lean_results_1 _res = {v___x_1764_, v_tag_1763_};
return _res;
}
else
{
uint8_t v___x_1765_; uint8_t v_tag_1766_; lean_object* v___x_1767_; 
lean_dec(v___y_1759_);
v___x_1765_ = 0;
v_tag_1766_ = 0;
v___x_1767_ = lean_box(v___x_1765_);
struct lean_results_1 _res = {v___x_1767_, v_tag_1766_};
return _res;
}
}
else
{
uint8_t v_tag_1768_; 
v_tag_1768_ = 1;
struct lean_results_1 _res = {v___y_1759_, v_tag_1768_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0___boxed(lean_object* v_declName_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_){
_start:
{
lean_object* v_res_1775_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_declName_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_);
v_res_1775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1775_, 0, _res.v0);
}
lean_dec(v___y_1773_);
lean_dec_ref(v___y_1772_);
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
return v_res_1775_;
}
}
static lean_object* _init_l_Lean_mkBelow___closed__6(void){
_start:
{
lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1785_ = ((lean_object*)(l_Lean_mkBelow___closed__2));
v___x_1786_ = ((lean_object*)(l_Lean_mkBelow___closed__5));
v___x_1787_ = l_Lean_Name_append(v___x_1786_, v___x_1785_);
return v___x_1787_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkBelow(lean_object* v_indName_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_){
_start:
{
lean_object* v_toCold_1794_; lean_object* v_options_1795_; lean_object* v_inheritedTraceOptions_1796_; uint8_t v_hasTrace_1797_; lean_object* v___x_1798_; 
v_toCold_1794_ = lean_ctor_get(v_a_1791_, 0);
v_options_1795_ = lean_ctor_get(v_toCold_1794_, 2);
v_inheritedTraceOptions_1796_ = lean_ctor_get(v_toCold_1794_, 11);
v_hasTrace_1797_ = lean_ctor_get_uint8(v_options_1795_, sizeof(void*)*1);
v___x_1798_ = lean_box(0);
if (v_hasTrace_1797_ == 0)
{
lean_object* v___y_1799_; uint8_t v___y_1800_; 
lean_inc(v_indName_1788_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1799_ = _res.v0;
v___y_1800_ = _res.v1;
}
if (v___y_1800_ == 0)
{
if (lean_obj_tag(v___y_1799_) == 5)
{
lean_object* v_val_1801_; uint8_t v_isRec_1802_; 
v_val_1801_ = lean_ctor_get(v___y_1799_, 0);
lean_inc_ref(v_val_1801_);
lean_dec_ref_known(v___y_1799_, 1);
v_isRec_1802_ = lean_ctor_get_uint8(v_val_1801_, sizeof(void*)*6);
if (v_isRec_1802_ == 0)
{
lean_object* v___x_1803_; uint8_t v_tag_1804_; 
lean_dec_ref(v_val_1801_);
lean_dec(v_indName_1788_);
v___x_1803_ = lean_box(0);
v_tag_1804_ = 0;
struct lean_results_1 _res = {v___x_1803_, v_tag_1804_};
return _res;
}
else
{
lean_object* v_toConstantVal_1805_; lean_object* v_numParams_1806_; lean_object* v_all_1807_; lean_object* v_numNested_1808_; lean_object* v_type_1809_; lean_object* v___y_1810_; uint8_t v___y_1811_; 
v_toConstantVal_1805_ = lean_ctor_get(v_val_1801_, 0);
lean_inc_ref(v_toConstantVal_1805_);
v_numParams_1806_ = lean_ctor_get(v_val_1801_, 1);
lean_inc(v_numParams_1806_);
v_all_1807_ = lean_ctor_get(v_val_1801_, 3);
lean_inc(v_all_1807_);
v_numNested_1808_ = lean_ctor_get(v_val_1801_, 5);
lean_inc(v_numNested_1808_);
lean_dec_ref(v_val_1801_);
v_type_1809_ = lean_ctor_get(v_toConstantVal_1805_, 2);
lean_inc_ref(v_type_1809_);
lean_dec_ref(v_toConstantVal_1805_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_1809_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1810_ = _res.v0;
v___y_1811_ = _res.v1;
}
if (v___y_1811_ == 0)
{
uint8_t v___x_1812_; 
v___x_1812_ = lean_unbox(v___y_1810_);
lean_dec(v___y_1810_);
if (v___x_1812_ == 0)
{
lean_object* v___y_1813_; uint8_t v___y_1814_; 
lean_inc(v_indName_1788_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1813_ = _res.v0;
v___y_1814_ = _res.v1;
}
if (v___y_1814_ == 0)
{
uint8_t v___x_1815_; 
v___x_1815_ = lean_unbox(v___y_1813_);
lean_dec(v___y_1813_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1816_; uint8_t v_tag_1817_; 
lean_dec(v_numNested_1808_);
lean_dec(v_all_1807_);
lean_dec(v_numParams_1806_);
lean_dec(v_indName_1788_);
v___x_1816_ = lean_box(0);
v_tag_1817_ = 0;
struct lean_results_1 _res = {v___x_1816_, v_tag_1817_};
return _res;
}
else
{
lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___y_1820_; uint8_t v___y_1821_; 
lean_inc_n(v_indName_1788_, 2);
v___x_1818_ = l_Lean_mkRecName(v_indName_1788_);
v___x_1819_ = l_Lean_mkBelowName(v_indName_1788_);
lean_inc(v___x_1819_);
lean_inc(v_numParams_1806_);
lean_inc(v___x_1818_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v___x_1818_, v_numParams_1806_, v___x_1819_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1820_ = _res.v0;
v___y_1821_ = _res.v1;
}
if (v___y_1821_ == 0)
{
lean_object* v___x_1822_; lean_object* v___x_1823_; uint8_t v___x_1824_; 
lean_dec(v___y_1820_);
v___x_1822_ = lean_unsigned_to_nat(0u);
v___x_1823_ = l_List_get_x21Internal___redArg(v___x_1798_, v_all_1807_, v___x_1822_);
lean_dec(v_all_1807_);
v___x_1824_ = lean_name_eq(v___x_1823_, v_indName_1788_);
lean_dec(v_indName_1788_);
lean_dec(v___x_1823_);
if (v___x_1824_ == 0)
{
lean_object* v___x_1825_; uint8_t v_tag_1826_; 
lean_dec(v___x_1819_);
lean_dec(v___x_1818_);
lean_dec(v_numNested_1808_);
lean_dec(v_numParams_1806_);
v___x_1825_ = lean_box(0);
v_tag_1826_ = 0;
struct lean_results_1 _res = {v___x_1825_, v_tag_1826_};
return _res;
}
else
{
lean_object* v___x_1827_; lean_object* v___y_1828_; uint8_t v___y_1829_; 
v___x_1827_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_numNested_1808_, v___x_1818_, v___x_1819_, v_numParams_1806_, v___x_1822_, v___x_1827_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1828_ = _res.v0;
v___y_1829_ = _res.v1;
}
lean_dec(v_numNested_1808_);
if (v___y_1829_ == 0)
{
uint8_t v_tag_1830_; 
lean_dec(v___y_1828_);
v_tag_1830_ = 0;
struct lean_results_1 _res = {v___x_1827_, v_tag_1830_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1828_, v___y_1829_};
return _res;
}
}
}
else
{
lean_dec(v___x_1819_);
lean_dec(v___x_1818_);
lean_dec(v_numNested_1808_);
lean_dec(v_all_1807_);
lean_dec(v_numParams_1806_);
lean_dec(v_indName_1788_);
struct lean_results_1 _res = {v___y_1820_, v___y_1821_};
return _res;
}
}
}
else
{
uint8_t v_tag_1831_; 
lean_dec(v_numNested_1808_);
lean_dec(v_all_1807_);
lean_dec(v_numParams_1806_);
lean_dec(v_indName_1788_);
v_tag_1831_ = 1;
struct lean_results_1 _res = {v___y_1813_, v_tag_1831_};
return _res;
}
}
else
{
lean_object* v___x_1832_; uint8_t v_tag_1833_; 
lean_dec(v_numNested_1808_);
lean_dec(v_all_1807_);
lean_dec(v_numParams_1806_);
lean_dec(v_indName_1788_);
v___x_1832_ = lean_box(0);
v_tag_1833_ = 0;
struct lean_results_1 _res = {v___x_1832_, v_tag_1833_};
return _res;
}
}
else
{
uint8_t v_tag_1834_; 
lean_dec(v_numNested_1808_);
lean_dec(v_all_1807_);
lean_dec(v_numParams_1806_);
lean_dec(v_indName_1788_);
v_tag_1834_ = 1;
struct lean_results_1 _res = {v___y_1810_, v_tag_1834_};
return _res;
}
}
}
else
{
lean_object* v___x_1835_; uint8_t v_tag_1836_; 
lean_dec(v___y_1799_);
lean_dec(v_indName_1788_);
v___x_1835_ = lean_box(0);
v_tag_1836_ = 0;
struct lean_results_1 _res = {v___x_1835_, v_tag_1836_};
return _res;
}
}
else
{
uint8_t v_tag_1837_; 
lean_dec(v_indName_1788_);
v_tag_1837_ = 1;
struct lean_results_1 _res = {v___y_1799_, v_tag_1837_};
return _res;
}
}
else
{
lean_object* v___f_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; uint8_t v___x_1842_; lean_object* v___y_1844_; lean_object* v___y_1845_; lean_object* v_a_1846_; lean_object* v___y_1860_; lean_object* v___y_1861_; lean_object* v_a_1862_; lean_object* v___y_1865_; lean_object* v___y_1866_; lean_object* v_a_1867_; lean_object* v___y_1870_; lean_object* v___y_1871_; lean_object* v_a_1872_; lean_object* v___y_1883_; lean_object* v___y_1884_; lean_object* v_a_1885_; lean_object* v___y_1888_; lean_object* v___y_1889_; lean_object* v_a_1890_; 
lean_inc(v_indName_1788_);
v___f_1838_ = lean_alloc_closure((void*)(l_Lean_mkBelow___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1838_, 0, v_indName_1788_);
v___x_1839_ = ((lean_object*)(l_Lean_mkBelow___closed__2));
v___x_1840_ = ((lean_object*)(l_Lean_mkBelow___closed__3));
v___x_1841_ = lean_obj_once(&l_Lean_mkBelow___closed__6, &l_Lean_mkBelow___closed__6_once, _init_l_Lean_mkBelow___closed__6);
v___x_1842_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1796_, v_options_1795_, v___x_1841_);
if (v___x_1842_ == 0)
{
lean_object* v___x_1959_; uint8_t v___x_1960_; 
v___x_1959_ = l_Lean_trace_profiler;
v___x_1960_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_options_1795_, v___x_1959_);
if (v___x_1960_ == 0)
{
lean_object* v___y_1961_; uint8_t v___y_1962_; 
lean_dec_ref(v___f_1838_);
lean_inc(v_indName_1788_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1961_ = _res.v0;
v___y_1962_ = _res.v1;
}
if (v___y_1962_ == 0)
{
if (lean_obj_tag(v___y_1961_) == 5)
{
lean_object* v_val_1963_; uint8_t v_isRec_1964_; 
v_val_1963_ = lean_ctor_get(v___y_1961_, 0);
lean_inc_ref(v_val_1963_);
lean_dec_ref_known(v___y_1961_, 1);
v_isRec_1964_ = lean_ctor_get_uint8(v_val_1963_, sizeof(void*)*6);
if (v_isRec_1964_ == 0)
{
lean_object* v___x_1965_; uint8_t v_tag_1966_; 
lean_dec_ref(v_val_1963_);
lean_dec(v_indName_1788_);
v___x_1965_ = lean_box(0);
v_tag_1966_ = 0;
struct lean_results_1 _res = {v___x_1965_, v_tag_1966_};
return _res;
}
else
{
lean_object* v_toConstantVal_1967_; lean_object* v_numParams_1968_; lean_object* v_all_1969_; lean_object* v_numNested_1970_; lean_object* v_type_1971_; lean_object* v___y_1972_; uint8_t v___y_1973_; 
v_toConstantVal_1967_ = lean_ctor_get(v_val_1963_, 0);
lean_inc_ref(v_toConstantVal_1967_);
v_numParams_1968_ = lean_ctor_get(v_val_1963_, 1);
lean_inc(v_numParams_1968_);
v_all_1969_ = lean_ctor_get(v_val_1963_, 3);
lean_inc(v_all_1969_);
v_numNested_1970_ = lean_ctor_get(v_val_1963_, 5);
lean_inc(v_numNested_1970_);
lean_dec_ref(v_val_1963_);
v_type_1971_ = lean_ctor_get(v_toConstantVal_1967_, 2);
lean_inc_ref(v_type_1971_);
lean_dec_ref(v_toConstantVal_1967_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_1971_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1972_ = _res.v0;
v___y_1973_ = _res.v1;
}
if (v___y_1973_ == 0)
{
uint8_t v___x_1974_; 
v___x_1974_ = lean_unbox(v___y_1972_);
lean_dec(v___y_1972_);
if (v___x_1974_ == 0)
{
lean_object* v___y_1975_; uint8_t v___y_1976_; 
lean_inc(v_indName_1788_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1975_ = _res.v0;
v___y_1976_ = _res.v1;
}
if (v___y_1976_ == 0)
{
uint8_t v___x_1977_; 
v___x_1977_ = lean_unbox(v___y_1975_);
lean_dec(v___y_1975_);
if (v___x_1977_ == 0)
{
lean_object* v___x_1978_; uint8_t v_tag_1979_; 
lean_dec(v_numNested_1970_);
lean_dec(v_all_1969_);
lean_dec(v_numParams_1968_);
lean_dec(v_indName_1788_);
v___x_1978_ = lean_box(0);
v_tag_1979_ = 0;
struct lean_results_1 _res = {v___x_1978_, v_tag_1979_};
return _res;
}
else
{
lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___y_1982_; uint8_t v___y_1983_; 
lean_inc_n(v_indName_1788_, 2);
v___x_1980_ = l_Lean_mkRecName(v_indName_1788_);
v___x_1981_ = l_Lean_mkBelowName(v_indName_1788_);
lean_inc(v___x_1981_);
lean_inc(v_numParams_1968_);
lean_inc(v___x_1980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v___x_1980_, v_numParams_1968_, v___x_1981_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1982_ = _res.v0;
v___y_1983_ = _res.v1;
}
if (v___y_1983_ == 0)
{
lean_object* v___x_1984_; lean_object* v___x_1985_; uint8_t v___x_1986_; 
lean_dec(v___y_1982_);
v___x_1984_ = lean_unsigned_to_nat(0u);
v___x_1985_ = l_List_get_x21Internal___redArg(v___x_1798_, v_all_1969_, v___x_1984_);
lean_dec(v_all_1969_);
v___x_1986_ = lean_name_eq(v___x_1985_, v_indName_1788_);
lean_dec(v_indName_1788_);
lean_dec(v___x_1985_);
if (v___x_1986_ == 0)
{
lean_object* v___x_1987_; uint8_t v_tag_1988_; 
lean_dec(v___x_1981_);
lean_dec(v___x_1980_);
lean_dec(v_numNested_1970_);
lean_dec(v_numParams_1968_);
v___x_1987_ = lean_box(0);
v_tag_1988_ = 0;
struct lean_results_1 _res = {v___x_1987_, v_tag_1988_};
return _res;
}
else
{
lean_object* v___x_1989_; lean_object* v___y_1990_; uint8_t v___y_1991_; 
v___x_1989_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_numNested_1970_, v___x_1980_, v___x_1981_, v_numParams_1968_, v___x_1984_, v___x_1989_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
lean_dec(v_numNested_1970_);
if (v___y_1991_ == 0)
{
uint8_t v_tag_1992_; 
lean_dec(v___y_1990_);
v_tag_1992_ = 0;
struct lean_results_1 _res = {v___x_1989_, v_tag_1992_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1990_, v___y_1991_};
return _res;
}
}
}
else
{
lean_dec(v___x_1981_);
lean_dec(v___x_1980_);
lean_dec(v_numNested_1970_);
lean_dec(v_all_1969_);
lean_dec(v_numParams_1968_);
lean_dec(v_indName_1788_);
struct lean_results_1 _res = {v___y_1982_, v___y_1983_};
return _res;
}
}
}
else
{
uint8_t v_tag_1993_; 
lean_dec(v_numNested_1970_);
lean_dec(v_all_1969_);
lean_dec(v_numParams_1968_);
lean_dec(v_indName_1788_);
v_tag_1993_ = 1;
struct lean_results_1 _res = {v___y_1975_, v_tag_1993_};
return _res;
}
}
else
{
lean_object* v___x_1994_; uint8_t v_tag_1995_; 
lean_dec(v_numNested_1970_);
lean_dec(v_all_1969_);
lean_dec(v_numParams_1968_);
lean_dec(v_indName_1788_);
v___x_1994_ = lean_box(0);
v_tag_1995_ = 0;
struct lean_results_1 _res = {v___x_1994_, v_tag_1995_};
return _res;
}
}
else
{
uint8_t v_tag_1996_; 
lean_dec(v_numNested_1970_);
lean_dec(v_all_1969_);
lean_dec(v_numParams_1968_);
lean_dec(v_indName_1788_);
v_tag_1996_ = 1;
struct lean_results_1 _res = {v___y_1972_, v_tag_1996_};
return _res;
}
}
}
else
{
lean_object* v___x_1997_; uint8_t v_tag_1998_; 
lean_dec(v___y_1961_);
lean_dec(v_indName_1788_);
v___x_1997_ = lean_box(0);
v_tag_1998_ = 0;
struct lean_results_1 _res = {v___x_1997_, v_tag_1998_};
return _res;
}
}
else
{
uint8_t v_tag_1999_; 
lean_dec(v_indName_1788_);
v_tag_1999_ = 1;
struct lean_results_1 _res = {v___y_1961_, v_tag_1999_};
return _res;
}
}
else
{
goto v___jp_1892_;
}
}
else
{
goto v___jp_1892_;
}
v___jp_1843_:
{
lean_object* v___x_1847_; double v___x_1848_; double v___x_1849_; double v___x_1850_; double v___x_1851_; double v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; 
v___x_1847_ = lean_io_mono_nanos_now();
v___x_1848_ = lean_float_of_nat(v___y_1844_);
lean_dec(v___y_1844_);
v___x_1849_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1850_ = lean_float_div(v___x_1848_, v___x_1849_);
v___x_1851_ = lean_float_of_nat(v___x_1847_);
lean_dec(v___x_1847_);
v___x_1852_ = lean_float_div(v___x_1851_, v___x_1849_);
v___x_1853_ = lean_box_float(v___x_1850_);
v___x_1854_ = lean_box_float(v___x_1852_);
v___x_1855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1853_);
lean_ctor_set(v___x_1855_, 1, v___x_1854_);
v___x_1856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1856_, 0, v_a_1846_);
lean_ctor_set(v___x_1856_, 1, v___x_1855_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(v___x_1839_, v_hasTrace_1797_, v___x_1840_, v_options_1795_, v___x_1842_, v___y_1845_, v___f_1838_, v___x_1856_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
}
v___jp_1859_:
{
lean_object* v___x_1863_; 
v___x_1863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1863_, 0, v_a_1862_);
v___y_1844_ = v___y_1860_;
v___y_1845_ = v___y_1861_;
v_a_1846_ = v___x_1863_;
goto v___jp_1843_;
}
v___jp_1864_:
{
lean_object* v___x_1868_; 
v___x_1868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1868_, 0, v_a_1867_);
v___y_1844_ = v___y_1865_;
v___y_1845_ = v___y_1866_;
v_a_1846_ = v___x_1868_;
goto v___jp_1843_;
}
v___jp_1869_:
{
lean_object* v___x_1873_; double v___x_1874_; double v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; 
v___x_1873_ = lean_io_get_num_heartbeats();
v___x_1874_ = lean_float_of_nat(v___y_1870_);
lean_dec(v___y_1870_);
v___x_1875_ = lean_float_of_nat(v___x_1873_);
lean_dec(v___x_1873_);
v___x_1876_ = lean_box_float(v___x_1874_);
v___x_1877_ = lean_box_float(v___x_1875_);
v___x_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1876_);
lean_ctor_set(v___x_1878_, 1, v___x_1877_);
v___x_1879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1879_, 0, v_a_1872_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(v___x_1839_, v_hasTrace_1797_, v___x_1840_, v_options_1795_, v___x_1842_, v___y_1871_, v___f_1838_, v___x_1879_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
}
v___jp_1882_:
{
lean_object* v___x_1886_; 
v___x_1886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1886_, 0, v_a_1885_);
v___y_1870_ = v___y_1883_;
v___y_1871_ = v___y_1884_;
v_a_1872_ = v___x_1886_;
goto v___jp_1869_;
}
v___jp_1887_:
{
lean_object* v___x_1891_; 
v___x_1891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1891_, 0, v_a_1890_);
v___y_1870_ = v___y_1888_;
v___y_1871_ = v___y_1889_;
v_a_1872_ = v___x_1891_;
goto v___jp_1869_;
}
v___jp_1892_:
{
lean_object* v___y_1893_; uint8_t v___y_1894_; lean_object* v___x_1895_; uint8_t v___x_1896_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(v_a_1792_);
v___y_1893_ = _res.v0;
v___y_1894_ = _res.v1;
}
v___x_1895_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1896_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_options_1795_, v___x_1895_);
if (v___x_1896_ == 0)
{
lean_object* v___x_1897_; lean_object* v___y_1898_; uint8_t v___y_1899_; 
v___x_1897_ = lean_io_mono_nanos_now();
lean_inc(v_indName_1788_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1898_ = _res.v0;
v___y_1899_ = _res.v1;
}
if (v___y_1899_ == 0)
{
if (lean_obj_tag(v___y_1898_) == 5)
{
lean_object* v_val_1900_; uint8_t v_isRec_1901_; 
v_val_1900_ = lean_ctor_get(v___y_1898_, 0);
lean_inc_ref(v_val_1900_);
lean_dec_ref_known(v___y_1898_, 1);
v_isRec_1901_ = lean_ctor_get_uint8(v_val_1900_, sizeof(void*)*6);
if (v_isRec_1901_ == 0)
{
lean_object* v___x_1902_; 
lean_dec_ref(v_val_1900_);
lean_dec(v_indName_1788_);
v___x_1902_ = lean_box(0);
v___y_1860_ = v___x_1897_;
v___y_1861_ = v___y_1893_;
v_a_1862_ = v___x_1902_;
goto v___jp_1859_;
}
else
{
lean_object* v_toConstantVal_1903_; lean_object* v_numParams_1904_; lean_object* v_all_1905_; lean_object* v_numNested_1906_; lean_object* v_type_1907_; lean_object* v___y_1908_; uint8_t v___y_1909_; 
v_toConstantVal_1903_ = lean_ctor_get(v_val_1900_, 0);
lean_inc_ref(v_toConstantVal_1903_);
v_numParams_1904_ = lean_ctor_get(v_val_1900_, 1);
lean_inc(v_numParams_1904_);
v_all_1905_ = lean_ctor_get(v_val_1900_, 3);
lean_inc(v_all_1905_);
v_numNested_1906_ = lean_ctor_get(v_val_1900_, 5);
lean_inc(v_numNested_1906_);
lean_dec_ref(v_val_1900_);
v_type_1907_ = lean_ctor_get(v_toConstantVal_1903_, 2);
lean_inc_ref(v_type_1907_);
lean_dec_ref(v_toConstantVal_1903_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_1907_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1908_ = _res.v0;
v___y_1909_ = _res.v1;
}
if (v___y_1909_ == 0)
{
uint8_t v___x_1910_; 
v___x_1910_ = lean_unbox(v___y_1908_);
lean_dec(v___y_1908_);
if (v___x_1910_ == 0)
{
lean_object* v___y_1911_; uint8_t v___y_1912_; 
lean_inc(v_indName_1788_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1911_ = _res.v0;
v___y_1912_ = _res.v1;
}
if (v___y_1912_ == 0)
{
uint8_t v___x_1913_; 
v___x_1913_ = lean_unbox(v___y_1911_);
lean_dec(v___y_1911_);
if (v___x_1913_ == 0)
{
lean_object* v___x_1914_; 
lean_dec(v_numNested_1906_);
lean_dec(v_all_1905_);
lean_dec(v_numParams_1904_);
lean_dec(v_indName_1788_);
v___x_1914_ = lean_box(0);
v___y_1860_ = v___x_1897_;
v___y_1861_ = v___y_1893_;
v_a_1862_ = v___x_1914_;
goto v___jp_1859_;
}
else
{
lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___y_1917_; uint8_t v___y_1918_; 
lean_inc_n(v_indName_1788_, 2);
v___x_1915_ = l_Lean_mkRecName(v_indName_1788_);
v___x_1916_ = l_Lean_mkBelowName(v_indName_1788_);
lean_inc(v___x_1916_);
lean_inc(v_numParams_1904_);
lean_inc(v___x_1915_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v___x_1915_, v_numParams_1904_, v___x_1916_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1917_ = _res.v0;
v___y_1918_ = _res.v1;
}
if (v___y_1918_ == 0)
{
lean_object* v___x_1919_; lean_object* v___x_1920_; uint8_t v___x_1921_; 
lean_dec(v___y_1917_);
v___x_1919_ = lean_unsigned_to_nat(0u);
v___x_1920_ = l_List_get_x21Internal___redArg(v___x_1798_, v_all_1905_, v___x_1919_);
lean_dec(v_all_1905_);
v___x_1921_ = lean_name_eq(v___x_1920_, v_indName_1788_);
lean_dec(v_indName_1788_);
lean_dec(v___x_1920_);
if (v___x_1921_ == 0)
{
lean_object* v___x_1922_; 
lean_dec(v___x_1916_);
lean_dec(v___x_1915_);
lean_dec(v_numNested_1906_);
lean_dec(v_numParams_1904_);
v___x_1922_ = lean_box(0);
v___y_1860_ = v___x_1897_;
v___y_1861_ = v___y_1893_;
v_a_1862_ = v___x_1922_;
goto v___jp_1859_;
}
else
{
lean_object* v___x_1923_; lean_object* v___y_1924_; uint8_t v___y_1925_; 
v___x_1923_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_numNested_1906_, v___x_1915_, v___x_1916_, v_numParams_1904_, v___x_1919_, v___x_1923_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1924_ = _res.v0;
v___y_1925_ = _res.v1;
}
lean_dec(v_numNested_1906_);
if (v___y_1925_ == 0)
{
lean_dec(v___y_1924_);
v___y_1860_ = v___x_1897_;
v___y_1861_ = v___y_1893_;
v_a_1862_ = v___x_1923_;
goto v___jp_1859_;
}
else
{
v___y_1865_ = v___x_1897_;
v___y_1866_ = v___y_1893_;
v_a_1867_ = v___y_1924_;
goto v___jp_1864_;
}
}
}
else
{
lean_dec(v___x_1916_);
lean_dec(v___x_1915_);
lean_dec(v_numNested_1906_);
lean_dec(v_all_1905_);
lean_dec(v_numParams_1904_);
lean_dec(v_indName_1788_);
v___y_1865_ = v___x_1897_;
v___y_1866_ = v___y_1893_;
v_a_1867_ = v___y_1917_;
goto v___jp_1864_;
}
}
}
else
{
lean_dec(v_numNested_1906_);
lean_dec(v_all_1905_);
lean_dec(v_numParams_1904_);
lean_dec(v_indName_1788_);
v___y_1865_ = v___x_1897_;
v___y_1866_ = v___y_1893_;
v_a_1867_ = v___y_1911_;
goto v___jp_1864_;
}
}
else
{
lean_object* v___x_1926_; 
lean_dec(v_numNested_1906_);
lean_dec(v_all_1905_);
lean_dec(v_numParams_1904_);
lean_dec(v_indName_1788_);
v___x_1926_ = lean_box(0);
v___y_1860_ = v___x_1897_;
v___y_1861_ = v___y_1893_;
v_a_1862_ = v___x_1926_;
goto v___jp_1859_;
}
}
else
{
lean_dec(v_numNested_1906_);
lean_dec(v_all_1905_);
lean_dec(v_numParams_1904_);
lean_dec(v_indName_1788_);
v___y_1865_ = v___x_1897_;
v___y_1866_ = v___y_1893_;
v_a_1867_ = v___y_1908_;
goto v___jp_1864_;
}
}
}
else
{
lean_object* v___x_1927_; 
lean_dec(v___y_1898_);
lean_dec(v_indName_1788_);
v___x_1927_ = lean_box(0);
v___y_1860_ = v___x_1897_;
v___y_1861_ = v___y_1893_;
v_a_1862_ = v___x_1927_;
goto v___jp_1859_;
}
}
else
{
lean_dec(v_indName_1788_);
v___y_1865_ = v___x_1897_;
v___y_1866_ = v___y_1893_;
v_a_1867_ = v___y_1898_;
goto v___jp_1864_;
}
}
else
{
lean_object* v___x_1928_; lean_object* v___y_1929_; uint8_t v___y_1930_; 
v___x_1928_ = lean_io_get_num_heartbeats();
lean_inc(v_indName_1788_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1929_ = _res.v0;
v___y_1930_ = _res.v1;
}
if (v___y_1930_ == 0)
{
if (lean_obj_tag(v___y_1929_) == 5)
{
lean_object* v_val_1931_; uint8_t v_isRec_1932_; 
v_val_1931_ = lean_ctor_get(v___y_1929_, 0);
lean_inc_ref(v_val_1931_);
lean_dec_ref_known(v___y_1929_, 1);
v_isRec_1932_ = lean_ctor_get_uint8(v_val_1931_, sizeof(void*)*6);
if (v_isRec_1932_ == 0)
{
lean_object* v___x_1933_; 
lean_dec_ref(v_val_1931_);
lean_dec(v_indName_1788_);
v___x_1933_ = lean_box(0);
v___y_1883_ = v___x_1928_;
v___y_1884_ = v___y_1893_;
v_a_1885_ = v___x_1933_;
goto v___jp_1882_;
}
else
{
lean_object* v_toConstantVal_1934_; lean_object* v_numParams_1935_; lean_object* v_all_1936_; lean_object* v_numNested_1937_; lean_object* v_type_1938_; lean_object* v___y_1939_; uint8_t v___y_1940_; 
v_toConstantVal_1934_ = lean_ctor_get(v_val_1931_, 0);
lean_inc_ref(v_toConstantVal_1934_);
v_numParams_1935_ = lean_ctor_get(v_val_1931_, 1);
lean_inc(v_numParams_1935_);
v_all_1936_ = lean_ctor_get(v_val_1931_, 3);
lean_inc(v_all_1936_);
v_numNested_1937_ = lean_ctor_get(v_val_1931_, 5);
lean_inc(v_numNested_1937_);
lean_dec_ref(v_val_1931_);
v_type_1938_ = lean_ctor_get(v_toConstantVal_1934_, 2);
lean_inc_ref(v_type_1938_);
lean_dec_ref(v_toConstantVal_1934_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_1938_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1939_ = _res.v0;
v___y_1940_ = _res.v1;
}
if (v___y_1940_ == 0)
{
uint8_t v___x_1941_; 
v___x_1941_ = lean_unbox(v___y_1939_);
lean_dec(v___y_1939_);
if (v___x_1941_ == 0)
{
lean_object* v___y_1942_; uint8_t v___y_1943_; 
lean_inc(v_indName_1788_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1942_ = _res.v0;
v___y_1943_ = _res.v1;
}
if (v___y_1943_ == 0)
{
uint8_t v___x_1944_; 
v___x_1944_ = lean_unbox(v___y_1942_);
lean_dec(v___y_1942_);
if (v___x_1944_ == 0)
{
lean_object* v___x_1945_; 
lean_dec(v_numNested_1937_);
lean_dec(v_all_1936_);
lean_dec(v_numParams_1935_);
lean_dec(v_indName_1788_);
v___x_1945_ = lean_box(0);
v___y_1883_ = v___x_1928_;
v___y_1884_ = v___y_1893_;
v_a_1885_ = v___x_1945_;
goto v___jp_1882_;
}
else
{
lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___y_1948_; uint8_t v___y_1949_; 
lean_inc_n(v_indName_1788_, 2);
v___x_1946_ = l_Lean_mkRecName(v_indName_1788_);
v___x_1947_ = l_Lean_mkBelowName(v_indName_1788_);
lean_inc(v___x_1947_);
lean_inc(v_numParams_1935_);
lean_inc(v___x_1946_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v___x_1946_, v_numParams_1935_, v___x_1947_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1948_ = _res.v0;
v___y_1949_ = _res.v1;
}
if (v___y_1949_ == 0)
{
lean_object* v___x_1950_; lean_object* v___x_1951_; uint8_t v___x_1952_; 
lean_dec(v___y_1948_);
v___x_1950_ = lean_unsigned_to_nat(0u);
v___x_1951_ = l_List_get_x21Internal___redArg(v___x_1798_, v_all_1936_, v___x_1950_);
lean_dec(v_all_1936_);
v___x_1952_ = lean_name_eq(v___x_1951_, v_indName_1788_);
lean_dec(v_indName_1788_);
lean_dec(v___x_1951_);
if (v___x_1952_ == 0)
{
lean_object* v___x_1953_; 
lean_dec(v___x_1947_);
lean_dec(v___x_1946_);
lean_dec(v_numNested_1937_);
lean_dec(v_numParams_1935_);
v___x_1953_ = lean_box(0);
v___y_1883_ = v___x_1928_;
v___y_1884_ = v___y_1893_;
v_a_1885_ = v___x_1953_;
goto v___jp_1882_;
}
else
{
lean_object* v___x_1954_; lean_object* v___y_1955_; uint8_t v___y_1956_; 
v___x_1954_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_numNested_1937_, v___x_1946_, v___x_1947_, v_numParams_1935_, v___x_1950_, v___x_1954_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
v___y_1955_ = _res.v0;
v___y_1956_ = _res.v1;
}
lean_dec(v_numNested_1937_);
if (v___y_1956_ == 0)
{
lean_dec(v___y_1955_);
v___y_1883_ = v___x_1928_;
v___y_1884_ = v___y_1893_;
v_a_1885_ = v___x_1954_;
goto v___jp_1882_;
}
else
{
v___y_1888_ = v___x_1928_;
v___y_1889_ = v___y_1893_;
v_a_1890_ = v___y_1955_;
goto v___jp_1887_;
}
}
}
else
{
lean_dec(v___x_1947_);
lean_dec(v___x_1946_);
lean_dec(v_numNested_1937_);
lean_dec(v_all_1936_);
lean_dec(v_numParams_1935_);
lean_dec(v_indName_1788_);
v___y_1888_ = v___x_1928_;
v___y_1889_ = v___y_1893_;
v_a_1890_ = v___y_1948_;
goto v___jp_1887_;
}
}
}
else
{
lean_dec(v_numNested_1937_);
lean_dec(v_all_1936_);
lean_dec(v_numParams_1935_);
lean_dec(v_indName_1788_);
v___y_1888_ = v___x_1928_;
v___y_1889_ = v___y_1893_;
v_a_1890_ = v___y_1942_;
goto v___jp_1887_;
}
}
else
{
lean_object* v___x_1957_; 
lean_dec(v_numNested_1937_);
lean_dec(v_all_1936_);
lean_dec(v_numParams_1935_);
lean_dec(v_indName_1788_);
v___x_1957_ = lean_box(0);
v___y_1883_ = v___x_1928_;
v___y_1884_ = v___y_1893_;
v_a_1885_ = v___x_1957_;
goto v___jp_1882_;
}
}
else
{
lean_dec(v_numNested_1937_);
lean_dec(v_all_1936_);
lean_dec(v_numParams_1935_);
lean_dec(v_indName_1788_);
v___y_1888_ = v___x_1928_;
v___y_1889_ = v___y_1893_;
v_a_1890_ = v___y_1939_;
goto v___jp_1887_;
}
}
}
else
{
lean_object* v___x_1958_; 
lean_dec(v___y_1929_);
lean_dec(v_indName_1788_);
v___x_1958_ = lean_box(0);
v___y_1883_ = v___x_1928_;
v___y_1884_ = v___y_1893_;
v_a_1885_ = v___x_1958_;
goto v___jp_1882_;
}
}
else
{
lean_dec(v_indName_1788_);
v___y_1888_ = v___x_1928_;
v___y_1889_ = v___y_1893_;
v_a_1890_ = v___y_1929_;
goto v___jp_1887_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkBelow___boxed(lean_object* v_indName_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_){
_start:
{
lean_object* v_res_2006_; 
{
struct lean_results_1 _res = l_Lean_mkBelow(v_indName_2000_, v_a_2001_, v_a_2002_, v_a_2003_, v_a_2004_);
v_res_2006_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2006_, 0, _res.v0);
}
lean_dec(v_a_2004_);
lean_dec_ref(v_a_2003_);
lean_dec(v_a_2002_);
lean_dec_ref(v_a_2001_);
return v_res_2006_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1(lean_object* v_upperBound_2007_, lean_object* v___x_2008_, lean_object* v___x_2009_, lean_object* v___x_2010_, lean_object* v_inst_2011_, lean_object* v_R_2012_, lean_object* v_a_2013_, lean_object* v_b_2014_, lean_object* v_c_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_upperBound_2007_, v___x_2008_, v___x_2009_, v___x_2010_, v_a_2013_, v_b_2014_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___boxed(lean_object* v_upperBound_2023_, lean_object* v___x_2024_, lean_object* v___x_2025_, lean_object* v___x_2026_, lean_object* v_inst_2027_, lean_object* v_R_2028_, lean_object* v_a_2029_, lean_object* v_b_2030_, lean_object* v_c_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_){
_start:
{
lean_object* v_res_2037_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1(v_upperBound_2023_, v___x_2024_, v___x_2025_, v___x_2026_, v_inst_2027_, v_R_2028_, v_a_2029_, v_b_2030_, v_c_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_);
v_res_2037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2037_, 0, _res.v0);
}
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
lean_dec(v___y_2033_);
lean_dec_ref(v___y_2032_);
lean_dec(v_upperBound_2023_);
return v_res_2037_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5(lean_object* v_00_u03b1_2038_, lean_object* v_x_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(v_x_2039_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___boxed(lean_object* v_00_u03b1_2047_, lean_object* v_x_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_){
_start:
{
lean_object* v_res_2054_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5(v_00_u03b1_2047_, v_x_2048_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_);
v_res_2054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2054_, 0, _res.v0);
}
lean_dec(v___y_2052_);
lean_dec_ref(v___y_2051_);
lean_dec(v___y_2050_);
lean_dec_ref(v___y_2049_);
lean_dec_ref(v_x_2048_);
return v_res_2054_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__1(lean_object* v_a_2055_, lean_object* v_a_2056_){
_start:
{
if (!lean_is_scalar(v_a_2055_))
{
lean_object* v_head_2058_; lean_object* v_tail_2059_; lean_object* v___x_2061_; uint8_t v_isShared_2062_; uint8_t v_isSharedCheck_2068_; 
v_head_2058_ = lean_ctor_get(v_a_2055_, 0);
v_tail_2059_ = lean_ctor_get(v_a_2055_, 1);
v_isSharedCheck_2068_ = !lean_is_exclusive(v_a_2055_);
if (v_isSharedCheck_2068_ == 0)
{
v___x_2061_ = v_a_2055_;
v_isShared_2062_ = v_isSharedCheck_2068_;
goto v_resetjp_2060_;
}
else
{
lean_inc(v_tail_2059_);
lean_inc(v_head_2058_);
lean_dec(v_a_2055_);
v___x_2061_ = lean_box(0);
v_isShared_2062_ = v_isSharedCheck_2068_;
goto v_resetjp_2060_;
}
v_resetjp_2060_:
{
lean_object* v___x_2063_; lean_object* v___x_2065_; 
v___x_2063_ = l_Lean_MessageData_ofExpr(v_head_2058_);
if (v_isShared_2062_ == 0)
{
lean_ctor_set(v___x_2061_, 1, v_a_2056_);
lean_ctor_set(v___x_2061_, 0, v___x_2063_);
v___x_2065_ = v___x_2061_;
goto v_reusejp_2064_;
}
else
{
lean_object* v_reuseFailAlloc_2067_; 
v_reuseFailAlloc_2067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2067_, 0, v___x_2063_);
lean_ctor_set(v_reuseFailAlloc_2067_, 1, v_a_2056_);
v___x_2065_ = v_reuseFailAlloc_2067_;
goto v_reusejp_2064_;
}
v_reusejp_2064_:
{
v_a_2055_ = v_tail_2059_;
v_a_2056_ = v___x_2065_;
goto _start;
}
}
}
else
{
lean_object* v___x_2057_; 
v___x_2057_ = l_List_reverse___redArg(v_a_2056_);
return v___x_2057_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0_spec__1(lean_object* v_xs_2069_, lean_object* v_v_2070_, lean_object* v_i_2071_){
_start:
{
lean_object* v___x_2072_; uint8_t v___x_2073_; 
v___x_2072_ = lean_array_get_size(v_xs_2069_);
v___x_2073_ = lean_nat_dec_lt(v_i_2071_, v___x_2072_);
if (v___x_2073_ == 0)
{
lean_object* v___x_2074_; 
lean_dec(v_i_2071_);
v___x_2074_ = lean_box(0);
return v___x_2074_;
}
else
{
lean_object* v___x_2075_; uint8_t v___x_2076_; 
v___x_2075_ = lean_array_fget_borrowed(v_xs_2069_, v_i_2071_);
v___x_2076_ = lean_expr_eqv(v___x_2075_, v_v_2070_);
if (v___x_2076_ == 0)
{
lean_object* v___x_2077_; lean_object* v___x_2078_; 
v___x_2077_ = lean_unsigned_to_nat(1u);
v___x_2078_ = lean_nat_add(v_i_2071_, v___x_2077_);
lean_dec(v_i_2071_);
v_i_2071_ = v___x_2078_;
goto _start;
}
else
{
lean_object* v___x_2080_; 
v___x_2080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2080_, 0, v_i_2071_);
return v___x_2080_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0_spec__1___boxed(lean_object* v_xs_2081_, lean_object* v_v_2082_, lean_object* v_i_2083_){
_start:
{
lean_object* v_res_2084_; 
v_res_2084_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0_spec__1(v_xs_2081_, v_v_2082_, v_i_2083_);
lean_dec_ref(v_v_2082_);
lean_dec_ref(v_xs_2081_);
return v_res_2084_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0(lean_object* v_xs_2085_, lean_object* v_v_2086_){
_start:
{
lean_object* v___x_2087_; lean_object* v___x_2088_; 
v___x_2087_ = lean_unsigned_to_nat(0u);
v___x_2088_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0_spec__1(v_xs_2085_, v_v_2086_, v___x_2087_);
return v___x_2088_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0___boxed(lean_object* v_xs_2089_, lean_object* v_v_2090_){
_start:
{
lean_object* v_res_2091_; 
v_res_2091_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0(v_xs_2089_, v_v_2090_);
lean_dec_ref(v_v_2090_);
lean_dec_ref(v_xs_2089_);
return v_res_2091_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0(lean_object* v_xs_2092_, lean_object* v_v_2093_){
_start:
{
lean_object* v___x_2094_; 
v___x_2094_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0(v_xs_2092_, v_v_2093_);
if (!lean_is_scalar(v___x_2094_))
{
lean_object* v_val_2096_; lean_object* v___x_2098_; uint8_t v_isShared_2099_; uint8_t v_isSharedCheck_2103_; 
v_val_2096_ = lean_ctor_get(v___x_2094_, 0);
v_isSharedCheck_2103_ = !lean_is_exclusive(v___x_2094_);
if (v_isSharedCheck_2103_ == 0)
{
v___x_2098_ = v___x_2094_;
v_isShared_2099_ = v_isSharedCheck_2103_;
goto v_resetjp_2097_;
}
else
{
lean_inc(v_val_2096_);
lean_dec(v___x_2094_);
v___x_2098_ = lean_box(0);
v_isShared_2099_ = v_isSharedCheck_2103_;
goto v_resetjp_2097_;
}
v_resetjp_2097_:
{
lean_object* v___x_2101_; 
if (v_isShared_2099_ == 0)
{
v___x_2101_ = v___x_2098_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2102_; 
v_reuseFailAlloc_2102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2102_, 0, v_val_2096_);
v___x_2101_ = v_reuseFailAlloc_2102_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
return v___x_2101_;
}
}
}
else
{
lean_object* v___x_2095_; 
v___x_2095_ = lean_box(0);
return v___x_2095_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0___boxed(lean_object* v_xs_2104_, lean_object* v_v_2105_){
_start:
{
lean_object* v_res_2106_; 
v_res_2106_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0(v_xs_2104_, v_v_2105_);
lean_dec_ref(v_v_2105_);
lean_dec_ref(v_xs_2104_);
return v_res_2106_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__1(void){
_start:
{
lean_object* v___x_2108_; lean_object* v___x_2109_; 
v___x_2108_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__0));
v___x_2109_ = l_Lean_stringToMessageData(v___x_2108_);
return v___x_2109_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__3(void){
_start:
{
lean_object* v___x_2111_; lean_object* v___x_2112_; 
v___x_2111_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__2));
v___x_2112_ = l_Lean_stringToMessageData(v___x_2111_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__0___boxed(lean_object* v_prods_2113_, lean_object* v_rlvl_2114_, lean_object* v_motives_2115_, lean_object* v_belows_2116_, lean_object* v_fs_2117_, lean_object* v_minor__type_2118_, lean_object* v_tail_2119_, lean_object* v___x_2120_, lean_object* v___x_2121_, lean_object* v___x_2122_, lean_object* v_arg_x27_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_){
_start:
{
uint8_t v___x_1449__boxed_2129_; uint8_t v___x_1450__boxed_2130_; uint8_t v___x_1451__boxed_2131_; lean_object* v_res_2132_; 
v___x_1449__boxed_2129_ = lean_unbox(v___x_2120_);
v___x_1450__boxed_2130_ = lean_unbox(v___x_2121_);
v___x_1451__boxed_2131_ = lean_unbox(v___x_2122_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__0(v_prods_2113_, v_rlvl_2114_, v_motives_2115_, v_belows_2116_, v_fs_2117_, v_minor__type_2118_, v_tail_2119_, v___x_1449__boxed_2129_, v___x_1450__boxed_2130_, v___x_1451__boxed_2131_, v_arg_x27_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v_res_2132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2132_, 0, _res.v0);
}
lean_dec(v___y_2127_);
lean_dec_ref(v___y_2126_);
lean_dec(v___y_2125_);
lean_dec_ref(v___y_2124_);
return v_res_2132_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1(lean_object* v_motives_2133_, lean_object* v_head_2134_, lean_object* v___x_2135_, lean_object* v_belows_2136_, lean_object* v_prods_2137_, lean_object* v_rlvl_2138_, lean_object* v_fs_2139_, lean_object* v_minor__type_2140_, lean_object* v_tail_2141_, lean_object* v_arg__args_2142_, lean_object* v_arg__type_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_){
_start:
{
lean_object* v_arg__type__fn_2150_; lean_object* v_arg__type__args_2151_; lean_object* v___x_2183_; uint8_t v___x_2184_; 
v___x_2183_ = l_Lean_Expr_getAppFn(v_arg__type_2143_);
v___x_2184_ = l_Lean_Expr_isApp(v_arg__type_2143_);
if (v___x_2184_ == 0)
{
lean_object* v___x_2185_; 
v___x_2185_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0));
v_arg__type__fn_2150_ = v___x_2183_;
v_arg__type__args_2151_ = v___x_2185_;
goto v___jp_2149_;
}
else
{
lean_object* v___x_2186_; lean_object* v___x_2187_; 
v___x_2186_ = l_Lean_Expr_getAppNumArgs(v_arg__type_2143_);
v___x_2187_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2186_, v_arg__type_2143_);
lean_dec(v___x_2186_);
v_arg__type__fn_2150_ = v___x_2183_;
v_arg__type__args_2151_ = v___x_2187_;
goto v___jp_2149_;
}
v___jp_2149_:
{
lean_object* v___x_2152_; 
v___x_2152_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0(v_motives_2133_, v_arg__type__fn_2150_);
lean_dec_ref(v_arg__type__fn_2150_);
if (lean_obj_tag(v___x_2152_) == 1)
{
lean_object* v_val_2153_; lean_object* v___x_2154_; lean_object* v___y_2155_; uint8_t v___y_2156_; 
v_val_2153_ = lean_ctor_get(v___x_2152_, 0);
lean_inc(v_val_2153_);
lean_dec_ref_known(v___x_2152_, 1);
v___x_2154_ = l_Lean_Expr_fvarId_x21(v_head_2134_);
lean_dec_ref(v_head_2134_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_2154_, v___y_2144_, v___y_2146_, v___y_2147_);
v___y_2155_ = _res.v0;
v___y_2156_ = _res.v1;
}
if (v___y_2156_ == 0)
{
lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___y_2159_; uint8_t v___y_2160_; 
v___x_2157_ = lean_array_get_borrowed(v___x_2135_, v_belows_2136_, v_val_2153_);
lean_dec(v_val_2153_);
lean_inc(v___x_2157_);
v___x_2158_ = l_Lean_mkAppN(v___x_2157_, v_arg__type__args_2151_);
lean_dec_ref(v_arg__type__args_2151_);
{
struct lean_results_1 _res = l_Lean_Meta_mkPProd(v_arg__type_2143_, v___x_2158_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
v___y_2159_ = _res.v0;
v___y_2160_ = _res.v1;
}
if (v___y_2160_ == 0)
{
uint8_t v___x_2161_; uint8_t v___x_2162_; uint8_t v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___f_2167_; lean_object* v___y_2168_; uint8_t v___y_2169_; 
v___x_2161_ = 0;
v___x_2162_ = 1;
v___x_2163_ = 1;
v___x_2164_ = lean_box(v___x_2161_);
v___x_2165_ = lean_box(v___x_2162_);
v___x_2166_ = lean_box(v___x_2163_);
v___f_2167_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__0___boxed), 16, 10);
lean_closure_set(v___f_2167_, 0, v_prods_2137_);
lean_closure_set(v___f_2167_, 1, v_rlvl_2138_);
lean_closure_set(v___f_2167_, 2, v_motives_2133_);
lean_closure_set(v___f_2167_, 3, v_belows_2136_);
lean_closure_set(v___f_2167_, 4, v_fs_2139_);
lean_closure_set(v___f_2167_, 5, v_minor__type_2140_);
lean_closure_set(v___f_2167_, 6, v_tail_2141_);
lean_closure_set(v___f_2167_, 7, v___x_2164_);
lean_closure_set(v___f_2167_, 8, v___x_2165_);
lean_closure_set(v___f_2167_, 9, v___x_2166_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_arg__args_2142_, v___y_2159_, v___x_2161_, v___x_2162_, v___x_2162_, v___x_2163_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
v___y_2168_ = _res.v0;
v___y_2169_ = _res.v1;
}
if (v___y_2169_ == 0)
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(v___y_2155_, v___y_2168_, v___f_2167_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
}
else
{
lean_dec_ref(v___f_2167_);
lean_dec(v___y_2155_);
struct lean_results_1 _res = {v___y_2168_, v___y_2169_};
return _res;
}
}
else
{
lean_dec(v___y_2155_);
lean_dec(v_tail_2141_);
lean_dec_ref(v_minor__type_2140_);
lean_dec_ref(v_fs_2139_);
lean_dec(v_rlvl_2138_);
lean_dec_ref(v_prods_2137_);
lean_dec_ref(v_belows_2136_);
lean_dec_ref(v_motives_2133_);
struct lean_results_1 _res = {v___y_2159_, v___y_2160_};
return _res;
}
}
else
{
uint8_t v_tag_2172_; 
lean_dec(v_val_2153_);
lean_dec_ref(v_arg__type__args_2151_);
lean_dec_ref(v_arg__type_2143_);
lean_dec(v_tail_2141_);
lean_dec_ref(v_minor__type_2140_);
lean_dec_ref(v_fs_2139_);
lean_dec(v_rlvl_2138_);
lean_dec_ref(v_prods_2137_);
lean_dec_ref(v_belows_2136_);
lean_dec_ref(v_motives_2133_);
v_tag_2172_ = 1;
struct lean_results_1 _res = {v___y_2155_, v_tag_2172_};
return _res;
}
}
else
{
lean_object* v___y_2173_; uint8_t v___y_2174_; 
lean_dec(v___x_2152_);
lean_dec_ref(v_arg__type__args_2151_);
lean_dec_ref(v_arg__type_2143_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(v_rlvl_2138_, v_motives_2133_, v_belows_2136_, v_fs_2139_, v_minor__type_2140_, v_prods_2137_, v_tail_2141_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
v___y_2173_ = _res.v0;
v___y_2174_ = _res.v1;
}
if (v___y_2174_ == 0)
{
lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; uint8_t v___x_2178_; uint8_t v___x_2179_; uint8_t v___x_2180_; lean_object* v___y_2181_; uint8_t v___y_2182_; 
v___x_2175_ = lean_unsigned_to_nat(1u);
v___x_2176_ = lean_mk_empty_array_with_capacity(v___x_2175_);
v___x_2177_ = lean_array_push(v___x_2176_, v_head_2134_);
v___x_2178_ = 0;
v___x_2179_ = 1;
v___x_2180_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2177_, v___y_2173_, v___x_2178_, v___x_2179_, v___x_2178_, v___x_2179_, v___x_2180_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
v___y_2181_ = _res.v0;
v___y_2182_ = _res.v1;
}
lean_dec_ref(v___x_2177_);
struct lean_results_1 _res = {v___y_2181_, v___y_2182_};
return _res;
}
else
{
lean_dec_ref(v_head_2134_);
struct lean_results_1 _res = {v___y_2173_, v___y_2174_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1___boxed(lean_object* v_motives_2188_, lean_object* v_head_2189_, lean_object* v___x_2190_, lean_object* v_belows_2191_, lean_object* v_prods_2192_, lean_object* v_rlvl_2193_, lean_object* v_fs_2194_, lean_object* v_minor__type_2195_, lean_object* v_tail_2196_, lean_object* v_arg__args_2197_, lean_object* v_arg__type_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_){
_start:
{
lean_object* v_res_2204_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1(v_motives_2188_, v_head_2189_, v___x_2190_, v_belows_2191_, v_prods_2192_, v_rlvl_2193_, v_fs_2194_, v_minor__type_2195_, v_tail_2196_, v_arg__args_2197_, v_arg__type_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_);
v_res_2204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2204_, 0, _res.v0);
}
lean_dec(v___y_2202_);
lean_dec_ref(v___y_2201_);
lean_dec(v___y_2200_);
lean_dec_ref(v___y_2199_);
lean_dec_ref(v_arg__args_2197_);
lean_dec_ref(v___x_2190_);
return v_res_2204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(lean_object* v_rlvl_2205_, lean_object* v_motives_2206_, lean_object* v_belows_2207_, lean_object* v_fs_2208_, lean_object* v_minor__type_2209_, lean_object* v_prods_2210_, lean_object* v_a_2211_, lean_object* v_a_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_){
_start:
{
lean_object* v___x_2217_; lean_object* v_minor__type__fn_2219_; lean_object* v_minor__type__args_2220_; lean_object* v___y_2221_; lean_object* v___y_2222_; lean_object* v___y_2223_; lean_object* v___y_2224_; 
v___x_2217_ = l_Lean_instInhabitedExpr;
if (!lean_is_scalar(v_a_2211_))
{
lean_object* v_head_2251_; lean_object* v_tail_2252_; lean_object* v___f_2253_; lean_object* v___x_2254_; 
v_head_2251_ = lean_ctor_get(v_a_2211_, 0);
lean_inc_n(v_head_2251_, 2);
v_tail_2252_ = lean_ctor_get(v_a_2211_, 1);
lean_inc(v_tail_2252_);
lean_dec_ref_known(v_a_2211_, 2);
v___f_2253_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1___boxed), 16, 9);
lean_closure_set(v___f_2253_, 0, v_motives_2206_);
lean_closure_set(v___f_2253_, 1, v_head_2251_);
lean_closure_set(v___f_2253_, 2, v___x_2217_);
lean_closure_set(v___f_2253_, 3, v_belows_2207_);
lean_closure_set(v___f_2253_, 4, v_prods_2210_);
lean_closure_set(v___f_2253_, 5, v_rlvl_2205_);
lean_closure_set(v___f_2253_, 6, v_fs_2208_);
lean_closure_set(v___f_2253_, 7, v_minor__type_2209_);
lean_closure_set(v___f_2253_, 8, v_tail_2252_);
v___x_2254_ = lean_infer_type(v_head_2251_, v_a_2212_, v_a_2213_, v_a_2214_, v_a_2215_);
if (lean_ptr_tag(v___x_2254_) == 0)
{
lean_object* v_a_2255_; uint8_t v___x_2256_; 
v_a_2255_ = lean_ctor_get(v___x_2254_, 0);
lean_inc(v_a_2255_);
lean_dec_ref_known(v___x_2254_, 1);
v___x_2256_ = 0;
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_2255_, v___f_2253_, v___x_2256_, v_a_2212_, v_a_2213_, v_a_2214_, v_a_2215_);
}
else
{
lean_dec_ref(v___f_2253_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2254_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2254_);
lean_dec_ref(v___x_2254_);
return _res;
}
}
else
{
lean_object* v___x_2246_; uint8_t v___x_2247_; 
lean_dec_ref(v_belows_2207_);
v___x_2246_ = l_Lean_Expr_getAppFn(v_minor__type_2209_);
v___x_2247_ = l_Lean_Expr_isApp(v_minor__type_2209_);
if (v___x_2247_ == 0)
{
lean_object* v___x_2248_; 
v___x_2248_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0));
v_minor__type__fn_2219_ = v___x_2246_;
v_minor__type__args_2220_ = v___x_2248_;
v___y_2221_ = v_a_2212_;
v___y_2222_ = v_a_2213_;
v___y_2223_ = v_a_2214_;
v___y_2224_ = v_a_2215_;
goto v___jp_2218_;
}
else
{
lean_object* v___x_2249_; lean_object* v___x_2250_; 
v___x_2249_ = l_Lean_Expr_getAppNumArgs(v_minor__type_2209_);
v___x_2250_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2249_, v_minor__type_2209_);
lean_dec(v___x_2249_);
v_minor__type__fn_2219_ = v___x_2246_;
v_minor__type__args_2220_ = v___x_2250_;
v___y_2221_ = v_a_2212_;
v___y_2222_ = v_a_2213_;
v___y_2223_ = v_a_2214_;
v___y_2224_ = v_a_2215_;
goto v___jp_2218_;
}
}
v___jp_2218_:
{
lean_object* v___y_2225_; uint8_t v___y_2226_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_mk(v_rlvl_2205_, v_prods_2210_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_);
v___y_2225_ = _res.v0;
v___y_2226_ = _res.v1;
}
if (v___y_2226_ == 0)
{
lean_object* v___x_2227_; 
v___x_2227_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0(v_motives_2206_, v_minor__type__fn_2219_);
lean_dec_ref(v_minor__type__fn_2219_);
if (lean_obj_tag(v___x_2227_) == 1)
{
lean_object* v_val_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; 
lean_dec_ref(v_minor__type_2209_);
lean_dec_ref(v_motives_2206_);
v_val_2228_ = lean_ctor_get(v___x_2227_, 0);
lean_inc(v_val_2228_);
lean_dec_ref_known(v___x_2227_, 1);
v___x_2229_ = lean_array_get(v___x_2217_, v_fs_2208_, v_val_2228_);
lean_dec(v_val_2228_);
lean_dec_ref(v_fs_2208_);
lean_inc(v___y_2225_);
v___x_2230_ = lean_array_push(v_minor__type__args_2220_, v___y_2225_);
v___x_2231_ = l_Lean_mkAppN(v___x_2229_, v___x_2230_);
lean_dec_ref(v___x_2230_);
return l_Lean_Meta_mkPProdMk(v___x_2231_, v___y_2225_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_);
}
else
{
lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
lean_dec(v___x_2227_);
lean_dec(v___y_2225_);
lean_dec_ref(v_minor__type__args_2220_);
lean_dec_ref(v_fs_2208_);
v___x_2234_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__1, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__1_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__1);
v___x_2235_ = l_Lean_MessageData_ofExpr(v_minor__type_2209_);
v___x_2236_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2234_);
lean_ctor_set(v___x_2236_, 1, v___x_2235_);
v___x_2237_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__3, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__3_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__3);
v___x_2238_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2238_, 0, v___x_2236_);
lean_ctor_set(v___x_2238_, 1, v___x_2237_);
v___x_2239_ = lean_array_to_list(v_motives_2206_);
v___x_2240_ = lean_box(0);
v___x_2241_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__1(v___x_2239_, v___x_2240_);
v___x_2242_ = l_Lean_MessageData_ofList(v___x_2241_);
v___x_2243_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2243_, 0, v___x_2238_);
lean_ctor_set(v___x_2243_, 1, v___x_2242_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_2243_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_);
}
}
else
{
lean_dec_ref(v_minor__type__args_2220_);
lean_dec_ref(v_minor__type__fn_2219_);
lean_dec_ref(v_minor__type_2209_);
lean_dec_ref(v_fs_2208_);
lean_dec_ref(v_motives_2206_);
struct lean_results_1 _res = {v___y_2225_, v___y_2226_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__0(lean_object* v_prods_2259_, lean_object* v_rlvl_2260_, lean_object* v_motives_2261_, lean_object* v_belows_2262_, lean_object* v_fs_2263_, lean_object* v_minor__type_2264_, lean_object* v_tail_2265_, uint8_t v___x_2266_, uint8_t v___x_2267_, uint8_t v___x_2268_, lean_object* v_arg_x27_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_){
_start:
{
lean_object* v___x_2275_; lean_object* v___y_2276_; uint8_t v___y_2277_; 
lean_inc_ref(v_arg_x27_2269_);
v___x_2275_ = lean_array_push(v_prods_2259_, v_arg_x27_2269_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(v_rlvl_2260_, v_motives_2261_, v_belows_2262_, v_fs_2263_, v_minor__type_2264_, v___x_2275_, v_tail_2265_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_);
v___y_2276_ = _res.v0;
v___y_2277_ = _res.v1;
}
if (v___y_2277_ == 0)
{
lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___y_2281_; uint8_t v___y_2282_; 
v___x_2278_ = lean_unsigned_to_nat(1u);
v___x_2279_ = lean_mk_empty_array_with_capacity(v___x_2278_);
v___x_2280_ = lean_array_push(v___x_2279_, v_arg_x27_2269_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2280_, v___y_2276_, v___x_2266_, v___x_2267_, v___x_2266_, v___x_2267_, v___x_2268_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_);
v___y_2281_ = _res.v0;
v___y_2282_ = _res.v1;
}
lean_dec_ref(v___x_2280_);
struct lean_results_1 _res = {v___y_2281_, v___y_2282_};
return _res;
}
else
{
lean_dec_ref(v_arg_x27_2269_);
struct lean_results_1 _res = {v___y_2276_, v___y_2277_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___boxed(lean_object* v_rlvl_2283_, lean_object* v_motives_2284_, lean_object* v_belows_2285_, lean_object* v_fs_2286_, lean_object* v_minor__type_2287_, lean_object* v_prods_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_){
_start:
{
lean_object* v_res_2295_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(v_rlvl_2283_, v_motives_2284_, v_belows_2285_, v_fs_2286_, v_minor__type_2287_, v_prods_2288_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_);
v_res_2295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2295_, 0, _res.v0);
}
lean_dec(v_a_2293_);
lean_dec_ref(v_a_2292_);
lean_dec(v_a_2291_);
lean_dec_ref(v_a_2290_);
return v_res_2295_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0(lean_object* v_rlvl_2296_, lean_object* v_motives_2297_, lean_object* v_belows_2298_, lean_object* v_fs_2299_, lean_object* v_minor__args_2300_, lean_object* v_minor__type_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_){
_start:
{
lean_object* v___x_2307_; lean_object* v___x_2308_; 
v___x_2307_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0));
v___x_2308_ = lean_array_to_list(v_minor__args_2300_);
return l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(v_rlvl_2296_, v_motives_2297_, v_belows_2298_, v_fs_2299_, v_minor__type_2301_, v___x_2307_, v___x_2308_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0___boxed(lean_object* v_rlvl_2311_, lean_object* v_motives_2312_, lean_object* v_belows_2313_, lean_object* v_fs_2314_, lean_object* v_minor__args_2315_, lean_object* v_minor__type_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_){
_start:
{
lean_object* v_res_2322_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0(v_rlvl_2311_, v_motives_2312_, v_belows_2313_, v_fs_2314_, v_minor__args_2315_, v_minor__type_2316_, v___y_2317_, v___y_2318_, v___y_2319_, v___y_2320_);
v_res_2322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2322_, 0, _res.v0);
}
lean_dec(v___y_2320_);
lean_dec_ref(v___y_2319_);
lean_dec(v___y_2318_);
lean_dec_ref(v___y_2317_);
return v_res_2322_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise(lean_object* v_rlvl_2323_, lean_object* v_motives_2324_, lean_object* v_belows_2325_, lean_object* v_fs_2326_, lean_object* v_minorType_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_){
_start:
{
lean_object* v___f_2333_; uint8_t v___x_2334_; 
v___f_2333_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0___boxed), 11, 4);
lean_closure_set(v___f_2333_, 0, v_rlvl_2323_);
lean_closure_set(v___f_2333_, 1, v_motives_2324_);
lean_closure_set(v___f_2333_, 2, v_belows_2325_);
lean_closure_set(v___f_2333_, 3, v_fs_2326_);
v___x_2334_ = 0;
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_minorType_2327_, v___f_2333_, v___x_2334_, v_a_2328_, v_a_2329_, v_a_2330_, v_a_2331_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___boxed(lean_object* v_rlvl_2337_, lean_object* v_motives_2338_, lean_object* v_belows_2339_, lean_object* v_fs_2340_, lean_object* v_minorType_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_){
_start:
{
lean_object* v_res_2347_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise(v_rlvl_2337_, v_motives_2338_, v_belows_2339_, v_fs_2340_, v_minorType_2341_, v_a_2342_, v_a_2343_, v_a_2344_, v_a_2345_);
v_res_2347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2347_, 0, _res.v0);
}
lean_dec(v_a_2345_);
lean_dec_ref(v_a_2344_);
lean_dec(v_a_2343_);
lean_dec_ref(v_a_2342_);
return v_res_2347_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0(lean_object* v_msg_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_){
_start:
{
lean_object* v___f_2354_; lean_object* v___x_29309__overap_2355_; lean_object* v___x_2356_; 
v___f_2354_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___closed__0));
v___x_29309__overap_2355_ = lean_panic_fn_borrowed(v___f_2354_, v_msg_2348_);
lean_inc(v___y_2352_);
lean_inc_ref(v___y_2351_);
lean_inc(v___y_2350_);
lean_inc_ref(v___y_2349_);
v___x_2356_ = lean_apply_5(v___x_29309__overap_2355_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2356_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2356_);
lean_dec_ref(v___x_2356_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0___boxed(lean_object* v_msg_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_){
_start:
{
lean_object* v_res_2363_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0(v_msg_2357_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_);
v_res_2363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2363_, 0, _res.v0);
}
lean_dec(v___y_2361_);
lean_dec_ref(v___y_2360_);
lean_dec(v___y_2359_);
lean_dec_ref(v___y_2358_);
return v_res_2363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg(lean_object* v_e_2364_, lean_object* v___y_2365_){
_start:
{
uint8_t v___x_2367_; 
v___x_2367_ = l_Lean_Expr_hasMVar(v_e_2364_);
if (v___x_2367_ == 0)
{
uint8_t v_tag_2368_; 
v_tag_2368_ = 0;
struct lean_results_1 _res = {v_e_2364_, v_tag_2368_};
return _res;
}
else
{
lean_object* v___x_2369_; lean_object* v_mctx_2370_; lean_object* v___x_2371_; lean_object* v_fst_2372_; lean_object* v_snd_2373_; lean_object* v___x_2374_; lean_object* v_cache_2375_; lean_object* v_zetaDeltaFVarIds_2376_; lean_object* v_postponed_2377_; lean_object* v_diag_2378_; lean_object* v___x_2380_; uint8_t v_isShared_2381_; uint8_t v_isSharedCheck_2387_; 
v___x_2369_ = lean_st_ref_get(v___y_2365_);
v_mctx_2370_ = lean_ctor_get(v___x_2369_, 0);
lean_inc_ref(v_mctx_2370_);
lean_dec(v___x_2369_);
v___x_2371_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2364_, v_mctx_2370_);
v_fst_2372_ = lean_ctor_get(v___x_2371_, 0);
lean_inc(v_fst_2372_);
v_snd_2373_ = lean_ctor_get(v___x_2371_, 1);
lean_inc(v_snd_2373_);
lean_dec_ref(v___x_2371_);
v___x_2374_ = lean_st_ref_take(v___y_2365_);
v_cache_2375_ = lean_ctor_get(v___x_2374_, 1);
v_zetaDeltaFVarIds_2376_ = lean_ctor_get(v___x_2374_, 2);
v_postponed_2377_ = lean_ctor_get(v___x_2374_, 3);
v_diag_2378_ = lean_ctor_get(v___x_2374_, 4);
v_isSharedCheck_2387_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2387_ == 0)
{
lean_object* v_unused_2388_; 
v_unused_2388_ = lean_ctor_get(v___x_2374_, 0);
lean_dec(v_unused_2388_);
v___x_2380_ = v___x_2374_;
v_isShared_2381_ = v_isSharedCheck_2387_;
goto v_resetjp_2379_;
}
else
{
lean_inc(v_diag_2378_);
lean_inc(v_postponed_2377_);
lean_inc(v_zetaDeltaFVarIds_2376_);
lean_inc(v_cache_2375_);
lean_dec(v___x_2374_);
v___x_2380_ = lean_box(0);
v_isShared_2381_ = v_isSharedCheck_2387_;
goto v_resetjp_2379_;
}
v_resetjp_2379_:
{
lean_object* v___x_2383_; 
if (v_isShared_2381_ == 0)
{
lean_ctor_set(v___x_2380_, 0, v_snd_2373_);
v___x_2383_ = v___x_2380_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2386_; 
v_reuseFailAlloc_2386_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2386_, 0, v_snd_2373_);
lean_ctor_set(v_reuseFailAlloc_2386_, 1, v_cache_2375_);
lean_ctor_set(v_reuseFailAlloc_2386_, 2, v_zetaDeltaFVarIds_2376_);
lean_ctor_set(v_reuseFailAlloc_2386_, 3, v_postponed_2377_);
lean_ctor_set(v_reuseFailAlloc_2386_, 4, v_diag_2378_);
v___x_2383_ = v_reuseFailAlloc_2386_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
lean_object* v___x_2384_; uint8_t v_tag_2385_; 
v___x_2384_ = lean_st_ref_put(v___y_2365_, v___x_2383_);
v_tag_2385_ = 0;
struct lean_results_1 _res = {v_fst_2372_, v_tag_2385_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg___boxed(lean_object* v_e_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_){
_start:
{
lean_object* v_res_2392_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg(v_e_2389_, v___y_2390_);
v_res_2392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2392_, 0, _res.v0);
}
lean_dec(v___y_2390_);
return v_res_2392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4(lean_object* v_e_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg(v_e_2393_, v___y_2395_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___boxed(lean_object* v_e_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_){
_start:
{
lean_object* v_res_2407_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4(v_e_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
v_res_2407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2407_, 0, _res.v0);
}
lean_dec(v___y_2405_);
lean_dec_ref(v___y_2404_);
lean_dec(v___y_2403_);
lean_dec_ref(v___y_2402_);
return v_res_2407_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg(lean_object* v_thm_2408_, lean_object* v___y_2409_){
_start:
{
lean_object* v___x_2411_; lean_object* v_env_2412_; lean_object* v_toConstantVal_2413_; lean_object* v_value_2414_; lean_object* v_all_2415_; lean_object* v_type_2422_; uint8_t v___x_2423_; 
v___x_2411_ = lean_st_ref_get(v___y_2409_);
v_env_2412_ = lean_ctor_get(v___x_2411_, 0);
lean_inc_ref_n(v_env_2412_, 2);
lean_dec(v___x_2411_);
v_toConstantVal_2413_ = lean_ctor_get(v_thm_2408_, 0);
v_value_2414_ = lean_ctor_get(v_thm_2408_, 1);
v_all_2415_ = lean_ctor_get(v_thm_2408_, 2);
v_type_2422_ = lean_ctor_get(v_toConstantVal_2413_, 2);
v___x_2423_ = l_Lean_Environment_hasUnsafe(v_env_2412_, v_type_2422_);
if (v___x_2423_ == 0)
{
uint8_t v___x_2424_; 
v___x_2424_ = l_Lean_Environment_hasUnsafe(v_env_2412_, v_value_2414_);
if (v___x_2424_ == 0)
{
lean_object* v___x_2425_; uint8_t v_tag_2426_; 
v___x_2425_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2425_, 0, v_thm_2408_);
v_tag_2426_ = 0;
struct lean_results_1 _res = {v___x_2425_, v_tag_2426_};
return _res;
}
else
{
lean_inc(v_all_2415_);
lean_inc_ref(v_value_2414_);
lean_inc_ref(v_toConstantVal_2413_);
lean_dec_ref(v_thm_2408_);
goto v___jp_2416_;
}
}
else
{
lean_inc(v_all_2415_);
lean_inc_ref(v_value_2414_);
lean_inc_ref(v_toConstantVal_2413_);
lean_dec_ref(v_env_2412_);
lean_dec_ref(v_thm_2408_);
goto v___jp_2416_;
}
v___jp_2416_:
{
lean_object* v___x_2417_; uint8_t v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; uint8_t v_tag_2421_; 
v___x_2417_ = lean_box(0);
v___x_2418_ = 0;
v___x_2419_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2419_, 0, v_toConstantVal_2413_);
lean_ctor_set(v___x_2419_, 1, v_value_2414_);
lean_ctor_set(v___x_2419_, 2, v___x_2417_);
lean_ctor_set(v___x_2419_, 3, v_all_2415_);
lean_ctor_set_uint8(v___x_2419_, sizeof(void*)*4, v___x_2418_);
v___x_2420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2419_);
v_tag_2421_ = 0;
struct lean_results_1 _res = {v___x_2420_, v_tag_2421_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg___boxed(lean_object* v_thm_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_){
_start:
{
lean_object* v_res_2430_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg(v_thm_2427_, v___y_2428_);
v_res_2430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2430_, 0, _res.v0);
}
lean_dec(v___y_2428_);
return v_res_2430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5(lean_object* v_thm_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_){
_start:
{
return l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg(v_thm_2431_, v___y_2435_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___boxed(lean_object* v_thm_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_){
_start:
{
lean_object* v_res_2445_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5(v_thm_2439_, v___y_2440_, v___y_2441_, v___y_2442_, v___y_2443_);
v_res_2445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2445_, 0, _res.v0);
}
lean_dec(v___y_2443_);
lean_dec_ref(v___y_2442_);
lean_dec(v___y_2441_);
lean_dec_ref(v___y_2440_);
return v_res_2445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0(lean_object* v___x_2447_, lean_object* v___x_2448_, lean_object* v___x_2449_, lean_object* v_all_2450_, lean_object* v___x_2451_, lean_object* v___x_2452_, lean_object* v___x_2453_, lean_object* v_x_2454_){
_start:
{
lean_object* v___y_2456_; lean_object* v___x_2460_; uint8_t v___x_2461_; 
v___x_2460_ = lean_array_get_size(v_all_2450_);
v___x_2461_ = lean_nat_dec_lt(v_x_2454_, v___x_2460_);
if (v___x_2461_ == 0)
{
lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; 
v___x_2462_ = lean_array_get_borrowed(v___x_2451_, v_all_2450_, v___x_2452_);
v___x_2463_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___closed__0));
v___x_2464_ = lean_nat_sub(v_x_2454_, v___x_2460_);
v___x_2465_ = lean_nat_add(v___x_2464_, v___x_2453_);
lean_dec(v___x_2464_);
v___x_2466_ = l_Nat_reprFast(v___x_2465_);
lean_dec(v___x_2465_);
v___x_2467_ = lean_string_append(v___x_2463_, v___x_2466_);
lean_dec_ref(v___x_2466_);
lean_inc(v___x_2462_);
v___x_2468_ = l_Lean_Name_str___override(v___x_2462_, v___x_2467_);
v___y_2456_ = v___x_2468_;
goto v___jp_2455_;
}
else
{
lean_object* v___x_2469_; lean_object* v___x_2470_; 
v___x_2469_ = lean_array_fget_borrowed(v_all_2450_, v_x_2454_);
lean_inc(v___x_2469_);
v___x_2470_ = l_Lean_mkBelowName(v___x_2469_);
v___y_2456_ = v___x_2470_;
goto v___jp_2455_;
}
v___jp_2455_:
{
lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; 
v___x_2457_ = l_Lean_Expr_const___override(v___y_2456_, v___x_2447_);
v___x_2458_ = l_Array_append___redArg(v___x_2448_, v___x_2449_);
v___x_2459_ = l_Lean_mkAppN(v___x_2457_, v___x_2458_);
lean_dec_ref(v___x_2458_);
return v___x_2459_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___boxed(lean_object* v___x_2471_, lean_object* v___x_2472_, lean_object* v___x_2473_, lean_object* v_all_2474_, lean_object* v___x_2475_, lean_object* v___x_2476_, lean_object* v___x_2477_, lean_object* v_x_2478_){
_start:
{
lean_object* v_res_2479_; 
v_res_2479_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0(v___x_2471_, v___x_2472_, v___x_2473_, v_all_2474_, v___x_2475_, v___x_2476_, v___x_2477_, v_x_2478_);
lean_dec(v_x_2478_);
lean_dec(v___x_2477_);
lean_dec(v___x_2476_);
lean_dec(v___x_2475_);
lean_dec_ref(v_all_2474_);
lean_dec_ref(v___x_2473_);
return v_res_2479_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2(lean_object* v___x_2480_, lean_object* v___x_2481_, lean_object* v___x_2482_, lean_object* v_fs_2483_, lean_object* v_as_2484_, size_t v_sz_2485_, size_t v_i_2486_, lean_object* v_b_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_){
_start:
{
uint8_t v___x_2493_; 
v___x_2493_ = lean_usize_dec_lt(v_i_2486_, v_sz_2485_);
if (v___x_2493_ == 0)
{
uint8_t v_tag_2494_; 
lean_dec_ref(v_fs_2483_);
lean_dec_ref(v___x_2482_);
lean_dec_ref(v___x_2481_);
lean_dec(v___x_2480_);
v_tag_2494_ = 0;
struct lean_results_1 _res = {v_b_2487_, v_tag_2494_};
return _res;
}
else
{
lean_object* v_a_2495_; lean_object* v___x_2496_; 
v_a_2495_ = lean_array_uget_borrowed(v_as_2484_, v_i_2486_);
lean_inc(v_a_2495_);
v___x_2496_ = lean_infer_type(v_a_2495_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_);
if (lean_ptr_tag(v___x_2496_) == 0)
{
lean_object* v_a_2497_; lean_object* v___y_2498_; uint8_t v___y_2499_; 
v_a_2497_ = lean_ctor_get(v___x_2496_, 0);
lean_inc(v_a_2497_);
lean_dec_ref_known(v___x_2496_, 1);
lean_inc_ref(v_fs_2483_);
lean_inc_ref(v___x_2482_);
lean_inc_ref(v___x_2481_);
lean_inc(v___x_2480_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise(v___x_2480_, v___x_2481_, v___x_2482_, v_fs_2483_, v_a_2497_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_);
v___y_2498_ = _res.v0;
v___y_2499_ = _res.v1;
}
if (v___y_2499_ == 0)
{
lean_object* v___x_2500_; size_t v___x_2501_; size_t v___x_2502_; 
v___x_2500_ = l_Lean_Expr_app___override(v_b_2487_, v___y_2498_);
v___x_2501_ = ((size_t)1ULL);
v___x_2502_ = lean_usize_add(v_i_2486_, v___x_2501_);
v_i_2486_ = v___x_2502_;
v_b_2487_ = v___x_2500_;
goto _start;
}
else
{
lean_dec_ref(v_b_2487_);
lean_dec_ref(v_fs_2483_);
lean_dec_ref(v___x_2482_);
lean_dec_ref(v___x_2481_);
lean_dec(v___x_2480_);
struct lean_results_1 _res = {v___y_2498_, v___y_2499_};
return _res;
}
}
else
{
lean_dec_ref(v_b_2487_);
lean_dec_ref(v_fs_2483_);
lean_dec_ref(v___x_2482_);
lean_dec_ref(v___x_2481_);
lean_dec(v___x_2480_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2496_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2496_);
lean_dec_ref(v___x_2496_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2___boxed(lean_object* v___x_2505_, lean_object* v___x_2506_, lean_object* v___x_2507_, lean_object* v_fs_2508_, lean_object* v_as_2509_, lean_object* v_sz_2510_, lean_object* v_i_2511_, lean_object* v_b_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_){
_start:
{
size_t v_sz_boxed_2518_; size_t v_i_boxed_2519_; lean_object* v_res_2520_; 
v_sz_boxed_2518_ = lean_unbox_usize(v_sz_2510_);
lean_dec(v_sz_2510_);
v_i_boxed_2519_ = lean_unbox_usize(v_i_2511_);
lean_dec(v_i_2511_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2(v___x_2505_, v___x_2506_, v___x_2507_, v_fs_2508_, v_as_2509_, v_sz_boxed_2518_, v_i_boxed_2519_, v_b_2512_, v___y_2513_, v___y_2514_, v___y_2515_, v___y_2516_);
v_res_2520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2520_, 0, _res.v0);
}
lean_dec(v___y_2516_);
lean_dec_ref(v___y_2515_);
lean_dec(v___y_2514_);
lean_dec_ref(v___y_2513_);
lean_dec_ref(v_as_2509_);
return v_res_2520_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0(lean_object* v_a_2521_, lean_object* v___x_2522_, uint8_t v___x_2523_, lean_object* v_targs_2524_, lean_object* v_x_2525_, lean_object* v___y_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_){
_start:
{
lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___y_2533_; uint8_t v___y_2534_; 
v___x_2531_ = l_Lean_mkAppN(v_a_2521_, v_targs_2524_);
v___x_2532_ = l_Lean_mkAppN(v___x_2522_, v_targs_2524_);
{
struct lean_results_1 _res = l_Lean_Meta_mkPProd(v___x_2531_, v___x_2532_, v___y_2526_, v___y_2527_, v___y_2528_, v___y_2529_);
v___y_2533_ = _res.v0;
v___y_2534_ = _res.v1;
}
if (v___y_2534_ == 0)
{
uint8_t v___x_2535_; uint8_t v___x_2536_; 
v___x_2535_ = 0;
v___x_2536_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_targs_2524_, v___y_2533_, v___x_2535_, v___x_2523_, v___x_2535_, v___x_2523_, v___x_2536_, v___y_2526_, v___y_2527_, v___y_2528_, v___y_2529_);
}
else
{
struct lean_results_1 _res = {v___y_2533_, v___y_2534_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0___boxed(lean_object* v_a_2539_, lean_object* v___x_2540_, lean_object* v___x_2541_, lean_object* v_targs_2542_, lean_object* v_x_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_){
_start:
{
uint8_t v___x_32028__boxed_2549_; lean_object* v_res_2550_; 
v___x_32028__boxed_2549_ = lean_unbox(v___x_2541_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0(v_a_2539_, v___x_2540_, v___x_32028__boxed_2549_, v_targs_2542_, v_x_2543_, v___y_2544_, v___y_2545_, v___y_2546_, v___y_2547_);
v_res_2550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2550_, 0, _res.v0);
}
lean_dec(v___y_2547_);
lean_dec_ref(v___y_2546_);
lean_dec(v___y_2545_);
lean_dec_ref(v___y_2544_);
lean_dec_ref(v_x_2543_);
lean_dec_ref(v_targs_2542_);
return v_res_2550_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1(lean_object* v___x_2551_, lean_object* v___x_2552_, lean_object* v_as_2553_, size_t v_sz_2554_, size_t v_i_2555_, lean_object* v_b_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_){
_start:
{
uint8_t v___x_2562_; 
v___x_2562_ = lean_usize_dec_lt(v_i_2555_, v_sz_2554_);
if (v___x_2562_ == 0)
{
uint8_t v_tag_2563_; 
v_tag_2563_ = 0;
struct lean_results_1 _res = {v_b_2556_, v_tag_2563_};
return _res;
}
else
{
lean_object* v_snd_2564_; lean_object* v_fst_2565_; lean_object* v___x_2567_; uint8_t v_isShared_2568_; uint8_t v_isSharedCheck_2610_; 
v_snd_2564_ = lean_ctor_get(v_b_2556_, 1);
v_fst_2565_ = lean_ctor_get(v_b_2556_, 0);
v_isSharedCheck_2610_ = !lean_is_exclusive(v_b_2556_);
if (v_isSharedCheck_2610_ == 0)
{
v___x_2567_ = v_b_2556_;
v_isShared_2568_ = v_isSharedCheck_2610_;
goto v_resetjp_2566_;
}
else
{
lean_inc(v_snd_2564_);
lean_inc(v_fst_2565_);
lean_dec(v_b_2556_);
v___x_2567_ = lean_box(0);
v_isShared_2568_ = v_isSharedCheck_2610_;
goto v_resetjp_2566_;
}
v_resetjp_2566_:
{
lean_object* v_array_2569_; lean_object* v_start_2570_; lean_object* v_stop_2571_; uint8_t v___x_2572_; 
v_array_2569_ = lean_ctor_get(v_snd_2564_, 0);
v_start_2570_ = lean_ctor_get(v_snd_2564_, 1);
v_stop_2571_ = lean_ctor_get(v_snd_2564_, 2);
v___x_2572_ = lean_nat_dec_lt(v_start_2570_, v_stop_2571_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2574_; 
if (v_isShared_2568_ == 0)
{
v___x_2574_ = v___x_2567_;
goto v_reusejp_2573_;
}
else
{
lean_object* v_reuseFailAlloc_2576_; 
v_reuseFailAlloc_2576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2576_, 0, v_fst_2565_);
lean_ctor_set(v_reuseFailAlloc_2576_, 1, v_snd_2564_);
v___x_2574_ = v_reuseFailAlloc_2576_;
goto v_reusejp_2573_;
}
v_reusejp_2573_:
{
uint8_t v_tag_2575_; 
v_tag_2575_ = 0;
struct lean_results_1 _res = {v___x_2574_, v_tag_2575_};
return _res;
}
}
else
{
lean_object* v___x_2578_; uint8_t v_isShared_2579_; uint8_t v_isSharedCheck_2606_; 
lean_inc(v_stop_2571_);
lean_inc(v_start_2570_);
lean_inc_ref(v_array_2569_);
v_isSharedCheck_2606_ = !lean_is_exclusive(v_snd_2564_);
if (v_isSharedCheck_2606_ == 0)
{
lean_object* v_unused_2607_; lean_object* v_unused_2608_; lean_object* v_unused_2609_; 
v_unused_2607_ = lean_ctor_get(v_snd_2564_, 2);
lean_dec(v_unused_2607_);
v_unused_2608_ = lean_ctor_get(v_snd_2564_, 1);
lean_dec(v_unused_2608_);
v_unused_2609_ = lean_ctor_get(v_snd_2564_, 0);
lean_dec(v_unused_2609_);
v___x_2578_ = v_snd_2564_;
v_isShared_2579_ = v_isSharedCheck_2606_;
goto v_resetjp_2577_;
}
else
{
lean_dec(v_snd_2564_);
v___x_2578_ = lean_box(0);
v_isShared_2579_ = v_isSharedCheck_2606_;
goto v_resetjp_2577_;
}
v_resetjp_2577_:
{
uint8_t v___x_2580_; lean_object* v_a_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___f_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2588_; 
v___x_2580_ = lean_nat_dec_lt(v___x_2551_, v___x_2552_);
v_a_2581_ = lean_array_uget_borrowed(v_as_2553_, v_i_2555_);
v___x_2582_ = lean_array_fget_borrowed(v_array_2569_, v_start_2570_);
v___x_2583_ = lean_box(v___x_2580_);
lean_inc(v___x_2582_);
lean_inc(v_a_2581_);
v___f_2584_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0___boxed), 10, 3);
lean_closure_set(v___f_2584_, 0, v_a_2581_);
lean_closure_set(v___f_2584_, 1, v___x_2582_);
lean_closure_set(v___f_2584_, 2, v___x_2583_);
v___x_2585_ = lean_unsigned_to_nat(1u);
v___x_2586_ = lean_nat_add(v_start_2570_, v___x_2585_);
lean_dec(v_start_2570_);
if (v_isShared_2579_ == 0)
{
lean_ctor_set(v___x_2578_, 1, v___x_2586_);
v___x_2588_ = v___x_2578_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2605_; 
v_reuseFailAlloc_2605_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2605_, 0, v_array_2569_);
lean_ctor_set(v_reuseFailAlloc_2605_, 1, v___x_2586_);
lean_ctor_set(v_reuseFailAlloc_2605_, 2, v_stop_2571_);
v___x_2588_ = v_reuseFailAlloc_2605_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
lean_object* v___x_2589_; 
lean_inc(v_a_2581_);
v___x_2589_ = lean_infer_type(v_a_2581_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_);
if (lean_ptr_tag(v___x_2589_) == 0)
{
lean_object* v_a_2590_; uint8_t v___x_2591_; lean_object* v___y_2592_; uint8_t v___y_2593_; 
v_a_2590_ = lean_ctor_get(v___x_2589_, 0);
lean_inc(v_a_2590_);
lean_dec_ref_known(v___x_2589_, 1);
v___x_2591_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_2590_, v___f_2584_, v___x_2591_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_);
v___y_2592_ = _res.v0;
v___y_2593_ = _res.v1;
}
if (v___y_2593_ == 0)
{
lean_object* v___x_2594_; lean_object* v___x_2596_; 
v___x_2594_ = l_Lean_Expr_app___override(v_fst_2565_, v___y_2592_);
if (v_isShared_2568_ == 0)
{
lean_ctor_set(v___x_2567_, 1, v___x_2588_);
lean_ctor_set(v___x_2567_, 0, v___x_2594_);
v___x_2596_ = v___x_2567_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2601_; 
v_reuseFailAlloc_2601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2601_, 0, v___x_2594_);
lean_ctor_set(v_reuseFailAlloc_2601_, 1, v___x_2588_);
v___x_2596_ = v_reuseFailAlloc_2601_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
size_t v___x_2597_; size_t v___x_2598_; 
v___x_2597_ = ((size_t)1ULL);
v___x_2598_ = lean_usize_add(v_i_2555_, v___x_2597_);
v_i_2555_ = v___x_2598_;
v_b_2556_ = v___x_2596_;
goto _start;
}
}
else
{
uint8_t v_tag_2602_; 
lean_dec_ref(v___x_2588_);
lean_del_object(v___x_2567_);
lean_dec(v_fst_2565_);
v_tag_2602_ = 1;
struct lean_results_1 _res = {v___y_2592_, v_tag_2602_};
return _res;
}
}
else
{
lean_object* v_a_2603_; uint8_t v_tag_2604_; 
lean_dec_ref(v___x_2588_);
lean_dec_ref(v___f_2584_);
lean_del_object(v___x_2567_);
lean_dec(v_fst_2565_);
v_a_2603_ = lean_ctor_get(v___x_2589_, 0);
lean_inc(v_a_2603_);
lean_dec_ref_known(v___x_2589_, 1);
v_tag_2604_ = 1;
struct lean_results_1 _res = {v_a_2603_, v_tag_2604_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___boxed(lean_object* v___x_2611_, lean_object* v___x_2612_, lean_object* v_as_2613_, lean_object* v_sz_2614_, lean_object* v_i_2615_, lean_object* v_b_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_){
_start:
{
size_t v_sz_boxed_2622_; size_t v_i_boxed_2623_; lean_object* v_res_2624_; 
v_sz_boxed_2622_ = lean_unbox_usize(v_sz_2614_);
lean_dec(v_sz_2614_);
v_i_boxed_2623_ = lean_unbox_usize(v_i_2615_);
lean_dec(v_i_2615_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1(v___x_2611_, v___x_2612_, v_as_2613_, v_sz_boxed_2622_, v_i_boxed_2623_, v_b_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_);
v_res_2624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2624_, 0, _res.v0);
}
lean_dec(v___y_2620_);
lean_dec_ref(v___y_2619_);
lean_dec(v___y_2618_);
lean_dec_ref(v___y_2617_);
lean_dec_ref(v_as_2613_);
lean_dec(v___x_2612_);
lean_dec(v___x_2611_);
return v_res_2624_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3(lean_object* v_as_2625_, size_t v_sz_2626_, size_t v_i_2627_, lean_object* v_b_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_){
_start:
{
uint8_t v___x_2634_; 
v___x_2634_ = lean_usize_dec_lt(v_i_2627_, v_sz_2626_);
if (v___x_2634_ == 0)
{
uint8_t v_tag_2635_; 
v_tag_2635_ = 0;
struct lean_results_1 _res = {v_b_2628_, v_tag_2635_};
return _res;
}
else
{
lean_object* v_a_2636_; lean_object* v_toInductionSubgoal_2637_; lean_object* v_mvarId_2638_; uint8_t v___x_2639_; lean_object* v___x_2640_; lean_object* v___y_2641_; uint8_t v___y_2642_; 
v_a_2636_ = lean_array_uget_borrowed(v_as_2625_, v_i_2627_);
v_toInductionSubgoal_2637_ = lean_ctor_get(v_a_2636_, 0);
v_mvarId_2638_ = lean_ctor_get(v_toInductionSubgoal_2637_, 0);
v___x_2639_ = 0;
v___x_2640_ = lean_box(0);
lean_inc(v_mvarId_2638_);
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v_mvarId_2638_, v___x_2639_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_);
v___y_2641_ = _res.v0;
v___y_2642_ = _res.v1;
}
if (v___y_2642_ == 0)
{
size_t v___x_2643_; size_t v___x_2644_; 
lean_dec(v___y_2641_);
v___x_2643_ = ((size_t)1ULL);
v___x_2644_ = lean_usize_add(v_i_2627_, v___x_2643_);
v_i_2627_ = v___x_2644_;
v_b_2628_ = v___x_2640_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2641_, v___y_2642_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3___boxed(lean_object* v_as_2647_, lean_object* v_sz_2648_, lean_object* v_i_2649_, lean_object* v_b_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_){
_start:
{
size_t v_sz_boxed_2656_; size_t v_i_boxed_2657_; lean_object* v_res_2658_; 
v_sz_boxed_2656_ = lean_unbox_usize(v_sz_2648_);
lean_dec(v_sz_2648_);
v_i_boxed_2657_ = lean_unbox_usize(v_i_2649_);
lean_dec(v_i_2649_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3(v_as_2647_, v_sz_boxed_2656_, v_i_boxed_2657_, v_b_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_);
v_res_2658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2658_, 0, _res.v0);
}
lean_dec(v___y_2654_);
lean_dec_ref(v___y_2653_);
lean_dec(v___y_2652_);
lean_dec_ref(v___y_2651_);
lean_dec_ref(v_as_2647_);
return v_res_2658_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1(lean_object* v___x_2659_, lean_object* v_tail_2660_, lean_object* v_recName_2661_, lean_object* v___x_2662_, lean_object* v___x_2663_, lean_object* v___x_2664_, lean_object* v___x_2665_, lean_object* v___x_2666_, lean_object* v___x_2667_, lean_object* v___x_2668_, lean_object* v___x_2669_, lean_object* v___x_2670_, lean_object* v___x_2671_, lean_object* v___x_2672_, lean_object* v_val_2673_, uint8_t v___x_2674_, lean_object* v_brecOnGoName_2675_, lean_object* v_levelParams_2676_, lean_object* v___x_2677_, lean_object* v___x_2678_, lean_object* v_brecOnName_2679_, lean_object* v_brecOnEqName_2680_, lean_object* v_fs_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_){
_start:
{
lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; size_t v_sz_2691_; size_t v___x_2692_; lean_object* v___y_2693_; uint8_t v___y_2694_; 
lean_inc(v___x_2659_);
v___x_2687_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2687_, 0, v___x_2659_);
lean_ctor_set(v___x_2687_, 1, v_tail_2660_);
v___x_2688_ = l_Lean_Expr_const___override(v_recName_2661_, v___x_2687_);
v___x_2689_ = l_Lean_mkAppN(v___x_2688_, v___x_2662_);
v___x_2690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2690_, 0, v___x_2689_);
lean_ctor_set(v___x_2690_, 1, v___x_2663_);
v_sz_2691_ = lean_array_size(v___x_2664_);
v___x_2692_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1(v___x_2665_, v___x_2666_, v___x_2664_, v_sz_2691_, v___x_2692_, v___x_2690_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2693_ = _res.v0;
v___y_2694_ = _res.v1;
}
if (v___y_2694_ == 0)
{
lean_object* v_fst_2695_; lean_object* v___x_2697_; uint8_t v_isShared_2698_; uint8_t v_isSharedCheck_2962_; 
v_fst_2695_ = lean_ctor_get(v___y_2693_, 0);
v_isSharedCheck_2962_ = !lean_is_exclusive(v___y_2693_);
if (v_isSharedCheck_2962_ == 0)
{
lean_object* v_unused_2963_; 
v_unused_2963_ = lean_ctor_get(v___y_2693_, 1);
lean_dec(v_unused_2963_);
v___x_2697_ = v___y_2693_;
v_isShared_2698_ = v_isSharedCheck_2962_;
goto v_resetjp_2696_;
}
else
{
lean_inc(v_fst_2695_);
lean_dec(v___y_2693_);
v___x_2697_ = lean_box(0);
v_isShared_2698_ = v_isSharedCheck_2962_;
goto v_resetjp_2696_;
}
v_resetjp_2696_:
{
size_t v_sz_2699_; lean_object* v___y_2700_; uint8_t v___y_2701_; 
v_sz_2699_ = lean_array_size(v___x_2667_);
lean_inc_ref(v_fs_2681_);
lean_inc_ref(v___x_2668_);
lean_inc_ref(v___x_2664_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2(v___x_2659_, v___x_2664_, v___x_2668_, v_fs_2681_, v___x_2667_, v_sz_2699_, v___x_2692_, v_fst_2695_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2700_ = _res.v0;
v___y_2701_ = _res.v1;
}
if (v___y_2701_ == 0)
{
lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___y_2715_; uint8_t v___y_2716_; 
v___x_2702_ = l_Lean_mkAppN(v___y_2700_, v___x_2669_);
lean_inc_ref_n(v___x_2670_, 3);
v___x_2703_ = l_Lean_Expr_app___override(v___x_2702_, v___x_2670_);
v___x_2704_ = l_Array_append___redArg(v___x_2662_, v___x_2664_);
v___x_2705_ = l_Array_append___redArg(v___x_2704_, v___x_2669_);
v___x_2706_ = lean_mk_empty_array_with_capacity(v___x_2671_);
v___x_2707_ = lean_array_push(v___x_2706_, v___x_2670_);
v___x_2708_ = l_Array_append___redArg(v___x_2705_, v___x_2707_);
lean_dec_ref(v___x_2707_);
v___x_2709_ = l_Array_append___redArg(v___x_2708_, v_fs_2681_);
v___x_2710_ = lean_array_get(v___x_2672_, v___x_2664_, v_val_2673_);
lean_dec_ref(v___x_2664_);
v___x_2711_ = lean_array_push(v___x_2669_, v___x_2670_);
v___x_2712_ = l_Lean_mkAppN(v___x_2710_, v___x_2711_);
v___x_2713_ = lean_array_get(v___x_2672_, v___x_2668_, v_val_2673_);
lean_dec_ref(v___x_2668_);
v___x_2714_ = l_Lean_mkAppN(v___x_2713_, v___x_2711_);
lean_inc_ref(v___x_2712_);
{
struct lean_results_1 _res = l_Lean_Meta_mkPProd(v___x_2712_, v___x_2714_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2715_ = _res.v0;
v___y_2716_ = _res.v1;
}
if (v___y_2716_ == 0)
{
uint8_t v___x_2717_; uint8_t v___x_2718_; lean_object* v___y_2719_; uint8_t v___y_2720_; 
v___x_2717_ = 0;
v___x_2718_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_2709_, v___y_2715_, v___x_2717_, v___x_2674_, v___x_2674_, v___x_2718_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2719_ = _res.v0;
v___y_2720_ = _res.v1;
}
if (v___y_2720_ == 0)
{
lean_object* v___y_2721_; uint8_t v___y_2722_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2709_, v___x_2703_, v___x_2717_, v___x_2674_, v___x_2717_, v___x_2674_, v___x_2718_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2721_ = _res.v0;
v___y_2722_ = _res.v1;
}
if (v___y_2722_ == 0)
{
lean_object* v___x_2723_; lean_object* v___y_2724_; uint8_t v___y_2725_; lean_object* v___x_2726_; lean_object* v___y_2727_; uint8_t v___y_2728_; 
v___x_2723_ = lean_box(1);
lean_inc(v_levelParams_2676_);
lean_inc(v_brecOnGoName_2675_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(v_brecOnGoName_2675_, v_levelParams_2676_, v___y_2719_, v___y_2721_, v___x_2723_, v___y_2685_);
v___y_2724_ = _res.v0;
v___y_2725_ = _res.v1;
}
lean_inc(v___y_2724_);
v___x_2726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2726_, 0, v___y_2724_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2726_, v___x_2717_, v___y_2684_, v___y_2685_);
v___y_2727_ = _res.v0;
v___y_2728_ = _res.v1;
}
if (v___y_2728_ == 0)
{
lean_object* v_toConstantVal_2729_; lean_object* v_name_2730_; lean_object* v___x_2732_; uint8_t v_isShared_2733_; uint8_t v_isSharedCheck_2955_; 
lean_dec(v___y_2727_);
v_toConstantVal_2729_ = lean_ctor_get(v___y_2724_, 0);
lean_inc_ref(v_toConstantVal_2729_);
lean_dec(v___y_2724_);
v_name_2730_ = lean_ctor_get(v_toConstantVal_2729_, 0);
v_isSharedCheck_2955_ = !lean_is_exclusive(v_toConstantVal_2729_);
if (v_isSharedCheck_2955_ == 0)
{
lean_object* v_unused_2956_; lean_object* v_unused_2957_; 
v_unused_2956_ = lean_ctor_get(v_toConstantVal_2729_, 2);
lean_dec(v_unused_2956_);
v_unused_2957_ = lean_ctor_get(v_toConstantVal_2729_, 1);
lean_dec(v_unused_2957_);
v___x_2732_ = v_toConstantVal_2729_;
v_isShared_2733_ = v_isSharedCheck_2955_;
goto v_resetjp_2731_;
}
else
{
lean_inc(v_name_2730_);
lean_dec(v_toConstantVal_2729_);
v___x_2732_ = lean_box(0);
v_isShared_2733_ = v_isSharedCheck_2955_;
goto v_resetjp_2731_;
}
v_resetjp_2731_:
{
lean_object* v___y_2734_; uint8_t v___y_2735_; lean_object* v___x_2736_; lean_object* v_env_2737_; lean_object* v_nextMacroScope_2738_; lean_object* v_ngen_2739_; lean_object* v_auxDeclNGen_2740_; lean_object* v_traceState_2741_; lean_object* v_recordedDeps_2742_; lean_object* v_messages_2743_; lean_object* v_infoState_2744_; lean_object* v_snapshotTasks_2745_; lean_object* v___x_2747_; uint8_t v_isShared_2748_; uint8_t v_isSharedCheck_2953_; 
lean_inc(v_name_2730_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(v_name_2730_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2734_ = _res.v0;
v___y_2735_ = _res.v1;
}
lean_dec(v___y_2734_);
v___x_2736_ = lean_st_ref_take(v___y_2685_);
v_env_2737_ = lean_ctor_get(v___x_2736_, 0);
v_nextMacroScope_2738_ = lean_ctor_get(v___x_2736_, 1);
v_ngen_2739_ = lean_ctor_get(v___x_2736_, 2);
v_auxDeclNGen_2740_ = lean_ctor_get(v___x_2736_, 3);
v_traceState_2741_ = lean_ctor_get(v___x_2736_, 4);
v_recordedDeps_2742_ = lean_ctor_get(v___x_2736_, 6);
v_messages_2743_ = lean_ctor_get(v___x_2736_, 7);
v_infoState_2744_ = lean_ctor_get(v___x_2736_, 8);
v_snapshotTasks_2745_ = lean_ctor_get(v___x_2736_, 9);
v_isSharedCheck_2953_ = !lean_is_exclusive(v___x_2736_);
if (v_isSharedCheck_2953_ == 0)
{
lean_object* v_unused_2954_; 
v_unused_2954_ = lean_ctor_get(v___x_2736_, 5);
lean_dec(v_unused_2954_);
v___x_2747_ = v___x_2736_;
v_isShared_2748_ = v_isSharedCheck_2953_;
goto v_resetjp_2746_;
}
else
{
lean_inc(v_snapshotTasks_2745_);
lean_inc(v_infoState_2744_);
lean_inc(v_messages_2743_);
lean_inc(v_recordedDeps_2742_);
lean_inc(v_traceState_2741_);
lean_inc(v_auxDeclNGen_2740_);
lean_inc(v_ngen_2739_);
lean_inc(v_nextMacroScope_2738_);
lean_inc(v_env_2737_);
lean_dec(v___x_2736_);
v___x_2747_ = lean_box(0);
v_isShared_2748_ = v_isSharedCheck_2953_;
goto v_resetjp_2746_;
}
v_resetjp_2746_:
{
lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2753_; 
v___x_2749_ = l_Lean_addProtected(v_env_2737_, v_name_2730_);
v___x_2750_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0);
v___x_2751_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1);
if (v_isShared_2748_ == 0)
{
lean_ctor_set(v___x_2747_, 5, v___x_2751_);
lean_ctor_set(v___x_2747_, 0, v___x_2749_);
v___x_2753_ = v___x_2747_;
goto v_reusejp_2752_;
}
else
{
lean_object* v_reuseFailAlloc_2952_; 
v_reuseFailAlloc_2952_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2952_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_2952_, 1, v_nextMacroScope_2738_);
lean_ctor_set(v_reuseFailAlloc_2952_, 2, v_ngen_2739_);
lean_ctor_set(v_reuseFailAlloc_2952_, 3, v_auxDeclNGen_2740_);
lean_ctor_set(v_reuseFailAlloc_2952_, 4, v_traceState_2741_);
lean_ctor_set(v_reuseFailAlloc_2952_, 5, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2952_, 6, v_recordedDeps_2742_);
lean_ctor_set(v_reuseFailAlloc_2952_, 7, v_messages_2743_);
lean_ctor_set(v_reuseFailAlloc_2952_, 8, v_infoState_2744_);
lean_ctor_set(v_reuseFailAlloc_2952_, 9, v_snapshotTasks_2745_);
v___x_2753_ = v_reuseFailAlloc_2952_;
goto v_reusejp_2752_;
}
v_reusejp_2752_:
{
lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v_mctx_2756_; lean_object* v_zetaDeltaFVarIds_2757_; lean_object* v_postponed_2758_; lean_object* v_diag_2759_; lean_object* v___x_2761_; uint8_t v_isShared_2762_; uint8_t v_isSharedCheck_2950_; 
v___x_2754_ = lean_st_ref_put(v___y_2685_, v___x_2753_);
v___x_2755_ = lean_st_ref_take(v___y_2683_);
v_mctx_2756_ = lean_ctor_get(v___x_2755_, 0);
v_zetaDeltaFVarIds_2757_ = lean_ctor_get(v___x_2755_, 2);
v_postponed_2758_ = lean_ctor_get(v___x_2755_, 3);
v_diag_2759_ = lean_ctor_get(v___x_2755_, 4);
v_isSharedCheck_2950_ = !lean_is_exclusive(v___x_2755_);
if (v_isSharedCheck_2950_ == 0)
{
lean_object* v_unused_2951_; 
v_unused_2951_ = lean_ctor_get(v___x_2755_, 1);
lean_dec(v_unused_2951_);
v___x_2761_ = v___x_2755_;
v_isShared_2762_ = v_isSharedCheck_2950_;
goto v_resetjp_2760_;
}
else
{
lean_inc(v_diag_2759_);
lean_inc(v_postponed_2758_);
lean_inc(v_zetaDeltaFVarIds_2757_);
lean_inc(v_mctx_2756_);
lean_dec(v___x_2755_);
v___x_2761_ = lean_box(0);
v_isShared_2762_ = v_isSharedCheck_2950_;
goto v_resetjp_2760_;
}
v_resetjp_2760_:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2766_; 
v___x_2763_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2);
v___x_2764_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3);
lean_inc(v___x_2677_);
if (v_isShared_2733_ == 0)
{
lean_ctor_set(v___x_2732_, 2, v___x_2677_);
lean_ctor_set(v___x_2732_, 1, v___x_2750_);
lean_ctor_set(v___x_2732_, 0, v___x_2750_);
v___x_2766_ = v___x_2732_;
goto v_reusejp_2765_;
}
else
{
lean_object* v_reuseFailAlloc_2949_; 
v_reuseFailAlloc_2949_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2949_, 0, v___x_2750_);
lean_ctor_set(v_reuseFailAlloc_2949_, 1, v___x_2750_);
lean_ctor_set(v_reuseFailAlloc_2949_, 2, v___x_2677_);
v___x_2766_ = v_reuseFailAlloc_2949_;
goto v_reusejp_2765_;
}
v_reusejp_2765_:
{
lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2771_; 
v___x_2767_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0);
v___x_2768_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5);
v___x_2769_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2769_, 0, v___x_2763_);
lean_ctor_set(v___x_2769_, 1, v___x_2750_);
lean_ctor_set(v___x_2769_, 2, v___x_2764_);
lean_ctor_set(v___x_2769_, 3, v___x_2750_);
lean_ctor_set(v___x_2769_, 4, v___x_2750_);
lean_ctor_set(v___x_2769_, 5, v___x_2750_);
lean_ctor_set(v___x_2769_, 6, v___x_2766_);
lean_ctor_set(v___x_2769_, 7, v___x_2768_);
lean_ctor_set(v___x_2769_, 8, v___x_2767_);
lean_inc_ref(v___x_2769_);
if (v_isShared_2762_ == 0)
{
lean_ctor_set(v___x_2761_, 1, v___x_2769_);
v___x_2771_ = v___x_2761_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v_mctx_2756_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v___x_2769_);
lean_ctor_set(v_reuseFailAlloc_2948_, 2, v_zetaDeltaFVarIds_2757_);
lean_ctor_set(v_reuseFailAlloc_2948_, 3, v_postponed_2758_);
lean_ctor_set(v_reuseFailAlloc_2948_, 4, v_diag_2759_);
v___x_2771_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___y_2775_; uint8_t v___y_2776_; 
v___x_2772_ = lean_st_ref_put(v___y_2683_, v___x_2771_);
lean_inc(v___x_2678_);
v___x_2773_ = l_Lean_Expr_const___override(v_brecOnGoName_2675_, v___x_2678_);
v___x_2774_ = l_Lean_mkAppN(v___x_2773_, v___x_2709_);
lean_inc_ref(v___x_2774_);
{
struct lean_results_1 _res = l_Lean_Meta_mkPProdFstM(v___x_2774_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2775_ = _res.v0;
v___y_2776_ = _res.v1;
}
if (v___y_2776_ == 0)
{
lean_object* v___y_2777_; uint8_t v___y_2778_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2709_, v___y_2775_, v___x_2717_, v___x_2674_, v___x_2717_, v___x_2674_, v___x_2718_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2777_ = _res.v0;
v___y_2778_ = _res.v1;
}
if (v___y_2778_ == 0)
{
lean_object* v___y_2779_; uint8_t v___y_2780_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_2709_, v___x_2712_, v___x_2717_, v___x_2674_, v___x_2674_, v___x_2718_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2779_ = _res.v0;
v___y_2780_ = _res.v1;
}
if (v___y_2780_ == 0)
{
lean_object* v___y_2781_; uint8_t v___y_2782_; lean_object* v___x_2783_; lean_object* v___y_2784_; uint8_t v___y_2785_; 
lean_inc(v_levelParams_2676_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(v_brecOnName_2679_, v_levelParams_2676_, v___y_2779_, v___y_2777_, v___x_2723_, v___y_2685_);
v___y_2781_ = _res.v0;
v___y_2782_ = _res.v1;
}
lean_inc(v___y_2781_);
v___x_2783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2783_, 0, v___y_2781_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2783_, v___x_2717_, v___y_2684_, v___y_2685_);
v___y_2784_ = _res.v0;
v___y_2785_ = _res.v1;
}
if (v___y_2785_ == 0)
{
lean_object* v_toConstantVal_2786_; lean_object* v_name_2787_; lean_object* v___x_2789_; uint8_t v_isShared_2790_; uint8_t v_isSharedCheck_2942_; 
lean_dec(v___y_2784_);
v_toConstantVal_2786_ = lean_ctor_get(v___y_2781_, 0);
lean_inc_ref(v_toConstantVal_2786_);
lean_dec(v___y_2781_);
v_name_2787_ = lean_ctor_get(v_toConstantVal_2786_, 0);
v_isSharedCheck_2942_ = !lean_is_exclusive(v_toConstantVal_2786_);
if (v_isSharedCheck_2942_ == 0)
{
lean_object* v_unused_2943_; lean_object* v_unused_2944_; 
v_unused_2943_ = lean_ctor_get(v_toConstantVal_2786_, 2);
lean_dec(v_unused_2943_);
v_unused_2944_ = lean_ctor_get(v_toConstantVal_2786_, 1);
lean_dec(v_unused_2944_);
v___x_2789_ = v_toConstantVal_2786_;
v_isShared_2790_ = v_isSharedCheck_2942_;
goto v_resetjp_2788_;
}
else
{
lean_inc(v_name_2787_);
lean_dec(v_toConstantVal_2786_);
v___x_2789_ = lean_box(0);
v_isShared_2790_ = v_isSharedCheck_2942_;
goto v_resetjp_2788_;
}
v_resetjp_2788_:
{
lean_object* v___y_2791_; uint8_t v___y_2792_; lean_object* v___x_2793_; lean_object* v_env_2794_; lean_object* v_nextMacroScope_2795_; lean_object* v_ngen_2796_; lean_object* v_auxDeclNGen_2797_; lean_object* v_traceState_2798_; lean_object* v_recordedDeps_2799_; lean_object* v_messages_2800_; lean_object* v_infoState_2801_; lean_object* v_snapshotTasks_2802_; lean_object* v___x_2804_; uint8_t v_isShared_2805_; uint8_t v_isSharedCheck_2940_; 
lean_inc(v_name_2787_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(v_name_2787_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2791_ = _res.v0;
v___y_2792_ = _res.v1;
}
lean_dec(v___y_2791_);
v___x_2793_ = lean_st_ref_take(v___y_2685_);
v_env_2794_ = lean_ctor_get(v___x_2793_, 0);
v_nextMacroScope_2795_ = lean_ctor_get(v___x_2793_, 1);
v_ngen_2796_ = lean_ctor_get(v___x_2793_, 2);
v_auxDeclNGen_2797_ = lean_ctor_get(v___x_2793_, 3);
v_traceState_2798_ = lean_ctor_get(v___x_2793_, 4);
v_recordedDeps_2799_ = lean_ctor_get(v___x_2793_, 6);
v_messages_2800_ = lean_ctor_get(v___x_2793_, 7);
v_infoState_2801_ = lean_ctor_get(v___x_2793_, 8);
v_snapshotTasks_2802_ = lean_ctor_get(v___x_2793_, 9);
v_isSharedCheck_2940_ = !lean_is_exclusive(v___x_2793_);
if (v_isSharedCheck_2940_ == 0)
{
lean_object* v_unused_2941_; 
v_unused_2941_ = lean_ctor_get(v___x_2793_, 5);
lean_dec(v_unused_2941_);
v___x_2804_ = v___x_2793_;
v_isShared_2805_ = v_isSharedCheck_2940_;
goto v_resetjp_2803_;
}
else
{
lean_inc(v_snapshotTasks_2802_);
lean_inc(v_infoState_2801_);
lean_inc(v_messages_2800_);
lean_inc(v_recordedDeps_2799_);
lean_inc(v_traceState_2798_);
lean_inc(v_auxDeclNGen_2797_);
lean_inc(v_ngen_2796_);
lean_inc(v_nextMacroScope_2795_);
lean_inc(v_env_2794_);
lean_dec(v___x_2793_);
v___x_2804_ = lean_box(0);
v_isShared_2805_ = v_isSharedCheck_2940_;
goto v_resetjp_2803_;
}
v_resetjp_2803_:
{
lean_object* v___x_2806_; lean_object* v___x_2808_; 
lean_inc(v_name_2787_);
v___x_2806_ = l_Lean_markAuxRecursor(v_env_2794_, v_name_2787_);
if (v_isShared_2805_ == 0)
{
lean_ctor_set(v___x_2804_, 5, v___x_2751_);
lean_ctor_set(v___x_2804_, 0, v___x_2806_);
v___x_2808_ = v___x_2804_;
goto v_reusejp_2807_;
}
else
{
lean_object* v_reuseFailAlloc_2939_; 
v_reuseFailAlloc_2939_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2939_, 0, v___x_2806_);
lean_ctor_set(v_reuseFailAlloc_2939_, 1, v_nextMacroScope_2795_);
lean_ctor_set(v_reuseFailAlloc_2939_, 2, v_ngen_2796_);
lean_ctor_set(v_reuseFailAlloc_2939_, 3, v_auxDeclNGen_2797_);
lean_ctor_set(v_reuseFailAlloc_2939_, 4, v_traceState_2798_);
lean_ctor_set(v_reuseFailAlloc_2939_, 5, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2939_, 6, v_recordedDeps_2799_);
lean_ctor_set(v_reuseFailAlloc_2939_, 7, v_messages_2800_);
lean_ctor_set(v_reuseFailAlloc_2939_, 8, v_infoState_2801_);
lean_ctor_set(v_reuseFailAlloc_2939_, 9, v_snapshotTasks_2802_);
v___x_2808_ = v_reuseFailAlloc_2939_;
goto v_reusejp_2807_;
}
v_reusejp_2807_:
{
lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v_mctx_2811_; lean_object* v_zetaDeltaFVarIds_2812_; lean_object* v_postponed_2813_; lean_object* v_diag_2814_; lean_object* v___x_2816_; uint8_t v_isShared_2817_; uint8_t v_isSharedCheck_2937_; 
v___x_2809_ = lean_st_ref_put(v___y_2685_, v___x_2808_);
v___x_2810_ = lean_st_ref_take(v___y_2683_);
v_mctx_2811_ = lean_ctor_get(v___x_2810_, 0);
v_zetaDeltaFVarIds_2812_ = lean_ctor_get(v___x_2810_, 2);
v_postponed_2813_ = lean_ctor_get(v___x_2810_, 3);
v_diag_2814_ = lean_ctor_get(v___x_2810_, 4);
v_isSharedCheck_2937_ = !lean_is_exclusive(v___x_2810_);
if (v_isSharedCheck_2937_ == 0)
{
lean_object* v_unused_2938_; 
v_unused_2938_ = lean_ctor_get(v___x_2810_, 1);
lean_dec(v_unused_2938_);
v___x_2816_ = v___x_2810_;
v_isShared_2817_ = v_isSharedCheck_2937_;
goto v_resetjp_2815_;
}
else
{
lean_inc(v_diag_2814_);
lean_inc(v_postponed_2813_);
lean_inc(v_zetaDeltaFVarIds_2812_);
lean_inc(v_mctx_2811_);
lean_dec(v___x_2810_);
v___x_2816_ = lean_box(0);
v_isShared_2817_ = v_isSharedCheck_2937_;
goto v_resetjp_2815_;
}
v_resetjp_2815_:
{
lean_object* v___x_2819_; 
lean_inc_ref(v___x_2769_);
if (v_isShared_2817_ == 0)
{
lean_ctor_set(v___x_2816_, 1, v___x_2769_);
v___x_2819_ = v___x_2816_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2936_; 
v_reuseFailAlloc_2936_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2936_, 0, v_mctx_2811_);
lean_ctor_set(v_reuseFailAlloc_2936_, 1, v___x_2769_);
lean_ctor_set(v_reuseFailAlloc_2936_, 2, v_zetaDeltaFVarIds_2812_);
lean_ctor_set(v_reuseFailAlloc_2936_, 3, v_postponed_2813_);
lean_ctor_set(v_reuseFailAlloc_2936_, 4, v_diag_2814_);
v___x_2819_ = v_reuseFailAlloc_2936_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v_env_2822_; lean_object* v_nextMacroScope_2823_; lean_object* v_ngen_2824_; lean_object* v_auxDeclNGen_2825_; lean_object* v_traceState_2826_; lean_object* v_recordedDeps_2827_; lean_object* v_messages_2828_; lean_object* v_infoState_2829_; lean_object* v_snapshotTasks_2830_; lean_object* v___x_2832_; uint8_t v_isShared_2833_; uint8_t v_isSharedCheck_2934_; 
v___x_2820_ = lean_st_ref_put(v___y_2683_, v___x_2819_);
v___x_2821_ = lean_st_ref_take(v___y_2685_);
v_env_2822_ = lean_ctor_get(v___x_2821_, 0);
v_nextMacroScope_2823_ = lean_ctor_get(v___x_2821_, 1);
v_ngen_2824_ = lean_ctor_get(v___x_2821_, 2);
v_auxDeclNGen_2825_ = lean_ctor_get(v___x_2821_, 3);
v_traceState_2826_ = lean_ctor_get(v___x_2821_, 4);
v_recordedDeps_2827_ = lean_ctor_get(v___x_2821_, 6);
v_messages_2828_ = lean_ctor_get(v___x_2821_, 7);
v_infoState_2829_ = lean_ctor_get(v___x_2821_, 8);
v_snapshotTasks_2830_ = lean_ctor_get(v___x_2821_, 9);
v_isSharedCheck_2934_ = !lean_is_exclusive(v___x_2821_);
if (v_isSharedCheck_2934_ == 0)
{
lean_object* v_unused_2935_; 
v_unused_2935_ = lean_ctor_get(v___x_2821_, 5);
lean_dec(v_unused_2935_);
v___x_2832_ = v___x_2821_;
v_isShared_2833_ = v_isSharedCheck_2934_;
goto v_resetjp_2831_;
}
else
{
lean_inc(v_snapshotTasks_2830_);
lean_inc(v_infoState_2829_);
lean_inc(v_messages_2828_);
lean_inc(v_recordedDeps_2827_);
lean_inc(v_traceState_2826_);
lean_inc(v_auxDeclNGen_2825_);
lean_inc(v_ngen_2824_);
lean_inc(v_nextMacroScope_2823_);
lean_inc(v_env_2822_);
lean_dec(v___x_2821_);
v___x_2832_ = lean_box(0);
v_isShared_2833_ = v_isSharedCheck_2934_;
goto v_resetjp_2831_;
}
v_resetjp_2831_:
{
lean_object* v___x_2834_; lean_object* v___x_2836_; 
lean_inc(v_name_2787_);
v___x_2834_ = l_Lean_addProtected(v_env_2822_, v_name_2787_);
if (v_isShared_2833_ == 0)
{
lean_ctor_set(v___x_2832_, 5, v___x_2751_);
lean_ctor_set(v___x_2832_, 0, v___x_2834_);
v___x_2836_ = v___x_2832_;
goto v_reusejp_2835_;
}
else
{
lean_object* v_reuseFailAlloc_2933_; 
v_reuseFailAlloc_2933_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2933_, 0, v___x_2834_);
lean_ctor_set(v_reuseFailAlloc_2933_, 1, v_nextMacroScope_2823_);
lean_ctor_set(v_reuseFailAlloc_2933_, 2, v_ngen_2824_);
lean_ctor_set(v_reuseFailAlloc_2933_, 3, v_auxDeclNGen_2825_);
lean_ctor_set(v_reuseFailAlloc_2933_, 4, v_traceState_2826_);
lean_ctor_set(v_reuseFailAlloc_2933_, 5, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2933_, 6, v_recordedDeps_2827_);
lean_ctor_set(v_reuseFailAlloc_2933_, 7, v_messages_2828_);
lean_ctor_set(v_reuseFailAlloc_2933_, 8, v_infoState_2829_);
lean_ctor_set(v_reuseFailAlloc_2933_, 9, v_snapshotTasks_2830_);
v___x_2836_ = v_reuseFailAlloc_2933_;
goto v_reusejp_2835_;
}
v_reusejp_2835_:
{
lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v_mctx_2839_; lean_object* v_zetaDeltaFVarIds_2840_; lean_object* v_postponed_2841_; lean_object* v_diag_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2931_; 
v___x_2837_ = lean_st_ref_put(v___y_2685_, v___x_2836_);
v___x_2838_ = lean_st_ref_take(v___y_2683_);
v_mctx_2839_ = lean_ctor_get(v___x_2838_, 0);
v_zetaDeltaFVarIds_2840_ = lean_ctor_get(v___x_2838_, 2);
v_postponed_2841_ = lean_ctor_get(v___x_2838_, 3);
v_diag_2842_ = lean_ctor_get(v___x_2838_, 4);
v_isSharedCheck_2931_ = !lean_is_exclusive(v___x_2838_);
if (v_isSharedCheck_2931_ == 0)
{
lean_object* v_unused_2932_; 
v_unused_2932_ = lean_ctor_get(v___x_2838_, 1);
lean_dec(v_unused_2932_);
v___x_2844_ = v___x_2838_;
v_isShared_2845_ = v_isSharedCheck_2931_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_diag_2842_);
lean_inc(v_postponed_2841_);
lean_inc(v_zetaDeltaFVarIds_2840_);
lean_inc(v_mctx_2839_);
lean_dec(v___x_2838_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2931_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v___x_2847_; 
lean_inc_ref(v___x_2769_);
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 1, v___x_2769_);
v___x_2847_ = v___x_2844_;
goto v_reusejp_2846_;
}
else
{
lean_object* v_reuseFailAlloc_2930_; 
v_reuseFailAlloc_2930_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2930_, 0, v_mctx_2839_);
lean_ctor_set(v_reuseFailAlloc_2930_, 1, v___x_2769_);
lean_ctor_set(v_reuseFailAlloc_2930_, 2, v_zetaDeltaFVarIds_2840_);
lean_ctor_set(v_reuseFailAlloc_2930_, 3, v_postponed_2841_);
lean_ctor_set(v_reuseFailAlloc_2930_, 4, v_diag_2842_);
v___x_2847_ = v_reuseFailAlloc_2930_;
goto v_reusejp_2846_;
}
v_reusejp_2846_:
{
lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___y_2853_; uint8_t v___y_2854_; 
v___x_2848_ = lean_st_ref_put(v___y_2683_, v___x_2847_);
v___x_2849_ = l_Lean_Expr_const___override(v_name_2787_, v___x_2678_);
v___x_2850_ = l_Lean_mkAppN(v___x_2849_, v___x_2709_);
v___x_2851_ = lean_array_get(v___x_2672_, v_fs_2681_, v_val_2673_);
lean_dec_ref(v_fs_2681_);
v___x_2852_ = l_Lean_mkAppN(v___x_2851_, v___x_2711_);
lean_dec_ref(v___x_2711_);
{
struct lean_results_1 _res = l_Lean_Meta_mkPProdSndM(v___x_2774_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2853_ = _res.v0;
v___y_2854_ = _res.v1;
}
if (v___y_2854_ == 0)
{
lean_object* v___x_2855_; lean_object* v___y_2856_; uint8_t v___y_2857_; 
v___x_2855_ = l_Lean_Expr_app___override(v___x_2852_, v___y_2853_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_2850_, v___x_2855_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2856_ = _res.v0;
v___y_2857_ = _res.v1;
}
if (v___y_2857_ == 0)
{
lean_object* v___x_2858_; lean_object* v___y_2859_; uint8_t v___y_2860_; 
v___x_2858_ = lean_box(0);
lean_inc(v___y_2856_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_2856_, v___x_2858_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2859_ = _res.v0;
v___y_2860_ = _res.v1;
}
if (v___y_2860_ == 0)
{
lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___y_2865_; uint8_t v___y_2866_; 
v___x_2861_ = l_Lean_Expr_mvarId_x21(v___y_2859_);
v___x_2862_ = l_Lean_Expr_fvarId_x21(v___x_2670_);
lean_dec_ref(v___x_2670_);
v___x_2863_ = lean_mk_empty_array_with_capacity(v___x_2677_);
lean_dec(v___x_2677_);
v___x_2864_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MVarId_cases(v___x_2861_, v___x_2862_, v___x_2863_, v___x_2717_, v___x_2864_, v___x_2717_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2865_ = _res.v0;
v___y_2866_ = _res.v1;
}
if (v___y_2866_ == 0)
{
lean_object* v___x_2867_; size_t v_sz_2868_; lean_object* v___y_2869_; uint8_t v___y_2870_; 
v___x_2867_ = lean_box(0);
v_sz_2868_ = lean_array_size(v___y_2865_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3(v___y_2865_, v_sz_2868_, v___x_2692_, v___x_2867_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2869_ = _res.v0;
v___y_2870_ = _res.v1;
}
lean_dec(v___y_2865_);
if (v___y_2870_ == 0)
{
lean_object* v___y_2871_; uint8_t v___y_2872_; lean_object* v___y_2873_; uint8_t v___y_2874_; 
lean_dec(v___y_2869_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg(v___y_2859_, v___y_2683_);
v___y_2871_ = _res.v0;
v___y_2872_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_2709_, v___y_2856_, v___x_2717_, v___x_2674_, v___x_2674_, v___x_2718_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2873_ = _res.v0;
v___y_2874_ = _res.v1;
}
if (v___y_2874_ == 0)
{
lean_object* v___y_2875_; uint8_t v___y_2876_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2709_, v___y_2871_, v___x_2717_, v___x_2674_, v___x_2717_, v___x_2674_, v___x_2718_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
v___y_2875_ = _res.v0;
v___y_2876_ = _res.v1;
}
lean_dec_ref(v___x_2709_);
if (v___y_2876_ == 0)
{
lean_object* v___x_2878_; 
lean_inc(v_brecOnEqName_2680_);
if (v_isShared_2790_ == 0)
{
lean_ctor_set(v___x_2789_, 2, v___y_2873_);
lean_ctor_set(v___x_2789_, 1, v_levelParams_2676_);
lean_ctor_set(v___x_2789_, 0, v_brecOnEqName_2680_);
v___x_2878_ = v___x_2789_;
goto v_reusejp_2877_;
}
else
{
lean_object* v_reuseFailAlloc_2923_; 
v_reuseFailAlloc_2923_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2923_, 0, v_brecOnEqName_2680_);
lean_ctor_set(v_reuseFailAlloc_2923_, 1, v_levelParams_2676_);
lean_ctor_set(v_reuseFailAlloc_2923_, 2, v___y_2873_);
v___x_2878_ = v_reuseFailAlloc_2923_;
goto v_reusejp_2877_;
}
v_reusejp_2877_:
{
lean_object* v___x_2879_; lean_object* v___x_2881_; 
v___x_2879_ = lean_box(0);
lean_inc(v_brecOnEqName_2680_);
if (v_isShared_2698_ == 0)
{
lean_ctor_set_tag(v___x_2697_, 1);
lean_ctor_set(v___x_2697_, 1, v___x_2879_);
lean_ctor_set(v___x_2697_, 0, v_brecOnEqName_2680_);
v___x_2881_ = v___x_2697_;
goto v_reusejp_2880_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v_brecOnEqName_2680_);
lean_ctor_set(v_reuseFailAlloc_2922_, 1, v___x_2879_);
v___x_2881_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2880_;
}
v_reusejp_2880_:
{
lean_object* v___x_2882_; lean_object* v___y_2883_; uint8_t v___y_2884_; lean_object* v___y_2885_; uint8_t v___y_2886_; 
v___x_2882_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2882_, 0, v___x_2878_);
lean_ctor_set(v___x_2882_, 1, v___y_2875_);
lean_ctor_set(v___x_2882_, 2, v___x_2881_);
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg(v___x_2882_, v___y_2685_);
v___y_2883_ = _res.v0;
v___y_2884_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_addDecl(v___y_2883_, v___x_2717_, v___y_2684_, v___y_2685_);
v___y_2885_ = _res.v0;
v___y_2886_ = _res.v1;
}
if (v___y_2886_ == 0)
{
lean_object* v___x_2887_; lean_object* v_env_2888_; lean_object* v_nextMacroScope_2889_; lean_object* v_ngen_2890_; lean_object* v_auxDeclNGen_2891_; lean_object* v_traceState_2892_; lean_object* v_recordedDeps_2893_; lean_object* v_messages_2894_; lean_object* v_infoState_2895_; lean_object* v_snapshotTasks_2896_; lean_object* v___x_2898_; uint8_t v_isShared_2899_; uint8_t v_isSharedCheck_2920_; 
lean_dec(v___y_2885_);
v___x_2887_ = lean_st_ref_take(v___y_2685_);
v_env_2888_ = lean_ctor_get(v___x_2887_, 0);
v_nextMacroScope_2889_ = lean_ctor_get(v___x_2887_, 1);
v_ngen_2890_ = lean_ctor_get(v___x_2887_, 2);
v_auxDeclNGen_2891_ = lean_ctor_get(v___x_2887_, 3);
v_traceState_2892_ = lean_ctor_get(v___x_2887_, 4);
v_recordedDeps_2893_ = lean_ctor_get(v___x_2887_, 6);
v_messages_2894_ = lean_ctor_get(v___x_2887_, 7);
v_infoState_2895_ = lean_ctor_get(v___x_2887_, 8);
v_snapshotTasks_2896_ = lean_ctor_get(v___x_2887_, 9);
v_isSharedCheck_2920_ = !lean_is_exclusive(v___x_2887_);
if (v_isSharedCheck_2920_ == 0)
{
lean_object* v_unused_2921_; 
v_unused_2921_ = lean_ctor_get(v___x_2887_, 5);
lean_dec(v_unused_2921_);
v___x_2898_ = v___x_2887_;
v_isShared_2899_ = v_isSharedCheck_2920_;
goto v_resetjp_2897_;
}
else
{
lean_inc(v_snapshotTasks_2896_);
lean_inc(v_infoState_2895_);
lean_inc(v_messages_2894_);
lean_inc(v_recordedDeps_2893_);
lean_inc(v_traceState_2892_);
lean_inc(v_auxDeclNGen_2891_);
lean_inc(v_ngen_2890_);
lean_inc(v_nextMacroScope_2889_);
lean_inc(v_env_2888_);
lean_dec(v___x_2887_);
v___x_2898_ = lean_box(0);
v_isShared_2899_ = v_isSharedCheck_2920_;
goto v_resetjp_2897_;
}
v_resetjp_2897_:
{
lean_object* v___x_2900_; lean_object* v___x_2902_; 
v___x_2900_ = l_Lean_addProtected(v_env_2888_, v_brecOnEqName_2680_);
if (v_isShared_2899_ == 0)
{
lean_ctor_set(v___x_2898_, 5, v___x_2751_);
lean_ctor_set(v___x_2898_, 0, v___x_2900_);
v___x_2902_ = v___x_2898_;
goto v_reusejp_2901_;
}
else
{
lean_object* v_reuseFailAlloc_2919_; 
v_reuseFailAlloc_2919_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2919_, 0, v___x_2900_);
lean_ctor_set(v_reuseFailAlloc_2919_, 1, v_nextMacroScope_2889_);
lean_ctor_set(v_reuseFailAlloc_2919_, 2, v_ngen_2890_);
lean_ctor_set(v_reuseFailAlloc_2919_, 3, v_auxDeclNGen_2891_);
lean_ctor_set(v_reuseFailAlloc_2919_, 4, v_traceState_2892_);
lean_ctor_set(v_reuseFailAlloc_2919_, 5, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2919_, 6, v_recordedDeps_2893_);
lean_ctor_set(v_reuseFailAlloc_2919_, 7, v_messages_2894_);
lean_ctor_set(v_reuseFailAlloc_2919_, 8, v_infoState_2895_);
lean_ctor_set(v_reuseFailAlloc_2919_, 9, v_snapshotTasks_2896_);
v___x_2902_ = v_reuseFailAlloc_2919_;
goto v_reusejp_2901_;
}
v_reusejp_2901_:
{
lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v_mctx_2905_; lean_object* v_zetaDeltaFVarIds_2906_; lean_object* v_postponed_2907_; lean_object* v_diag_2908_; lean_object* v___x_2910_; uint8_t v_isShared_2911_; uint8_t v_isSharedCheck_2917_; 
v___x_2903_ = lean_st_ref_put(v___y_2685_, v___x_2902_);
v___x_2904_ = lean_st_ref_take(v___y_2683_);
v_mctx_2905_ = lean_ctor_get(v___x_2904_, 0);
v_zetaDeltaFVarIds_2906_ = lean_ctor_get(v___x_2904_, 2);
v_postponed_2907_ = lean_ctor_get(v___x_2904_, 3);
v_diag_2908_ = lean_ctor_get(v___x_2904_, 4);
v_isSharedCheck_2917_ = !lean_is_exclusive(v___x_2904_);
if (v_isSharedCheck_2917_ == 0)
{
lean_object* v_unused_2918_; 
v_unused_2918_ = lean_ctor_get(v___x_2904_, 1);
lean_dec(v_unused_2918_);
v___x_2910_ = v___x_2904_;
v_isShared_2911_ = v_isSharedCheck_2917_;
goto v_resetjp_2909_;
}
else
{
lean_inc(v_diag_2908_);
lean_inc(v_postponed_2907_);
lean_inc(v_zetaDeltaFVarIds_2906_);
lean_inc(v_mctx_2905_);
lean_dec(v___x_2904_);
v___x_2910_ = lean_box(0);
v_isShared_2911_ = v_isSharedCheck_2917_;
goto v_resetjp_2909_;
}
v_resetjp_2909_:
{
lean_object* v___x_2913_; 
if (v_isShared_2911_ == 0)
{
lean_ctor_set(v___x_2910_, 1, v___x_2769_);
v___x_2913_ = v___x_2910_;
goto v_reusejp_2912_;
}
else
{
lean_object* v_reuseFailAlloc_2916_; 
v_reuseFailAlloc_2916_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2916_, 0, v_mctx_2905_);
lean_ctor_set(v_reuseFailAlloc_2916_, 1, v___x_2769_);
lean_ctor_set(v_reuseFailAlloc_2916_, 2, v_zetaDeltaFVarIds_2906_);
lean_ctor_set(v_reuseFailAlloc_2916_, 3, v_postponed_2907_);
lean_ctor_set(v_reuseFailAlloc_2916_, 4, v_diag_2908_);
v___x_2913_ = v_reuseFailAlloc_2916_;
goto v_reusejp_2912_;
}
v_reusejp_2912_:
{
lean_object* v___x_2914_; uint8_t v_tag_2915_; 
v___x_2914_ = lean_st_ref_put(v___y_2683_, v___x_2913_);
v_tag_2915_ = 0;
struct lean_results_1 _res = {v___x_2867_, v_tag_2915_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v___x_2769_, 9);
lean_dec(v_brecOnEqName_2680_);
struct lean_results_1 _res = {v___y_2885_, v___y_2886_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2924_; 
lean_dec(v___y_2873_);
lean_del_object(v___x_2789_);
lean_dec_ref_known(v___x_2769_, 9);
lean_del_object(v___x_2697_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_levelParams_2676_);
v_tag_2924_ = 1;
struct lean_results_1 _res = {v___y_2875_, v_tag_2924_};
return _res;
}
}
else
{
uint8_t v_tag_2925_; 
lean_dec(v___y_2871_);
lean_del_object(v___x_2789_);
lean_dec_ref_known(v___x_2769_, 9);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_levelParams_2676_);
v_tag_2925_ = 1;
struct lean_results_1 _res = {v___y_2873_, v_tag_2925_};
return _res;
}
}
else
{
lean_dec(v___y_2859_);
lean_dec(v___y_2856_);
lean_del_object(v___x_2789_);
lean_dec_ref_known(v___x_2769_, 9);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_levelParams_2676_);
struct lean_results_1 _res = {v___y_2869_, v___y_2870_};
return _res;
}
}
else
{
uint8_t v_tag_2926_; 
lean_dec(v___y_2859_);
lean_dec(v___y_2856_);
lean_del_object(v___x_2789_);
lean_dec_ref_known(v___x_2769_, 9);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_levelParams_2676_);
v_tag_2926_ = 1;
struct lean_results_1 _res = {v___y_2865_, v_tag_2926_};
return _res;
}
}
else
{
uint8_t v_tag_2927_; 
lean_dec(v___y_2856_);
lean_del_object(v___x_2789_);
lean_dec_ref_known(v___x_2769_, 9);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec_ref(v___x_2670_);
v_tag_2927_ = 1;
struct lean_results_1 _res = {v___y_2859_, v_tag_2927_};
return _res;
}
}
else
{
uint8_t v_tag_2928_; 
lean_del_object(v___x_2789_);
lean_dec_ref_known(v___x_2769_, 9);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec_ref(v___x_2670_);
v_tag_2928_ = 1;
struct lean_results_1 _res = {v___y_2856_, v_tag_2928_};
return _res;
}
}
else
{
uint8_t v_tag_2929_; 
lean_dec_ref(v___x_2852_);
lean_dec_ref(v___x_2850_);
lean_del_object(v___x_2789_);
lean_dec_ref_known(v___x_2769_, 9);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec_ref(v___x_2670_);
v_tag_2929_ = 1;
struct lean_results_1 _res = {v___y_2853_, v_tag_2929_};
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
else
{
lean_dec(v___y_2781_);
lean_dec_ref(v___x_2774_);
lean_dec_ref_known(v___x_2769_, 9);
lean_dec_ref(v___x_2711_);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec_ref(v_fs_2681_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v___x_2678_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec_ref(v___x_2670_);
struct lean_results_1 _res = {v___y_2784_, v___y_2785_};
return _res;
}
}
else
{
uint8_t v_tag_2945_; 
lean_dec(v___y_2777_);
lean_dec_ref(v___x_2774_);
lean_dec_ref_known(v___x_2769_, 9);
lean_dec_ref(v___x_2711_);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec_ref(v_fs_2681_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_brecOnName_2679_);
lean_dec(v___x_2678_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec_ref(v___x_2670_);
v_tag_2945_ = 1;
struct lean_results_1 _res = {v___y_2779_, v_tag_2945_};
return _res;
}
}
else
{
uint8_t v_tag_2946_; 
lean_dec_ref(v___x_2774_);
lean_dec_ref_known(v___x_2769_, 9);
lean_dec_ref(v___x_2712_);
lean_dec_ref(v___x_2711_);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec_ref(v_fs_2681_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_brecOnName_2679_);
lean_dec(v___x_2678_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec_ref(v___x_2670_);
v_tag_2946_ = 1;
struct lean_results_1 _res = {v___y_2777_, v_tag_2946_};
return _res;
}
}
else
{
uint8_t v_tag_2947_; 
lean_dec_ref(v___x_2774_);
lean_dec_ref_known(v___x_2769_, 9);
lean_dec_ref(v___x_2712_);
lean_dec_ref(v___x_2711_);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec_ref(v_fs_2681_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_brecOnName_2679_);
lean_dec(v___x_2678_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec_ref(v___x_2670_);
v_tag_2947_ = 1;
struct lean_results_1 _res = {v___y_2775_, v_tag_2947_};
return _res;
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
lean_dec(v___y_2724_);
lean_dec_ref(v___x_2712_);
lean_dec_ref(v___x_2711_);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec_ref(v_fs_2681_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_brecOnName_2679_);
lean_dec(v___x_2678_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec(v_brecOnGoName_2675_);
lean_dec_ref(v___x_2670_);
struct lean_results_1 _res = {v___y_2727_, v___y_2728_};
return _res;
}
}
else
{
uint8_t v_tag_2958_; 
lean_dec(v___y_2719_);
lean_dec_ref(v___x_2712_);
lean_dec_ref(v___x_2711_);
lean_dec_ref(v___x_2709_);
lean_del_object(v___x_2697_);
lean_dec_ref(v_fs_2681_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_brecOnName_2679_);
lean_dec(v___x_2678_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec(v_brecOnGoName_2675_);
lean_dec_ref(v___x_2670_);
v_tag_2958_ = 1;
struct lean_results_1 _res = {v___y_2721_, v_tag_2958_};
return _res;
}
}
else
{
uint8_t v_tag_2959_; 
lean_dec_ref(v___x_2712_);
lean_dec_ref(v___x_2711_);
lean_dec_ref(v___x_2709_);
lean_dec_ref(v___x_2703_);
lean_del_object(v___x_2697_);
lean_dec_ref(v_fs_2681_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_brecOnName_2679_);
lean_dec(v___x_2678_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec(v_brecOnGoName_2675_);
lean_dec_ref(v___x_2670_);
v_tag_2959_ = 1;
struct lean_results_1 _res = {v___y_2719_, v_tag_2959_};
return _res;
}
}
else
{
uint8_t v_tag_2960_; 
lean_dec_ref(v___x_2712_);
lean_dec_ref(v___x_2711_);
lean_dec_ref(v___x_2709_);
lean_dec_ref(v___x_2703_);
lean_del_object(v___x_2697_);
lean_dec_ref(v_fs_2681_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_brecOnName_2679_);
lean_dec(v___x_2678_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec(v_brecOnGoName_2675_);
lean_dec_ref(v___x_2670_);
v_tag_2960_ = 1;
struct lean_results_1 _res = {v___y_2715_, v_tag_2960_};
return _res;
}
}
else
{
uint8_t v_tag_2961_; 
lean_del_object(v___x_2697_);
lean_dec_ref(v_fs_2681_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_brecOnName_2679_);
lean_dec(v___x_2678_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec(v_brecOnGoName_2675_);
lean_dec_ref(v___x_2670_);
lean_dec_ref(v___x_2669_);
lean_dec_ref(v___x_2668_);
lean_dec_ref(v___x_2664_);
lean_dec_ref(v___x_2662_);
v_tag_2961_ = 1;
struct lean_results_1 _res = {v___y_2700_, v_tag_2961_};
return _res;
}
}
}
else
{
uint8_t v_tag_2964_; 
lean_dec_ref(v_fs_2681_);
lean_dec(v_brecOnEqName_2680_);
lean_dec(v_brecOnName_2679_);
lean_dec(v___x_2678_);
lean_dec(v___x_2677_);
lean_dec(v_levelParams_2676_);
lean_dec(v_brecOnGoName_2675_);
lean_dec_ref(v___x_2670_);
lean_dec_ref(v___x_2669_);
lean_dec_ref(v___x_2668_);
lean_dec_ref(v___x_2664_);
lean_dec_ref(v___x_2662_);
lean_dec(v___x_2659_);
v_tag_2964_ = 1;
struct lean_results_1 _res = {v___y_2693_, v_tag_2964_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1___boxed(lean_object** _args){
lean_object* v___x_2965_ = _args[0];
lean_object* v_tail_2966_ = _args[1];
lean_object* v_recName_2967_ = _args[2];
lean_object* v___x_2968_ = _args[3];
lean_object* v___x_2969_ = _args[4];
lean_object* v___x_2970_ = _args[5];
lean_object* v___x_2971_ = _args[6];
lean_object* v___x_2972_ = _args[7];
lean_object* v___x_2973_ = _args[8];
lean_object* v___x_2974_ = _args[9];
lean_object* v___x_2975_ = _args[10];
lean_object* v___x_2976_ = _args[11];
lean_object* v___x_2977_ = _args[12];
lean_object* v___x_2978_ = _args[13];
lean_object* v_val_2979_ = _args[14];
lean_object* v___x_2980_ = _args[15];
lean_object* v_brecOnGoName_2981_ = _args[16];
lean_object* v_levelParams_2982_ = _args[17];
lean_object* v___x_2983_ = _args[18];
lean_object* v___x_2984_ = _args[19];
lean_object* v_brecOnName_2985_ = _args[20];
lean_object* v_brecOnEqName_2986_ = _args[21];
lean_object* v_fs_2987_ = _args[22];
lean_object* v___y_2988_ = _args[23];
lean_object* v___y_2989_ = _args[24];
lean_object* v___y_2990_ = _args[25];
lean_object* v___y_2991_ = _args[26];
lean_object* v___y_2992_ = _args[27];
_start:
{
uint8_t v___x_32313__boxed_2993_; lean_object* v_res_2994_; 
v___x_32313__boxed_2993_ = lean_unbox(v___x_2980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1(v___x_2965_, v_tail_2966_, v_recName_2967_, v___x_2968_, v___x_2969_, v___x_2970_, v___x_2971_, v___x_2972_, v___x_2973_, v___x_2974_, v___x_2975_, v___x_2976_, v___x_2977_, v___x_2978_, v_val_2979_, v___x_32313__boxed_2993_, v_brecOnGoName_2981_, v_levelParams_2982_, v___x_2983_, v___x_2984_, v_brecOnName_2985_, v_brecOnEqName_2986_, v_fs_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_);
v_res_2994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2994_, 0, _res.v0);
}
lean_dec(v___y_2991_);
lean_dec_ref(v___y_2990_);
lean_dec(v___y_2989_);
lean_dec_ref(v___y_2988_);
lean_dec(v_val_2979_);
lean_dec_ref(v___x_2978_);
lean_dec(v___x_2977_);
lean_dec_ref(v___x_2973_);
lean_dec(v___x_2972_);
lean_dec(v___x_2971_);
return v_res_2994_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0(lean_object* v_targs_2995_, lean_object* v_a_2996_, uint8_t v___x_2997_, lean_object* v_f_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_, lean_object* v___y_3002_){
_start:
{
lean_object* v___x_3004_; lean_object* v___x_3005_; uint8_t v___x_3006_; uint8_t v___x_3007_; lean_object* v___y_3008_; uint8_t v___y_3009_; 
lean_inc_ref(v_targs_2995_);
v___x_3004_ = lean_array_push(v_targs_2995_, v_f_2998_);
v___x_3005_ = l_Lean_mkAppN(v_a_2996_, v_targs_2995_);
lean_dec_ref(v_targs_2995_);
v___x_3006_ = 0;
v___x_3007_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_3004_, v___x_3005_, v___x_3006_, v___x_2997_, v___x_2997_, v___x_3007_, v___y_2999_, v___y_3000_, v___y_3001_, v___y_3002_);
v___y_3008_ = _res.v0;
v___y_3009_ = _res.v1;
}
lean_dec_ref(v___x_3004_);
struct lean_results_1 _res = {v___y_3008_, v___y_3009_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0___boxed(lean_object* v_targs_3010_, lean_object* v_a_3011_, lean_object* v___x_3012_, lean_object* v_f_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_){
_start:
{
uint8_t v___x_32804__boxed_3019_; lean_object* v_res_3020_; 
v___x_32804__boxed_3019_ = lean_unbox(v___x_3012_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0(v_targs_3010_, v_a_3011_, v___x_32804__boxed_3019_, v_f_3013_, v___y_3014_, v___y_3015_, v___y_3016_, v___y_3017_);
v_res_3020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3020_, 0, _res.v0);
}
lean_dec(v___y_3017_);
lean_dec_ref(v___y_3016_);
lean_dec(v___y_3015_);
lean_dec_ref(v___y_3014_);
return v_res_3020_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1(lean_object* v_a_3024_, uint8_t v___x_3025_, lean_object* v___x_3026_, lean_object* v_targs_3027_, lean_object* v_x_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_){
_start:
{
lean_object* v___x_3034_; lean_object* v___f_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; 
v___x_3034_ = lean_box(v___x_3025_);
lean_inc_ref(v_targs_3027_);
v___f_3035_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0___boxed), 9, 3);
lean_closure_set(v___f_3035_, 0, v_targs_3027_);
lean_closure_set(v___f_3035_, 1, v_a_3024_);
lean_closure_set(v___f_3035_, 2, v___x_3034_);
v___x_3036_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__1));
v___x_3037_ = l_Lean_mkAppN(v___x_3026_, v_targs_3027_);
lean_dec_ref(v_targs_3027_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(v___x_3036_, v___x_3037_, v___f_3035_, v___y_3029_, v___y_3030_, v___y_3031_, v___y_3032_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___boxed(lean_object* v_a_3040_, lean_object* v___x_3041_, lean_object* v___x_3042_, lean_object* v_targs_3043_, lean_object* v_x_3044_, lean_object* v___y_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_){
_start:
{
uint8_t v___x_32842__boxed_3050_; lean_object* v_res_3051_; 
v___x_32842__boxed_3050_ = lean_unbox(v___x_3041_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1(v_a_3040_, v___x_32842__boxed_3050_, v___x_3042_, v_targs_3043_, v_x_3044_, v___y_3045_, v___y_3046_, v___y_3047_, v___y_3048_);
v_res_3051_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3051_, 0, _res.v0);
}
lean_dec(v___y_3048_);
lean_dec_ref(v___y_3047_);
lean_dec(v___y_3046_);
lean_dec_ref(v___y_3045_);
lean_dec_ref(v_x_3044_);
return v_res_3051_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2(lean_object* v_a_3052_, lean_object* v_x_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_){
_start:
{
uint8_t v_tag_3059_; 
v_tag_3059_ = 0;
struct lean_results_1 _res = {v_a_3052_, v_tag_3059_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2___boxed(lean_object* v_a_3060_, lean_object* v_x_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_){
_start:
{
lean_object* v_res_3067_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2(v_a_3060_, v_x_3061_, v___y_3062_, v___y_3063_, v___y_3064_, v___y_3065_);
v_res_3067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3067_, 0, _res.v0);
}
lean_dec(v___y_3065_);
lean_dec_ref(v___y_3064_);
lean_dec(v___y_3063_);
lean_dec_ref(v___y_3062_);
lean_dec_ref(v_x_3061_);
return v_res_3067_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6(lean_object* v___x_3069_, lean_object* v___x_3070_, lean_object* v_as_3071_, size_t v_sz_3072_, size_t v_i_3073_, lean_object* v_b_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_){
_start:
{
uint8_t v___x_3080_; 
v___x_3080_ = lean_usize_dec_lt(v_i_3073_, v_sz_3072_);
if (v___x_3080_ == 0)
{
uint8_t v_tag_3081_; 
v_tag_3081_ = 0;
struct lean_results_1 _res = {v_b_3074_, v_tag_3081_};
return _res;
}
else
{
lean_object* v_snd_3082_; lean_object* v_fst_3083_; lean_object* v___x_3085_; uint8_t v_isShared_3086_; uint8_t v_isSharedCheck_3168_; 
v_snd_3082_ = lean_ctor_get(v_b_3074_, 1);
v_fst_3083_ = lean_ctor_get(v_b_3074_, 0);
v_isSharedCheck_3168_ = !lean_is_exclusive(v_b_3074_);
if (v_isSharedCheck_3168_ == 0)
{
v___x_3085_ = v_b_3074_;
v_isShared_3086_ = v_isSharedCheck_3168_;
goto v_resetjp_3084_;
}
else
{
lean_inc(v_snd_3082_);
lean_inc(v_fst_3083_);
lean_dec(v_b_3074_);
v___x_3085_ = lean_box(0);
v_isShared_3086_ = v_isSharedCheck_3168_;
goto v_resetjp_3084_;
}
v_resetjp_3084_:
{
lean_object* v_fst_3087_; lean_object* v_snd_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3167_; 
v_fst_3087_ = lean_ctor_get(v_snd_3082_, 0);
v_snd_3088_ = lean_ctor_get(v_snd_3082_, 1);
v_isSharedCheck_3167_ = !lean_is_exclusive(v_snd_3082_);
if (v_isSharedCheck_3167_ == 0)
{
v___x_3090_ = v_snd_3082_;
v_isShared_3091_ = v_isSharedCheck_3167_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_snd_3088_);
lean_inc(v_fst_3087_);
lean_dec(v_snd_3082_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3167_;
goto v_resetjp_3089_;
}
v_resetjp_3089_:
{
lean_object* v_next_3100_; 
v_next_3100_ = lean_ctor_get(v_snd_3088_, 0);
lean_inc(v_next_3100_);
if (!lean_is_scalar(v_next_3100_))
{
lean_object* v_upperBound_3101_; lean_object* v_val_3102_; lean_object* v___x_3104_; uint8_t v_isShared_3105_; uint8_t v_isSharedCheck_3166_; 
v_upperBound_3101_ = lean_ctor_get(v_snd_3088_, 1);
v_val_3102_ = lean_ctor_get(v_next_3100_, 0);
v_isSharedCheck_3166_ = !lean_is_exclusive(v_next_3100_);
if (v_isSharedCheck_3166_ == 0)
{
v___x_3104_ = v_next_3100_;
v_isShared_3105_ = v_isSharedCheck_3166_;
goto v_resetjp_3103_;
}
else
{
lean_inc(v_val_3102_);
lean_dec(v_next_3100_);
v___x_3104_ = lean_box(0);
v_isShared_3105_ = v_isSharedCheck_3166_;
goto v_resetjp_3103_;
}
v_resetjp_3103_:
{
uint8_t v___x_3106_; 
v___x_3106_ = lean_nat_dec_lt(v_val_3102_, v_upperBound_3101_);
if (v___x_3106_ == 0)
{
lean_del_object(v___x_3104_);
lean_dec(v_val_3102_);
goto v___jp_3092_;
}
else
{
lean_object* v___x_3108_; uint8_t v_isShared_3109_; uint8_t v_isSharedCheck_3163_; 
lean_inc(v_upperBound_3101_);
lean_del_object(v___x_3090_);
lean_del_object(v___x_3085_);
v_isSharedCheck_3163_ = !lean_is_exclusive(v_snd_3088_);
if (v_isSharedCheck_3163_ == 0)
{
lean_object* v_unused_3164_; lean_object* v_unused_3165_; 
v_unused_3164_ = lean_ctor_get(v_snd_3088_, 1);
lean_dec(v_unused_3164_);
v_unused_3165_ = lean_ctor_get(v_snd_3088_, 0);
lean_dec(v_unused_3165_);
v___x_3108_ = v_snd_3088_;
v_isShared_3109_ = v_isSharedCheck_3163_;
goto v_resetjp_3107_;
}
else
{
lean_dec(v_snd_3088_);
v___x_3108_ = lean_box(0);
v_isShared_3109_ = v_isSharedCheck_3163_;
goto v_resetjp_3107_;
}
v_resetjp_3107_:
{
lean_object* v_array_3110_; lean_object* v_start_3111_; lean_object* v_stop_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3116_; 
v_array_3110_ = lean_ctor_get(v_fst_3087_, 0);
v_start_3111_ = lean_ctor_get(v_fst_3087_, 1);
v_stop_3112_ = lean_ctor_get(v_fst_3087_, 2);
v___x_3113_ = lean_unsigned_to_nat(1u);
v___x_3114_ = lean_nat_add(v_val_3102_, v___x_3113_);
lean_dec(v_val_3102_);
lean_inc(v___x_3114_);
if (v_isShared_3105_ == 0)
{
lean_ctor_set(v___x_3104_, 0, v___x_3114_);
v___x_3116_ = v___x_3104_;
goto v_reusejp_3115_;
}
else
{
lean_object* v_reuseFailAlloc_3162_; 
v_reuseFailAlloc_3162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3162_, 0, v___x_3114_);
v___x_3116_ = v_reuseFailAlloc_3162_;
goto v_reusejp_3115_;
}
v_reusejp_3115_:
{
lean_object* v___x_3118_; 
if (v_isShared_3109_ == 0)
{
lean_ctor_set(v___x_3108_, 0, v___x_3116_);
v___x_3118_ = v___x_3108_;
goto v_reusejp_3117_;
}
else
{
lean_object* v_reuseFailAlloc_3161_; 
v_reuseFailAlloc_3161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3161_, 0, v___x_3116_);
lean_ctor_set(v_reuseFailAlloc_3161_, 1, v_upperBound_3101_);
v___x_3118_ = v_reuseFailAlloc_3161_;
goto v_reusejp_3117_;
}
v_reusejp_3117_:
{
uint8_t v___x_3119_; 
v___x_3119_ = lean_nat_dec_lt(v_start_3111_, v_stop_3112_);
if (v___x_3119_ == 0)
{
lean_object* v___x_3120_; lean_object* v___x_3121_; uint8_t v_tag_3122_; 
lean_dec(v___x_3114_);
v___x_3120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3120_, 0, v_fst_3087_);
lean_ctor_set(v___x_3120_, 1, v___x_3118_);
v___x_3121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3121_, 0, v_fst_3083_);
lean_ctor_set(v___x_3121_, 1, v___x_3120_);
v_tag_3122_ = 0;
struct lean_results_1 _res = {v___x_3121_, v_tag_3122_};
return _res;
}
else
{
lean_object* v___x_3124_; uint8_t v_isShared_3125_; uint8_t v_isSharedCheck_3157_; 
lean_inc(v_stop_3112_);
lean_inc(v_start_3111_);
lean_inc_ref(v_array_3110_);
v_isSharedCheck_3157_ = !lean_is_exclusive(v_fst_3087_);
if (v_isSharedCheck_3157_ == 0)
{
lean_object* v_unused_3158_; lean_object* v_unused_3159_; lean_object* v_unused_3160_; 
v_unused_3158_ = lean_ctor_get(v_fst_3087_, 2);
lean_dec(v_unused_3158_);
v_unused_3159_ = lean_ctor_get(v_fst_3087_, 1);
lean_dec(v_unused_3159_);
v_unused_3160_ = lean_ctor_get(v_fst_3087_, 0);
lean_dec(v_unused_3160_);
v___x_3124_ = v_fst_3087_;
v_isShared_3125_ = v_isSharedCheck_3157_;
goto v_resetjp_3123_;
}
else
{
lean_dec(v_fst_3087_);
v___x_3124_ = lean_box(0);
v_isShared_3125_ = v_isSharedCheck_3157_;
goto v_resetjp_3123_;
}
v_resetjp_3123_:
{
uint8_t v___x_3126_; lean_object* v_a_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___f_3130_; lean_object* v___x_3131_; lean_object* v___x_3133_; 
v___x_3126_ = lean_nat_dec_lt(v___x_3069_, v___x_3070_);
v_a_3127_ = lean_array_uget_borrowed(v_as_3071_, v_i_3073_);
v___x_3128_ = lean_array_fget_borrowed(v_array_3110_, v_start_3111_);
v___x_3129_ = lean_box(v___x_3126_);
lean_inc(v___x_3128_);
lean_inc(v_a_3127_);
v___f_3130_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___boxed), 10, 3);
lean_closure_set(v___f_3130_, 0, v_a_3127_);
lean_closure_set(v___f_3130_, 1, v___x_3129_);
lean_closure_set(v___f_3130_, 2, v___x_3128_);
v___x_3131_ = lean_nat_add(v_start_3111_, v___x_3113_);
lean_dec(v_start_3111_);
if (v_isShared_3125_ == 0)
{
lean_ctor_set(v___x_3124_, 1, v___x_3131_);
v___x_3133_ = v___x_3124_;
goto v_reusejp_3132_;
}
else
{
lean_object* v_reuseFailAlloc_3156_; 
v_reuseFailAlloc_3156_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3156_, 0, v_array_3110_);
lean_ctor_set(v_reuseFailAlloc_3156_, 1, v___x_3131_);
lean_ctor_set(v_reuseFailAlloc_3156_, 2, v_stop_3112_);
v___x_3133_ = v_reuseFailAlloc_3156_;
goto v_reusejp_3132_;
}
v_reusejp_3132_:
{
lean_object* v___x_3134_; 
lean_inc(v_a_3127_);
v___x_3134_ = lean_infer_type(v_a_3127_, v___y_3075_, v___y_3076_, v___y_3077_, v___y_3078_);
if (lean_ptr_tag(v___x_3134_) == 0)
{
lean_object* v_a_3135_; uint8_t v___x_3136_; lean_object* v___y_3137_; uint8_t v___y_3138_; 
v_a_3135_ = lean_ctor_get(v___x_3134_, 0);
lean_inc(v_a_3135_);
lean_dec_ref_known(v___x_3134_, 1);
v___x_3136_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_3135_, v___f_3130_, v___x_3136_, v___y_3075_, v___y_3076_, v___y_3077_, v___y_3078_);
v___y_3137_ = _res.v0;
v___y_3138_ = _res.v1;
}
if (v___y_3138_ == 0)
{
lean_object* v___f_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; size_t v___x_3149_; size_t v___x_3150_; 
v___f_3139_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2___boxed), 7, 1);
lean_closure_set(v___f_3139_, 0, v___y_3137_);
v___x_3140_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___closed__0));
v___x_3141_ = l_Nat_reprFast(v___x_3114_);
lean_dec(v___x_3114_);
v___x_3142_ = lean_string_append(v___x_3140_, v___x_3141_);
lean_dec_ref(v___x_3141_);
v___x_3143_ = lean_box(0);
v___x_3144_ = l_Lean_Name_str___override(v___x_3143_, v___x_3142_);
v___x_3145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3145_, 0, v___x_3144_);
lean_ctor_set(v___x_3145_, 1, v___f_3139_);
v___x_3146_ = lean_array_push(v_fst_3083_, v___x_3145_);
v___x_3147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3147_, 0, v___x_3133_);
lean_ctor_set(v___x_3147_, 1, v___x_3118_);
v___x_3148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3148_, 0, v___x_3146_);
lean_ctor_set(v___x_3148_, 1, v___x_3147_);
v___x_3149_ = ((size_t)1ULL);
v___x_3150_ = lean_usize_add(v_i_3073_, v___x_3149_);
v_i_3073_ = v___x_3150_;
v_b_3074_ = v___x_3148_;
goto _start;
}
else
{
uint8_t v_tag_3153_; 
lean_dec_ref(v___x_3133_);
lean_dec_ref(v___x_3118_);
lean_dec(v___x_3114_);
lean_dec(v_fst_3083_);
v_tag_3153_ = 1;
struct lean_results_1 _res = {v___y_3137_, v_tag_3153_};
return _res;
}
}
else
{
lean_object* v_a_3154_; uint8_t v_tag_3155_; 
lean_dec_ref(v___x_3133_);
lean_dec_ref(v___f_3130_);
lean_dec_ref(v___x_3118_);
lean_dec(v___x_3114_);
lean_dec(v_fst_3083_);
v_a_3154_ = lean_ctor_get(v___x_3134_, 0);
lean_inc(v_a_3154_);
lean_dec_ref_known(v___x_3134_, 1);
v_tag_3155_ = 1;
struct lean_results_1 _res = {v_a_3154_, v_tag_3155_};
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
goto v___jp_3092_;
}
v___jp_3092_:
{
lean_object* v___x_3094_; 
if (v_isShared_3091_ == 0)
{
v___x_3094_ = v___x_3090_;
goto v_reusejp_3093_;
}
else
{
lean_object* v_reuseFailAlloc_3099_; 
v_reuseFailAlloc_3099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3099_, 0, v_fst_3087_);
lean_ctor_set(v_reuseFailAlloc_3099_, 1, v_snd_3088_);
v___x_3094_ = v_reuseFailAlloc_3099_;
goto v_reusejp_3093_;
}
v_reusejp_3093_:
{
lean_object* v___x_3096_; 
if (v_isShared_3086_ == 0)
{
lean_ctor_set(v___x_3085_, 1, v___x_3094_);
v___x_3096_ = v___x_3085_;
goto v_reusejp_3095_;
}
else
{
lean_object* v_reuseFailAlloc_3098_; 
v_reuseFailAlloc_3098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3098_, 0, v_fst_3083_);
lean_ctor_set(v_reuseFailAlloc_3098_, 1, v___x_3094_);
v___x_3096_ = v_reuseFailAlloc_3098_;
goto v_reusejp_3095_;
}
v_reusejp_3095_:
{
uint8_t v_tag_3097_; 
v_tag_3097_ = 0;
struct lean_results_1 _res = {v___x_3096_, v_tag_3097_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___boxed(lean_object* v___x_3169_, lean_object* v___x_3170_, lean_object* v_as_3171_, lean_object* v_sz_3172_, lean_object* v_i_3173_, lean_object* v_b_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_){
_start:
{
size_t v_sz_boxed_3180_; size_t v_i_boxed_3181_; lean_object* v_res_3182_; 
v_sz_boxed_3180_ = lean_unbox_usize(v_sz_3172_);
lean_dec(v_sz_3172_);
v_i_boxed_3181_ = lean_unbox_usize(v_i_3173_);
lean_dec(v_i_3173_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6(v___x_3169_, v___x_3170_, v_as_3171_, v_sz_boxed_3180_, v_i_boxed_3181_, v_b_3174_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_);
v_res_3182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3182_, 0, _res.v0);
}
lean_dec(v___y_3178_);
lean_dec_ref(v___y_3177_);
lean_dec(v___y_3176_);
lean_dec_ref(v___y_3175_);
lean_dec_ref(v_as_3171_);
lean_dec(v___x_3170_);
lean_dec(v___x_3169_);
return v_res_3182_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__7(size_t v_sz_3183_, size_t v_i_3184_, lean_object* v_bs_3185_){
_start:
{
uint8_t v___x_3186_; 
v___x_3186_ = lean_usize_dec_lt(v_i_3184_, v_sz_3183_);
if (v___x_3186_ == 0)
{
return v_bs_3185_;
}
else
{
lean_object* v_v_3187_; lean_object* v_fst_3188_; lean_object* v_snd_3189_; lean_object* v___x_3191_; uint8_t v_isShared_3192_; uint8_t v_isSharedCheck_3205_; 
v_v_3187_ = lean_array_uget(v_bs_3185_, v_i_3184_);
v_fst_3188_ = lean_ctor_get(v_v_3187_, 0);
v_snd_3189_ = lean_ctor_get(v_v_3187_, 1);
v_isSharedCheck_3205_ = !lean_is_exclusive(v_v_3187_);
if (v_isSharedCheck_3205_ == 0)
{
v___x_3191_ = v_v_3187_;
v_isShared_3192_ = v_isSharedCheck_3205_;
goto v_resetjp_3190_;
}
else
{
lean_inc(v_snd_3189_);
lean_inc(v_fst_3188_);
lean_dec(v_v_3187_);
v___x_3191_ = lean_box(0);
v_isShared_3192_ = v_isSharedCheck_3205_;
goto v_resetjp_3190_;
}
v_resetjp_3190_:
{
lean_object* v___x_3193_; lean_object* v_bs_x27_3194_; uint8_t v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3198_; 
v___x_3193_ = lean_unsigned_to_nat(0u);
v_bs_x27_3194_ = lean_array_uset(v_bs_3185_, v_i_3184_, v___x_3193_);
v___x_3195_ = 0;
v___x_3196_ = lean_box(v___x_3195_);
if (v_isShared_3192_ == 0)
{
lean_ctor_set(v___x_3191_, 0, v___x_3196_);
v___x_3198_ = v___x_3191_;
goto v_reusejp_3197_;
}
else
{
lean_object* v_reuseFailAlloc_3204_; 
v_reuseFailAlloc_3204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3204_, 0, v___x_3196_);
lean_ctor_set(v_reuseFailAlloc_3204_, 1, v_snd_3189_);
v___x_3198_ = v_reuseFailAlloc_3204_;
goto v_reusejp_3197_;
}
v_reusejp_3197_:
{
lean_object* v___x_3199_; size_t v___x_3200_; size_t v___x_3201_; lean_object* v___x_3202_; 
v___x_3199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3199_, 0, v_fst_3188_);
lean_ctor_set(v___x_3199_, 1, v___x_3198_);
v___x_3200_ = ((size_t)1ULL);
v___x_3201_ = lean_usize_add(v_i_3184_, v___x_3200_);
v___x_3202_ = lean_array_uset(v_bs_x27_3194_, v_i_3184_, v___x_3199_);
v_i_3184_ = v___x_3201_;
v_bs_3185_ = v___x_3202_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__7___boxed(lean_object* v_sz_3206_, lean_object* v_i_3207_, lean_object* v_bs_3208_){
_start:
{
size_t v_sz_boxed_3209_; size_t v_i_boxed_3210_; lean_object* v_res_3211_; 
v_sz_boxed_3209_ = lean_unbox_usize(v_sz_3206_);
lean_dec(v_sz_3206_);
v_i_boxed_3210_ = lean_unbox_usize(v_i_3207_);
lean_dec(v_i_3207_);
v_res_3211_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__7(v_sz_boxed_3209_, v_i_boxed_3210_, v_bs_3208_);
return v_res_3211_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___lam__0(lean_object* v___x_3212_, lean_object* v___x_3213_, lean_object* v_a_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_){
_start:
{
lean_object* v___x_31780__overap_3220_; lean_object* v___x_3221_; 
v___x_31780__overap_3220_ = l_instInhabitedOfMonad___redArg(v___x_3212_, v___x_3213_);
lean_inc(v___y_3218_);
lean_inc_ref(v___y_3217_);
lean_inc(v___y_3216_);
lean_inc_ref(v___y_3215_);
v___x_3221_ = lean_apply_5(v___x_31780__overap_3220_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, lean_box(0));
return v___x_3221_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___lam__0___boxed(lean_object* v___x_3222_, lean_object* v___x_3223_, lean_object* v_a_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_){
_start:
{
lean_object* v_res_3230_; 
v_res_3230_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___lam__0(v___x_3222_, v___x_3223_, v_a_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_);
lean_dec(v___y_3228_);
lean_dec_ref(v___y_3227_);
lean_dec(v___y_3226_);
lean_dec_ref(v___y_3225_);
lean_dec_ref(v_a_3224_);
return v_res_3230_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__0(void){
_start:
{
lean_object* v___x_3231_; 
v___x_3231_ = l_instMonadEIO___redArg();
return v___x_3231_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__1(void){
_start:
{
lean_object* v___x_3232_; lean_object* v___x_3233_; 
v___x_3232_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__0, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__0_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__0);
v___x_3233_ = l_StateRefT_x27_instMonad___redArg(v___x_3232_);
return v___x_3233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___lam__0___boxed(lean_object* v_acc_3238_, lean_object* v_declInfos_3239_, lean_object* v_k_3240_, lean_object* v_kind_3241_, lean_object* v_b_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_){
_start:
{
uint8_t v_kind_boxed_3248_; lean_object* v_res_3249_; 
v_kind_boxed_3248_ = lean_unbox(v_kind_3241_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___lam__0(v_acc_3238_, v_declInfos_3239_, v_k_3240_, v_kind_boxed_3248_, v_b_3242_, v___y_3243_, v___y_3244_, v___y_3245_, v___y_3246_);
v_res_3249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3249_, 0, _res.v0);
}
lean_dec(v___y_3246_);
lean_dec_ref(v___y_3245_);
lean_dec(v___y_3244_);
lean_dec_ref(v___y_3243_);
return v_res_3249_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11(lean_object* v_acc_3250_, lean_object* v_declInfos_3251_, lean_object* v_k_3252_, uint8_t v_kind_3253_, lean_object* v_name_3254_, uint8_t v_bi_3255_, lean_object* v_type_3256_, uint8_t v_kind_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_){
_start:
{
lean_object* v___x_3263_; lean_object* v___f_3264_; lean_object* v___y_3265_; uint8_t v___y_3266_; 
v___x_3263_ = lean_box(v_kind_3253_);
v___f_3264_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___lam__0___boxed), 10, 4);
lean_closure_set(v___f_3264_, 0, v_acc_3250_);
lean_closure_set(v___f_3264_, 1, v_declInfos_3251_);
lean_closure_set(v___f_3264_, 2, v_k_3252_);
lean_closure_set(v___f_3264_, 3, v___x_3263_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3254_, v_bi_3255_, v_type_3256_, v___f_3264_, v_kind_3257_, v___y_3258_, v___y_3259_, v___y_3260_, v___y_3261_);
v___y_3265_ = _res.v0;
v___y_3266_ = _res.v1;
}
if (v___y_3266_ == 0)
{
uint8_t v_tag_3267_; 
v_tag_3267_ = 0;
struct lean_results_1 _res = {v___y_3265_, v_tag_3267_};
return _res;
}
else
{
uint8_t v_tag_3268_; 
v_tag_3268_ = 1;
struct lean_results_1 _res = {v___y_3265_, v_tag_3268_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9(lean_object* v_declInfos_3269_, lean_object* v_k_3270_, uint8_t v_kind_3271_, lean_object* v_acc_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_){
_start:
{
lean_object* v___x_3278_; lean_object* v_toApplicative_3279_; lean_object* v_toFunctor_3280_; lean_object* v_toSeq_3281_; lean_object* v_toSeqLeft_3282_; lean_object* v_toSeqRight_3283_; lean_object* v___f_3284_; lean_object* v___f_3285_; lean_object* v___f_3286_; lean_object* v___f_3287_; lean_object* v___x_3288_; lean_object* v___f_3289_; lean_object* v___f_3290_; lean_object* v___f_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v_toApplicative_3295_; lean_object* v___x_3297_; uint8_t v_isShared_3298_; uint8_t v_isSharedCheck_3346_; 
v___x_3278_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__1, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__1_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__1);
v_toApplicative_3279_ = lean_ctor_get(v___x_3278_, 0);
v_toFunctor_3280_ = lean_ctor_get(v_toApplicative_3279_, 0);
v_toSeq_3281_ = lean_ctor_get(v_toApplicative_3279_, 2);
v_toSeqLeft_3282_ = lean_ctor_get(v_toApplicative_3279_, 3);
v_toSeqRight_3283_ = lean_ctor_get(v_toApplicative_3279_, 4);
v___f_3284_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__2));
v___f_3285_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__3));
lean_inc_ref_n(v_toFunctor_3280_, 2);
v___f_3286_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3286_, 0, v_toFunctor_3280_);
v___f_3287_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3287_, 0, v_toFunctor_3280_);
v___x_3288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3288_, 0, v___f_3286_);
lean_ctor_set(v___x_3288_, 1, v___f_3287_);
lean_inc(v_toSeqRight_3283_);
v___f_3289_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3289_, 0, v_toSeqRight_3283_);
lean_inc(v_toSeqLeft_3282_);
v___f_3290_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3290_, 0, v_toSeqLeft_3282_);
lean_inc(v_toSeq_3281_);
v___f_3291_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3291_, 0, v_toSeq_3281_);
v___x_3292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3292_, 0, v___x_3288_);
lean_ctor_set(v___x_3292_, 1, v___f_3284_);
lean_ctor_set(v___x_3292_, 2, v___f_3291_);
lean_ctor_set(v___x_3292_, 3, v___f_3290_);
lean_ctor_set(v___x_3292_, 4, v___f_3289_);
v___x_3293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3293_, 0, v___x_3292_);
lean_ctor_set(v___x_3293_, 1, v___f_3285_);
v___x_3294_ = l_StateRefT_x27_instMonad___redArg(v___x_3293_);
v_toApplicative_3295_ = lean_ctor_get(v___x_3294_, 0);
v_isSharedCheck_3346_ = !lean_is_exclusive(v___x_3294_);
if (v_isSharedCheck_3346_ == 0)
{
lean_object* v_unused_3347_; 
v_unused_3347_ = lean_ctor_get(v___x_3294_, 1);
lean_dec(v_unused_3347_);
v___x_3297_ = v___x_3294_;
v_isShared_3298_ = v_isSharedCheck_3346_;
goto v_resetjp_3296_;
}
else
{
lean_inc(v_toApplicative_3295_);
lean_dec(v___x_3294_);
v___x_3297_ = lean_box(0);
v_isShared_3298_ = v_isSharedCheck_3346_;
goto v_resetjp_3296_;
}
v_resetjp_3296_:
{
lean_object* v_toFunctor_3299_; lean_object* v_toSeq_3300_; lean_object* v_toSeqLeft_3301_; lean_object* v_toSeqRight_3302_; lean_object* v___x_3304_; uint8_t v_isShared_3305_; uint8_t v_isSharedCheck_3344_; 
v_toFunctor_3299_ = lean_ctor_get(v_toApplicative_3295_, 0);
v_toSeq_3300_ = lean_ctor_get(v_toApplicative_3295_, 2);
v_toSeqLeft_3301_ = lean_ctor_get(v_toApplicative_3295_, 3);
v_toSeqRight_3302_ = lean_ctor_get(v_toApplicative_3295_, 4);
v_isSharedCheck_3344_ = !lean_is_exclusive(v_toApplicative_3295_);
if (v_isSharedCheck_3344_ == 0)
{
lean_object* v_unused_3345_; 
v_unused_3345_ = lean_ctor_get(v_toApplicative_3295_, 1);
lean_dec(v_unused_3345_);
v___x_3304_ = v_toApplicative_3295_;
v_isShared_3305_ = v_isSharedCheck_3344_;
goto v_resetjp_3303_;
}
else
{
lean_inc(v_toSeqRight_3302_);
lean_inc(v_toSeqLeft_3301_);
lean_inc(v_toSeq_3300_);
lean_inc(v_toFunctor_3299_);
lean_dec(v_toApplicative_3295_);
v___x_3304_ = lean_box(0);
v_isShared_3305_ = v_isSharedCheck_3344_;
goto v_resetjp_3303_;
}
v_resetjp_3303_:
{
lean_object* v___f_3306_; lean_object* v___f_3307_; lean_object* v___f_3308_; lean_object* v___f_3309_; lean_object* v___x_3310_; lean_object* v___f_3311_; lean_object* v___f_3312_; lean_object* v___f_3313_; lean_object* v___x_3315_; 
v___f_3306_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__4));
v___f_3307_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__5));
lean_inc_ref(v_toFunctor_3299_);
v___f_3308_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3308_, 0, v_toFunctor_3299_);
v___f_3309_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3309_, 0, v_toFunctor_3299_);
v___x_3310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3310_, 0, v___f_3308_);
lean_ctor_set(v___x_3310_, 1, v___f_3309_);
v___f_3311_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3311_, 0, v_toSeqRight_3302_);
v___f_3312_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3312_, 0, v_toSeqLeft_3301_);
v___f_3313_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3313_, 0, v_toSeq_3300_);
if (v_isShared_3305_ == 0)
{
lean_ctor_set(v___x_3304_, 4, v___f_3311_);
lean_ctor_set(v___x_3304_, 3, v___f_3312_);
lean_ctor_set(v___x_3304_, 2, v___f_3313_);
lean_ctor_set(v___x_3304_, 1, v___f_3306_);
lean_ctor_set(v___x_3304_, 0, v___x_3310_);
v___x_3315_ = v___x_3304_;
goto v_reusejp_3314_;
}
else
{
lean_object* v_reuseFailAlloc_3343_; 
v_reuseFailAlloc_3343_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3343_, 0, v___x_3310_);
lean_ctor_set(v_reuseFailAlloc_3343_, 1, v___f_3306_);
lean_ctor_set(v_reuseFailAlloc_3343_, 2, v___f_3313_);
lean_ctor_set(v_reuseFailAlloc_3343_, 3, v___f_3312_);
lean_ctor_set(v_reuseFailAlloc_3343_, 4, v___f_3311_);
v___x_3315_ = v_reuseFailAlloc_3343_;
goto v_reusejp_3314_;
}
v_reusejp_3314_:
{
lean_object* v___x_3317_; 
if (v_isShared_3298_ == 0)
{
lean_ctor_set(v___x_3297_, 1, v___f_3307_);
lean_ctor_set(v___x_3297_, 0, v___x_3315_);
v___x_3317_ = v___x_3297_;
goto v_reusejp_3316_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v___x_3315_);
lean_ctor_set(v_reuseFailAlloc_3342_, 1, v___f_3307_);
v___x_3317_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3316_;
}
v_reusejp_3316_:
{
lean_object* v___x_3318_; lean_object* v___x_3319_; uint8_t v___x_3320_; 
v___x_3318_ = lean_array_get_size(v_acc_3272_);
v___x_3319_ = lean_array_get_size(v_declInfos_3269_);
v___x_3320_ = lean_nat_dec_lt(v___x_3318_, v___x_3319_);
if (v___x_3320_ == 0)
{
lean_object* v___x_3321_; 
lean_dec_ref(v___x_3317_);
lean_dec_ref(v_declInfos_3269_);
lean_inc(v___y_3276_);
lean_inc_ref(v___y_3275_);
lean_inc(v___y_3274_);
lean_inc_ref(v___y_3273_);
v___x_3321_ = lean_apply_6(v_k_3270_, v_acc_3272_, v___y_3273_, v___y_3274_, v___y_3275_, v___y_3276_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3321_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3321_);
lean_dec_ref(v___x_3321_);
return _res;
}
else
{
lean_object* v___x_3322_; uint8_t v___x_3323_; lean_object* v___x_3324_; lean_object* v___f_3325_; lean_object* v___f_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v_snd_3331_; lean_object* v_fst_3332_; lean_object* v_fst_3333_; lean_object* v_snd_3334_; lean_object* v___x_3335_; 
v___x_3322_ = lean_box(0);
v___x_3323_ = 0;
v___x_3324_ = l_Lean_instInhabitedExpr;
v___f_3325_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3325_, 0, v___x_3317_);
lean_closure_set(v___f_3325_, 1, v___x_3324_);
v___f_3326_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3326_, 0, v___f_3325_);
v___x_3327_ = lean_box(v___x_3323_);
v___x_3328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3328_, 0, v___x_3327_);
lean_ctor_set(v___x_3328_, 1, v___f_3326_);
v___x_3329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3329_, 0, v___x_3322_);
lean_ctor_set(v___x_3329_, 1, v___x_3328_);
v___x_3330_ = lean_array_get(v___x_3329_, v_declInfos_3269_, v___x_3318_);
lean_dec_ref_known(v___x_3329_, 2);
v_snd_3331_ = lean_ctor_get(v___x_3330_, 1);
lean_inc(v_snd_3331_);
v_fst_3332_ = lean_ctor_get(v___x_3330_, 0);
lean_inc(v_fst_3332_);
lean_dec(v___x_3330_);
v_fst_3333_ = lean_ctor_get(v_snd_3331_, 0);
lean_inc(v_fst_3333_);
v_snd_3334_ = lean_ctor_get(v_snd_3331_, 1);
lean_inc(v_snd_3334_);
lean_dec(v_snd_3331_);
lean_inc(v___y_3276_);
lean_inc_ref(v___y_3275_);
lean_inc(v___y_3274_);
lean_inc_ref(v___y_3273_);
lean_inc_ref(v_acc_3272_);
v___x_3335_ = lean_apply_6(v_snd_3334_, v_acc_3272_, v___y_3273_, v___y_3274_, v___y_3275_, v___y_3276_, lean_box(0));
if (lean_ptr_tag(v___x_3335_) == 0)
{
lean_object* v_a_3336_; uint8_t v___x_3337_; 
v_a_3336_ = lean_ctor_get(v___x_3335_, 0);
lean_inc(v_a_3336_);
lean_dec_ref_known(v___x_3335_, 1);
v___x_3337_ = lean_unbox(v_fst_3333_);
lean_dec(v_fst_3333_);
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11(v_acc_3272_, v_declInfos_3269_, v_k_3270_, v_kind_3271_, v_fst_3332_, v___x_3337_, v_a_3336_, v_kind_3271_, v___y_3273_, v___y_3274_, v___y_3275_, v___y_3276_);
}
else
{
lean_object* v_a_3340_; uint8_t v_tag_3341_; 
lean_dec(v_fst_3333_);
lean_dec(v_fst_3332_);
lean_dec_ref(v_acc_3272_);
lean_dec_ref(v_k_3270_);
lean_dec_ref(v_declInfos_3269_);
v_a_3340_ = lean_ctor_get(v___x_3335_, 0);
lean_inc(v_a_3340_);
lean_dec_ref_known(v___x_3335_, 1);
v_tag_3341_ = 1;
struct lean_results_1 _res = {v_a_3340_, v_tag_3341_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___lam__0(lean_object* v_acc_3348_, lean_object* v_declInfos_3349_, lean_object* v_k_3350_, uint8_t v_kind_3351_, lean_object* v_b_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_){
_start:
{
lean_object* v___x_3358_; 
v___x_3358_ = lean_array_push(v_acc_3348_, v_b_3352_);
return l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9(v_declInfos_3349_, v_k_3350_, v_kind_3351_, v___x_3358_, v___y_3353_, v___y_3354_, v___y_3355_, v___y_3356_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___boxed(lean_object* v_acc_3361_, lean_object* v_declInfos_3362_, lean_object* v_k_3363_, lean_object* v_kind_3364_, lean_object* v_name_3365_, lean_object* v_bi_3366_, lean_object* v_type_3367_, lean_object* v_kind_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_){
_start:
{
uint8_t v_kind_boxed_3374_; uint8_t v_bi_boxed_3375_; uint8_t v_kind_boxed_3376_; lean_object* v_res_3377_; 
v_kind_boxed_3374_ = lean_unbox(v_kind_3364_);
v_bi_boxed_3375_ = lean_unbox(v_bi_3366_);
v_kind_boxed_3376_ = lean_unbox(v_kind_3368_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11(v_acc_3361_, v_declInfos_3362_, v_k_3363_, v_kind_boxed_3374_, v_name_3365_, v_bi_boxed_3375_, v_type_3367_, v_kind_boxed_3376_, v___y_3369_, v___y_3370_, v___y_3371_, v___y_3372_);
v_res_3377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3377_, 0, _res.v0);
}
lean_dec(v___y_3372_);
lean_dec_ref(v___y_3371_);
lean_dec(v___y_3370_);
lean_dec_ref(v___y_3369_);
return v_res_3377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___boxed(lean_object* v_declInfos_3378_, lean_object* v_k_3379_, lean_object* v_kind_3380_, lean_object* v_acc_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_){
_start:
{
uint8_t v_kind_boxed_3387_; lean_object* v_res_3388_; 
v_kind_boxed_3387_ = lean_unbox(v_kind_3380_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9(v_declInfos_3378_, v_k_3379_, v_kind_boxed_3387_, v_acc_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
v_res_3388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3388_, 0, _res.v0);
}
lean_dec(v___y_3385_);
lean_dec_ref(v___y_3384_);
lean_dec(v___y_3383_);
lean_dec_ref(v___y_3382_);
return v_res_3388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8(lean_object* v_declInfos_3389_, lean_object* v_k_3390_, uint8_t v_kind_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_){
_start:
{
lean_object* v___x_3397_; 
v___x_3397_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0));
return l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9(v_declInfos_3389_, v_k_3390_, v_kind_3391_, v___x_3397_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8___boxed(lean_object* v_declInfos_3400_, lean_object* v_k_3401_, lean_object* v_kind_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_){
_start:
{
uint8_t v_kind_boxed_3408_; lean_object* v_res_3409_; 
v_kind_boxed_3408_ = lean_unbox(v_kind_3402_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8(v_declInfos_3400_, v_k_3401_, v_kind_boxed_3408_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_);
v_res_3409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3409_, 0, _res.v0);
}
lean_dec(v___y_3406_);
lean_dec_ref(v___y_3405_);
lean_dec(v___y_3404_);
lean_dec_ref(v___y_3403_);
return v_res_3409_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7(lean_object* v_declInfos_3410_, lean_object* v_k_3411_, uint8_t v_kind_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_){
_start:
{
size_t v_sz_3418_; size_t v___x_3419_; lean_object* v___x_3420_; 
v_sz_3418_ = lean_array_size(v_declInfos_3410_);
v___x_3419_ = ((size_t)0ULL);
v___x_3420_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__7(v_sz_3418_, v___x_3419_, v_declInfos_3410_);
return l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8(v___x_3420_, v_k_3411_, v_kind_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7___boxed(lean_object* v_declInfos_3423_, lean_object* v_k_3424_, lean_object* v_kind_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_){
_start:
{
uint8_t v_kind_boxed_3431_; lean_object* v_res_3432_; 
v_kind_boxed_3431_ = lean_unbox(v_kind_3425_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7(v_declInfos_3423_, v_k_3424_, v_kind_boxed_3431_, v___y_3426_, v___y_3427_, v___y_3428_, v___y_3429_);
v_res_3432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3432_, 0, _res.v0);
}
lean_dec(v___y_3429_);
lean_dec_ref(v___y_3428_);
lean_dec(v___y_3427_);
lean_dec_ref(v___y_3426_);
return v_res_3432_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__1(void){
_start:
{
lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___x_3434_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__2));
v___x_3435_ = lean_unsigned_to_nat(4u);
v___x_3436_ = lean_unsigned_to_nat(203u);
v___x_3437_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__0));
v___x_3438_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__0));
v___x_3439_ = l_mkPanicMessageWithDecl(v___x_3438_, v___x_3437_, v___x_3436_, v___x_3435_, v___x_3434_);
return v___x_3439_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__5(void){
_start:
{
lean_object* v___x_3445_; lean_object* v___x_3446_; 
v___x_3445_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__4));
v___x_3446_ = l_Lean_stringToMessageData(v___x_3445_);
return v___x_3446_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__7(void){
_start:
{
lean_object* v___x_3448_; lean_object* v___x_3449_; 
v___x_3448_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__6));
v___x_3449_ = l_Lean_stringToMessageData(v___x_3448_);
return v___x_3449_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2(lean_object* v_nParams_3450_, lean_object* v_numMotives_3451_, lean_object* v_numMinors_3452_, lean_object* v___x_3453_, lean_object* v_all_3454_, lean_object* v___x_3455_, lean_object* v___x_3456_, lean_object* v_head_3457_, lean_object* v_tail_3458_, lean_object* v_recName_3459_, lean_object* v_brecOnGoName_3460_, lean_object* v_levelParams_3461_, lean_object* v_brecOnName_3462_, lean_object* v_brecOnEqName_3463_, lean_object* v_type_3464_, lean_object* v_refArgs_3465_, lean_object* v_refBody_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_){
_start:
{
lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; uint8_t v___x_3475_; 
v___x_3472_ = lean_nat_add(v_nParams_3450_, v_numMotives_3451_);
v___x_3473_ = lean_nat_add(v___x_3472_, v_numMinors_3452_);
v___x_3474_ = lean_array_get_size(v_refArgs_3465_);
v___x_3475_ = lean_nat_dec_lt(v___x_3473_, v___x_3474_);
if (v___x_3475_ == 0)
{
lean_object* v___x_3476_; 
lean_dec(v___x_3473_);
lean_dec(v___x_3472_);
lean_dec_ref(v_refArgs_3465_);
lean_dec_ref(v_type_3464_);
lean_dec(v_brecOnEqName_3463_);
lean_dec(v_brecOnName_3462_);
lean_dec(v_levelParams_3461_);
lean_dec(v_brecOnGoName_3460_);
lean_dec(v_recName_3459_);
lean_dec(v_tail_3458_);
lean_dec(v_head_3457_);
lean_dec_ref(v___x_3456_);
lean_dec(v___x_3455_);
lean_dec_ref(v_all_3454_);
lean_dec(v___x_3453_);
lean_dec(v_nParams_3450_);
v___x_3476_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__1, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__1_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__1);
return l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0(v___x_3476_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_);
}
else
{
lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; lean_object* v___x_3484_; 
v___x_3479_ = lean_unsigned_to_nat(0u);
lean_inc(v_nParams_3450_);
lean_inc_ref_n(v_refArgs_3465_, 2);
v___x_3480_ = l_Array_toSubarray___redArg(v_refArgs_3465_, v___x_3479_, v_nParams_3450_);
lean_inc(v___x_3472_);
v___x_3481_ = l_Array_toSubarray___redArg(v_refArgs_3465_, v_nParams_3450_, v___x_3472_);
v___x_3482_ = l_Subarray_copy___redArg(v___x_3481_);
v___x_3483_ = l_Lean_Expr_getAppFn(v_refBody_3466_);
v___x_3484_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0(v___x_3482_, v___x_3483_);
lean_dec_ref(v___x_3483_);
if (lean_obj_tag(v___x_3484_) == 1)
{
lean_object* v_val_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; lean_object* v___f_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; 
lean_dec_ref(v_type_3464_);
v_val_3485_ = lean_ctor_get(v___x_3484_, 0);
lean_inc(v_val_3485_);
lean_dec_ref_known(v___x_3484_, 1);
lean_inc_n(v___x_3473_, 2);
lean_inc_ref_n(v_refArgs_3465_, 2);
v___x_3486_ = l_Array_toSubarray___redArg(v_refArgs_3465_, v___x_3472_, v___x_3473_);
v___x_3487_ = l_Subarray_copy___redArg(v___x_3480_);
v___x_3488_ = l_Subarray_copy___redArg(v___x_3486_);
v___x_3489_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v___x_3482_);
lean_inc_ref(v___x_3487_);
lean_inc(v___x_3453_);
v___f_3490_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___boxed), 8, 7);
lean_closure_set(v___f_3490_, 0, v___x_3453_);
lean_closure_set(v___f_3490_, 1, v___x_3487_);
lean_closure_set(v___f_3490_, 2, v___x_3482_);
lean_closure_set(v___f_3490_, 3, v_all_3454_);
lean_closure_set(v___f_3490_, 4, v___x_3455_);
lean_closure_set(v___f_3490_, 5, v___x_3479_);
lean_closure_set(v___f_3490_, 6, v___x_3489_);
v___x_3491_ = lean_nat_sub(v___x_3474_, v___x_3489_);
lean_inc(v___x_3491_);
v___x_3492_ = l_Array_toSubarray___redArg(v_refArgs_3465_, v___x_3473_, v___x_3491_);
v___x_3493_ = l_Subarray_copy___redArg(v___x_3492_);
v___x_3494_ = lean_array_get(v___x_3456_, v_refArgs_3465_, v___x_3491_);
lean_dec(v___x_3491_);
lean_dec_ref(v_refArgs_3465_);
lean_inc(v___x_3494_);
v___x_3495_ = lean_infer_type(v___x_3494_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_);
if (lean_ptr_tag(v___x_3495_) == 0)
{
lean_object* v_a_3496_; lean_object* v___x_3497_; 
v_a_3496_ = lean_ctor_get(v___x_3495_, 0);
lean_inc(v_a_3496_);
lean_dec_ref_known(v___x_3495_, 1);
v___x_3497_ = lean_infer_type(v_a_3496_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_);
if (lean_ptr_tag(v___x_3497_) == 0)
{
lean_object* v_a_3498_; lean_object* v___y_3499_; uint8_t v___y_3500_; 
v_a_3498_ = lean_ctor_get(v___x_3497_, 0);
lean_inc(v_a_3498_);
lean_dec_ref_known(v___x_3497_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_typeFormerTypeLevel(v_a_3498_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_);
v___y_3499_ = _res.v0;
v___y_3500_ = _res.v1;
}
if (v___y_3500_ == 0)
{
if (lean_obj_tag(v___y_3499_) == 1)
{
lean_object* v_val_3501_; lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___f_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; size_t v_sz_3514_; size_t v___x_3515_; lean_object* v___y_3516_; uint8_t v___y_3517_; 
v_val_3501_ = lean_ctor_get(v___y_3499_, 0);
lean_inc(v_val_3501_);
lean_dec_ref_known(v___y_3499_, 1);
v___x_3502_ = l_Lean_mkLevelMax(v_val_3501_, v_head_3457_);
v___x_3503_ = lean_array_get_size(v___x_3482_);
v___x_3504_ = l_Array_ofFn___redArg(v___x_3503_, v___f_3490_);
v___x_3505_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__2));
v___x_3506_ = lean_array_get_size(v___x_3504_);
lean_inc_ref(v___x_3504_);
v___x_3507_ = l_Array_toSubarray___redArg(v___x_3504_, v___x_3479_, v___x_3506_);
v___x_3508_ = lean_box(v___x_3475_);
lean_inc(v___x_3473_);
lean_inc_ref(v___x_3482_);
lean_inc_ref(v___x_3507_);
v___f_3509_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1___boxed), 28, 22);
lean_closure_set(v___f_3509_, 0, v___x_3502_);
lean_closure_set(v___f_3509_, 1, v_tail_3458_);
lean_closure_set(v___f_3509_, 2, v_recName_3459_);
lean_closure_set(v___f_3509_, 3, v___x_3487_);
lean_closure_set(v___f_3509_, 4, v___x_3507_);
lean_closure_set(v___f_3509_, 5, v___x_3482_);
lean_closure_set(v___f_3509_, 6, v___x_3473_);
lean_closure_set(v___f_3509_, 7, v___x_3474_);
lean_closure_set(v___f_3509_, 8, v___x_3488_);
lean_closure_set(v___f_3509_, 9, v___x_3504_);
lean_closure_set(v___f_3509_, 10, v___x_3493_);
lean_closure_set(v___f_3509_, 11, v___x_3494_);
lean_closure_set(v___f_3509_, 12, v___x_3489_);
lean_closure_set(v___f_3509_, 13, v___x_3456_);
lean_closure_set(v___f_3509_, 14, v_val_3485_);
lean_closure_set(v___f_3509_, 15, v___x_3508_);
lean_closure_set(v___f_3509_, 16, v_brecOnGoName_3460_);
lean_closure_set(v___f_3509_, 17, v_levelParams_3461_);
lean_closure_set(v___f_3509_, 18, v___x_3479_);
lean_closure_set(v___f_3509_, 19, v___x_3453_);
lean_closure_set(v___f_3509_, 20, v_brecOnName_3462_);
lean_closure_set(v___f_3509_, 21, v_brecOnEqName_3463_);
v___x_3510_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__3));
v___x_3511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3511_, 0, v___x_3510_);
lean_ctor_set(v___x_3511_, 1, v___x_3503_);
v___x_3512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3512_, 0, v___x_3507_);
lean_ctor_set(v___x_3512_, 1, v___x_3511_);
v___x_3513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3513_, 0, v___x_3505_);
lean_ctor_set(v___x_3513_, 1, v___x_3512_);
v_sz_3514_ = lean_array_size(v___x_3482_);
v___x_3515_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6(v___x_3473_, v___x_3474_, v___x_3482_, v_sz_3514_, v___x_3515_, v___x_3513_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_);
v___y_3516_ = _res.v0;
v___y_3517_ = _res.v1;
}
lean_dec_ref(v___x_3482_);
lean_dec(v___x_3473_);
if (v___y_3517_ == 0)
{
lean_object* v_fst_3518_; uint8_t v___x_3519_; 
v_fst_3518_ = lean_ctor_get(v___y_3516_, 0);
lean_inc(v_fst_3518_);
lean_dec(v___y_3516_);
v___x_3519_ = 0;
return l_Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7(v_fst_3518_, v___f_3509_, v___x_3519_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_);
}
else
{
uint8_t v_tag_3522_; 
lean_dec_ref(v___f_3509_);
v_tag_3522_ = 1;
struct lean_results_1 _res = {v___y_3516_, v_tag_3522_};
return _res;
}
}
else
{
lean_object* v___x_3523_; lean_object* v___x_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; 
lean_dec(v___y_3499_);
lean_dec_ref(v___x_3493_);
lean_dec_ref(v___f_3490_);
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___x_3487_);
lean_dec(v_val_3485_);
lean_dec_ref(v___x_3482_);
lean_dec(v___x_3473_);
lean_dec(v_brecOnEqName_3463_);
lean_dec(v_brecOnName_3462_);
lean_dec(v_levelParams_3461_);
lean_dec(v_brecOnGoName_3460_);
lean_dec(v_recName_3459_);
lean_dec(v_tail_3458_);
lean_dec(v_head_3457_);
lean_dec_ref(v___x_3456_);
lean_dec(v___x_3453_);
v___x_3523_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5);
v___x_3524_ = l_Lean_MessageData_ofExpr(v___x_3494_);
v___x_3525_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3525_, 0, v___x_3523_);
lean_ctor_set(v___x_3525_, 1, v___x_3524_);
v___x_3526_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7);
v___x_3527_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3527_, 0, v___x_3525_);
lean_ctor_set(v___x_3527_, 1, v___x_3526_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_3527_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_);
}
}
else
{
uint8_t v_tag_3530_; 
lean_dec(v___x_3494_);
lean_dec_ref(v___x_3493_);
lean_dec_ref(v___f_3490_);
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___x_3487_);
lean_dec(v_val_3485_);
lean_dec_ref(v___x_3482_);
lean_dec(v___x_3473_);
lean_dec(v_brecOnEqName_3463_);
lean_dec(v_brecOnName_3462_);
lean_dec(v_levelParams_3461_);
lean_dec(v_brecOnGoName_3460_);
lean_dec(v_recName_3459_);
lean_dec(v_tail_3458_);
lean_dec(v_head_3457_);
lean_dec_ref(v___x_3456_);
lean_dec(v___x_3453_);
v_tag_3530_ = 1;
struct lean_results_1 _res = {v___y_3499_, v_tag_3530_};
return _res;
}
}
else
{
lean_object* v_a_3531_; uint8_t v_tag_3532_; 
lean_dec(v___x_3494_);
lean_dec_ref(v___x_3493_);
lean_dec_ref(v___f_3490_);
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___x_3487_);
lean_dec(v_val_3485_);
lean_dec_ref(v___x_3482_);
lean_dec(v___x_3473_);
lean_dec(v_brecOnEqName_3463_);
lean_dec(v_brecOnName_3462_);
lean_dec(v_levelParams_3461_);
lean_dec(v_brecOnGoName_3460_);
lean_dec(v_recName_3459_);
lean_dec(v_tail_3458_);
lean_dec(v_head_3457_);
lean_dec_ref(v___x_3456_);
lean_dec(v___x_3453_);
v_a_3531_ = lean_ctor_get(v___x_3497_, 0);
lean_inc(v_a_3531_);
lean_dec_ref_known(v___x_3497_, 1);
v_tag_3532_ = 1;
struct lean_results_1 _res = {v_a_3531_, v_tag_3532_};
return _res;
}
}
else
{
lean_object* v_a_3533_; uint8_t v_tag_3534_; 
lean_dec(v___x_3494_);
lean_dec_ref(v___x_3493_);
lean_dec_ref(v___f_3490_);
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___x_3487_);
lean_dec(v_val_3485_);
lean_dec_ref(v___x_3482_);
lean_dec(v___x_3473_);
lean_dec(v_brecOnEqName_3463_);
lean_dec(v_brecOnName_3462_);
lean_dec(v_levelParams_3461_);
lean_dec(v_brecOnGoName_3460_);
lean_dec(v_recName_3459_);
lean_dec(v_tail_3458_);
lean_dec(v_head_3457_);
lean_dec_ref(v___x_3456_);
lean_dec(v___x_3453_);
v_a_3533_ = lean_ctor_get(v___x_3495_, 0);
lean_inc(v_a_3533_);
lean_dec_ref_known(v___x_3495_, 1);
v_tag_3534_ = 1;
struct lean_results_1 _res = {v_a_3533_, v_tag_3534_};
return _res;
}
}
else
{
lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; 
lean_dec(v___x_3484_);
lean_dec_ref(v___x_3480_);
lean_dec(v___x_3473_);
lean_dec(v___x_3472_);
lean_dec_ref(v_refArgs_3465_);
lean_dec(v_brecOnEqName_3463_);
lean_dec(v_brecOnName_3462_);
lean_dec(v_levelParams_3461_);
lean_dec(v_brecOnGoName_3460_);
lean_dec(v_recName_3459_);
lean_dec(v_tail_3458_);
lean_dec(v_head_3457_);
lean_dec_ref(v___x_3456_);
lean_dec(v___x_3455_);
lean_dec_ref(v_all_3454_);
lean_dec(v___x_3453_);
v___x_3535_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__5, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__5_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__5);
v___x_3536_ = l_Lean_MessageData_ofExpr(v_type_3464_);
v___x_3537_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3537_, 0, v___x_3535_);
lean_ctor_set(v___x_3537_, 1, v___x_3536_);
v___x_3538_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__7, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__7_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__7);
v___x_3539_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3537_);
lean_ctor_set(v___x_3539_, 1, v___x_3538_);
v___x_3540_ = lean_array_to_list(v___x_3482_);
v___x_3541_ = lean_box(0);
v___x_3542_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__1(v___x_3540_, v___x_3541_);
v___x_3543_ = l_Lean_MessageData_ofList(v___x_3542_);
v___x_3544_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3544_, 0, v___x_3539_);
lean_ctor_set(v___x_3544_, 1, v___x_3543_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_3544_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___boxed(lean_object** _args){
lean_object* v_nParams_3547_ = _args[0];
lean_object* v_numMotives_3548_ = _args[1];
lean_object* v_numMinors_3549_ = _args[2];
lean_object* v___x_3550_ = _args[3];
lean_object* v_all_3551_ = _args[4];
lean_object* v___x_3552_ = _args[5];
lean_object* v___x_3553_ = _args[6];
lean_object* v_head_3554_ = _args[7];
lean_object* v_tail_3555_ = _args[8];
lean_object* v_recName_3556_ = _args[9];
lean_object* v_brecOnGoName_3557_ = _args[10];
lean_object* v_levelParams_3558_ = _args[11];
lean_object* v_brecOnName_3559_ = _args[12];
lean_object* v_brecOnEqName_3560_ = _args[13];
lean_object* v_type_3561_ = _args[14];
lean_object* v_refArgs_3562_ = _args[15];
lean_object* v_refBody_3563_ = _args[16];
lean_object* v___y_3564_ = _args[17];
lean_object* v___y_3565_ = _args[18];
lean_object* v___y_3566_ = _args[19];
lean_object* v___y_3567_ = _args[20];
lean_object* v___y_3568_ = _args[21];
_start:
{
lean_object* v_res_3569_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2(v_nParams_3547_, v_numMotives_3548_, v_numMinors_3549_, v___x_3550_, v_all_3551_, v___x_3552_, v___x_3553_, v_head_3554_, v_tail_3555_, v_recName_3556_, v_brecOnGoName_3557_, v_levelParams_3558_, v_brecOnName_3559_, v_brecOnEqName_3560_, v_type_3561_, v_refArgs_3562_, v_refBody_3563_, v___y_3564_, v___y_3565_, v___y_3566_, v___y_3567_);
v_res_3569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3569_, 0, _res.v0);
}
lean_dec(v___y_3567_);
lean_dec_ref(v___y_3566_);
lean_dec(v___y_3565_);
lean_dec_ref(v___y_3564_);
lean_dec_ref(v_refBody_3563_);
lean_dec(v_numMinors_3549_);
lean_dec(v_numMotives_3548_);
return v_res_3569_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(lean_object* v_recName_3572_, lean_object* v_nParams_3573_, lean_object* v_all_3574_, lean_object* v_brecOnName_3575_, lean_object* v_a_3576_, lean_object* v_a_3577_, lean_object* v_a_3578_, lean_object* v_a_3579_){
_start:
{
lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v_brecOnGoName_3584_; lean_object* v___x_3585_; lean_object* v_brecOnEqName_3586_; lean_object* v___y_3587_; uint8_t v___y_3588_; 
v___x_3581_ = l_Lean_instInhabitedExpr;
v___x_3582_ = lean_box(0);
v___x_3583_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__0));
lean_inc_n(v_brecOnName_3575_, 2);
v_brecOnGoName_3584_ = l_Lean_Name_str___override(v_brecOnName_3575_, v___x_3583_);
v___x_3585_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__1));
v_brecOnEqName_3586_ = l_Lean_Name_str___override(v_brecOnName_3575_, v___x_3585_);
lean_inc(v_recName_3572_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_recName_3572_, v_a_3576_, v_a_3577_, v_a_3578_, v_a_3579_);
v___y_3587_ = _res.v0;
v___y_3588_ = _res.v1;
}
if (v___y_3588_ == 0)
{
if (lean_obj_tag(v___y_3587_) == 7)
{
lean_object* v_val_3589_; lean_object* v_toConstantVal_3590_; lean_object* v_numMotives_3591_; lean_object* v_numMinors_3592_; lean_object* v_levelParams_3593_; lean_object* v_type_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; 
v_val_3589_ = lean_ctor_get(v___y_3587_, 0);
lean_inc_ref(v_val_3589_);
lean_dec_ref_known(v___y_3587_, 1);
v_toConstantVal_3590_ = lean_ctor_get(v_val_3589_, 0);
lean_inc_ref(v_toConstantVal_3590_);
v_numMotives_3591_ = lean_ctor_get(v_val_3589_, 4);
lean_inc(v_numMotives_3591_);
v_numMinors_3592_ = lean_ctor_get(v_val_3589_, 5);
lean_inc(v_numMinors_3592_);
lean_dec_ref(v_val_3589_);
v_levelParams_3593_ = lean_ctor_get(v_toConstantVal_3590_, 1);
lean_inc_n(v_levelParams_3593_, 2);
v_type_3594_ = lean_ctor_get(v_toConstantVal_3590_, 2);
lean_inc_ref(v_type_3594_);
lean_dec_ref(v_toConstantVal_3590_);
v___x_3595_ = lean_box(0);
v___x_3596_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__1(v_levelParams_3593_, v___x_3595_);
if (lean_obj_tag(v___x_3596_) == 1)
{
lean_object* v_head_3597_; lean_object* v_tail_3598_; lean_object* v___f_3599_; uint8_t v___x_3600_; 
v_head_3597_ = lean_ctor_get(v___x_3596_, 0);
lean_inc(v_head_3597_);
v_tail_3598_ = lean_ctor_get(v___x_3596_, 1);
lean_inc(v_tail_3598_);
lean_inc_ref(v_type_3594_);
v___f_3599_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___boxed), 22, 15);
lean_closure_set(v___f_3599_, 0, v_nParams_3573_);
lean_closure_set(v___f_3599_, 1, v_numMotives_3591_);
lean_closure_set(v___f_3599_, 2, v_numMinors_3592_);
lean_closure_set(v___f_3599_, 3, v___x_3596_);
lean_closure_set(v___f_3599_, 4, v_all_3574_);
lean_closure_set(v___f_3599_, 5, v___x_3582_);
lean_closure_set(v___f_3599_, 6, v___x_3581_);
lean_closure_set(v___f_3599_, 7, v_head_3597_);
lean_closure_set(v___f_3599_, 8, v_tail_3598_);
lean_closure_set(v___f_3599_, 9, v_recName_3572_);
lean_closure_set(v___f_3599_, 10, v_brecOnGoName_3584_);
lean_closure_set(v___f_3599_, 11, v_levelParams_3593_);
lean_closure_set(v___f_3599_, 12, v_brecOnName_3575_);
lean_closure_set(v___f_3599_, 13, v_brecOnEqName_3586_);
lean_closure_set(v___f_3599_, 14, v_type_3594_);
v___x_3600_ = 0;
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_type_3594_, v___f_3599_, v___x_3600_, v_a_3576_, v_a_3577_, v_a_3578_, v_a_3579_);
}
else
{
lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; 
lean_dec(v___x_3596_);
lean_dec_ref(v_type_3594_);
lean_dec(v_levelParams_3593_);
lean_dec(v_numMinors_3592_);
lean_dec(v_numMotives_3591_);
lean_dec(v_brecOnEqName_3586_);
lean_dec(v_brecOnGoName_3584_);
lean_dec(v_brecOnName_3575_);
lean_dec_ref(v_all_3574_);
lean_dec(v_nParams_3573_);
v___x_3603_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1);
v___x_3604_ = l_Lean_MessageData_ofName(v_recName_3572_);
v___x_3605_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3605_, 0, v___x_3603_);
lean_ctor_set(v___x_3605_, 1, v___x_3604_);
v___x_3606_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3);
v___x_3607_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3607_, 0, v___x_3605_);
lean_ctor_set(v___x_3607_, 1, v___x_3606_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_3607_, v_a_3576_, v_a_3577_, v_a_3578_, v_a_3579_);
}
}
else
{
lean_object* v___x_3610_; uint8_t v_tag_3611_; 
lean_dec(v___y_3587_);
lean_dec(v_brecOnEqName_3586_);
lean_dec(v_brecOnGoName_3584_);
lean_dec(v_brecOnName_3575_);
lean_dec_ref(v_all_3574_);
lean_dec(v_nParams_3573_);
lean_dec(v_recName_3572_);
v___x_3610_ = lean_box(0);
v_tag_3611_ = 0;
struct lean_results_1 _res = {v___x_3610_, v_tag_3611_};
return _res;
}
}
else
{
uint8_t v_tag_3612_; 
lean_dec(v_brecOnEqName_3586_);
lean_dec(v_brecOnGoName_3584_);
lean_dec(v_brecOnName_3575_);
lean_dec_ref(v_all_3574_);
lean_dec(v_nParams_3573_);
lean_dec(v_recName_3572_);
v_tag_3612_ = 1;
struct lean_results_1 _res = {v___y_3587_, v_tag_3612_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___boxed(lean_object* v_recName_3613_, lean_object* v_nParams_3614_, lean_object* v_all_3615_, lean_object* v_brecOnName_3616_, lean_object* v_a_3617_, lean_object* v_a_3618_, lean_object* v_a_3619_, lean_object* v_a_3620_, lean_object* v_a_3621_){
_start:
{
lean_object* v_res_3622_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v_recName_3613_, v_nParams_3614_, v_all_3615_, v_brecOnName_3616_, v_a_3617_, v_a_3618_, v_a_3619_, v_a_3620_);
v_res_3622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3622_, 0, _res.v0);
}
lean_dec(v_a_3620_);
lean_dec_ref(v_a_3619_);
lean_dec(v_a_3618_);
lean_dec_ref(v_a_3617_);
return v_res_3622_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(lean_object* v_upperBound_3623_, lean_object* v___x_3624_, lean_object* v___x_3625_, lean_object* v___x_3626_, lean_object* v___x_3627_, lean_object* v_a_3628_, lean_object* v_b_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_){
_start:
{
uint8_t v___x_3635_; 
v___x_3635_ = lean_nat_dec_lt(v_a_3628_, v_upperBound_3623_);
if (v___x_3635_ == 0)
{
uint8_t v_tag_3636_; 
lean_dec(v_a_3628_);
lean_dec_ref(v___x_3627_);
lean_dec(v___x_3626_);
lean_dec(v___x_3625_);
lean_dec(v___x_3624_);
v_tag_3636_ = 0;
struct lean_results_1 _res = {v_b_3629_, v_tag_3636_};
return _res;
}
else
{
lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___y_3642_; uint8_t v___y_3643_; 
v___x_3637_ = lean_box(0);
v___x_3638_ = lean_unsigned_to_nat(1u);
v___x_3639_ = lean_nat_add(v_a_3628_, v___x_3638_);
lean_dec(v_a_3628_);
lean_inc_n(v___x_3639_, 2);
lean_inc(v___x_3624_);
v___x_3640_ = lean_name_append_index_after(v___x_3624_, v___x_3639_);
lean_inc(v___x_3625_);
v___x_3641_ = lean_name_append_index_after(v___x_3625_, v___x_3639_);
lean_inc_ref(v___x_3627_);
lean_inc(v___x_3626_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v___x_3640_, v___x_3626_, v___x_3627_, v___x_3641_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_);
v___y_3642_ = _res.v0;
v___y_3643_ = _res.v1;
}
if (v___y_3643_ == 0)
{
lean_dec(v___y_3642_);
v_a_3628_ = v___x_3639_;
v_b_3629_ = v___x_3637_;
goto _start;
}
else
{
lean_dec(v___x_3639_);
lean_dec_ref(v___x_3627_);
lean_dec(v___x_3626_);
lean_dec(v___x_3625_);
lean_dec(v___x_3624_);
struct lean_results_1 _res = {v___y_3642_, v___y_3643_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg___boxed(lean_object* v_upperBound_3646_, lean_object* v___x_3647_, lean_object* v___x_3648_, lean_object* v___x_3649_, lean_object* v___x_3650_, lean_object* v_a_3651_, lean_object* v_b_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_){
_start:
{
lean_object* v_res_3658_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_upperBound_3646_, v___x_3647_, v___x_3648_, v___x_3649_, v___x_3650_, v_a_3651_, v_b_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_);
v_res_3658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3658_, 0, _res.v0);
}
lean_dec(v___y_3656_);
lean_dec_ref(v___y_3655_);
lean_dec(v___y_3654_);
lean_dec_ref(v___y_3653_);
lean_dec(v_upperBound_3646_);
return v_res_3658_;
}
}
static lean_object* _init_l_Lean_mkBRecOn___closed__2(void){
_start:
{
lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; 
v___x_3663_ = ((lean_object*)(l_Lean_mkBRecOn___closed__1));
v___x_3664_ = ((lean_object*)(l_Lean_mkBelow___closed__5));
v___x_3665_ = l_Lean_Name_append(v___x_3664_, v___x_3663_);
return v___x_3665_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkBRecOn(lean_object* v_indName_3666_, lean_object* v_a_3667_, lean_object* v_a_3668_, lean_object* v_a_3669_, lean_object* v_a_3670_){
_start:
{
lean_object* v_toCold_3672_; lean_object* v_options_3673_; lean_object* v_inheritedTraceOptions_3674_; uint8_t v_hasTrace_3675_; lean_object* v___x_3676_; 
v_toCold_3672_ = lean_ctor_get(v_a_3669_, 0);
v_options_3673_ = lean_ctor_get(v_toCold_3672_, 2);
v_inheritedTraceOptions_3674_ = lean_ctor_get(v_toCold_3672_, 11);
v_hasTrace_3675_ = lean_ctor_get_uint8(v_options_3673_, sizeof(void*)*1);
v___x_3676_ = lean_box(0);
if (v_hasTrace_3675_ == 0)
{
lean_object* v___y_3677_; uint8_t v___y_3678_; 
lean_inc(v_indName_3666_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_3666_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3677_ = _res.v0;
v___y_3678_ = _res.v1;
}
if (v___y_3678_ == 0)
{
if (lean_obj_tag(v___y_3677_) == 5)
{
lean_object* v_val_3679_; uint8_t v_isRec_3680_; 
v_val_3679_ = lean_ctor_get(v___y_3677_, 0);
lean_inc_ref(v_val_3679_);
lean_dec_ref_known(v___y_3677_, 1);
v_isRec_3680_ = lean_ctor_get_uint8(v_val_3679_, sizeof(void*)*6);
if (v_isRec_3680_ == 0)
{
lean_object* v___x_3681_; uint8_t v_tag_3682_; 
lean_dec_ref(v_val_3679_);
lean_dec(v_indName_3666_);
v___x_3681_ = lean_box(0);
v_tag_3682_ = 0;
struct lean_results_1 _res = {v___x_3681_, v_tag_3682_};
return _res;
}
else
{
lean_object* v_toConstantVal_3683_; lean_object* v_numParams_3684_; lean_object* v_all_3685_; lean_object* v_numNested_3686_; lean_object* v_type_3687_; lean_object* v___y_3688_; uint8_t v___y_3689_; 
v_toConstantVal_3683_ = lean_ctor_get(v_val_3679_, 0);
lean_inc_ref(v_toConstantVal_3683_);
v_numParams_3684_ = lean_ctor_get(v_val_3679_, 1);
lean_inc(v_numParams_3684_);
v_all_3685_ = lean_ctor_get(v_val_3679_, 3);
lean_inc(v_all_3685_);
v_numNested_3686_ = lean_ctor_get(v_val_3679_, 5);
lean_inc(v_numNested_3686_);
lean_dec_ref(v_val_3679_);
v_type_3687_ = lean_ctor_get(v_toConstantVal_3683_, 2);
lean_inc_ref(v_type_3687_);
lean_dec_ref(v_toConstantVal_3683_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_3687_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3688_ = _res.v0;
v___y_3689_ = _res.v1;
}
if (v___y_3689_ == 0)
{
uint8_t v___x_3690_; 
v___x_3690_ = lean_unbox(v___y_3688_);
lean_dec(v___y_3688_);
if (v___x_3690_ == 0)
{
lean_object* v___y_3691_; uint8_t v___y_3692_; 
lean_inc(v_indName_3666_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_3666_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3691_ = _res.v0;
v___y_3692_ = _res.v1;
}
if (v___y_3692_ == 0)
{
uint8_t v___x_3693_; 
v___x_3693_ = lean_unbox(v___y_3691_);
lean_dec(v___y_3691_);
if (v___x_3693_ == 0)
{
lean_object* v___x_3694_; uint8_t v_tag_3695_; 
lean_dec(v_numNested_3686_);
lean_dec(v_all_3685_);
lean_dec(v_numParams_3684_);
lean_dec(v_indName_3666_);
v___x_3694_ = lean_box(0);
v_tag_3695_ = 0;
struct lean_results_1 _res = {v___x_3694_, v_tag_3695_};
return _res;
}
else
{
lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___y_3699_; uint8_t v___y_3700_; 
lean_inc_n(v_indName_3666_, 2);
v___x_3696_ = l_Lean_mkRecName(v_indName_3666_);
v___x_3697_ = l_Lean_mkBRecOnName(v_indName_3666_);
lean_inc(v_all_3685_);
v___x_3698_ = lean_array_mk(v_all_3685_);
lean_inc(v___x_3697_);
lean_inc_ref(v___x_3698_);
lean_inc(v_numParams_3684_);
lean_inc(v___x_3696_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v___x_3696_, v_numParams_3684_, v___x_3698_, v___x_3697_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3699_ = _res.v0;
v___y_3700_ = _res.v1;
}
if (v___y_3700_ == 0)
{
lean_object* v___x_3701_; lean_object* v___x_3702_; uint8_t v___x_3703_; 
lean_dec(v___y_3699_);
v___x_3701_ = lean_unsigned_to_nat(0u);
v___x_3702_ = l_List_get_x21Internal___redArg(v___x_3676_, v_all_3685_, v___x_3701_);
lean_dec(v_all_3685_);
v___x_3703_ = lean_name_eq(v___x_3702_, v_indName_3666_);
lean_dec(v_indName_3666_);
lean_dec(v___x_3702_);
if (v___x_3703_ == 0)
{
lean_object* v___x_3704_; uint8_t v_tag_3705_; 
lean_dec_ref(v___x_3698_);
lean_dec(v___x_3697_);
lean_dec(v___x_3696_);
lean_dec(v_numNested_3686_);
lean_dec(v_numParams_3684_);
v___x_3704_ = lean_box(0);
v_tag_3705_ = 0;
struct lean_results_1 _res = {v___x_3704_, v_tag_3705_};
return _res;
}
else
{
lean_object* v___x_3706_; lean_object* v___y_3707_; uint8_t v___y_3708_; 
v___x_3706_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_numNested_3686_, v___x_3696_, v___x_3697_, v_numParams_3684_, v___x_3698_, v___x_3701_, v___x_3706_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3707_ = _res.v0;
v___y_3708_ = _res.v1;
}
lean_dec(v_numNested_3686_);
if (v___y_3708_ == 0)
{
uint8_t v_tag_3709_; 
lean_dec(v___y_3707_);
v_tag_3709_ = 0;
struct lean_results_1 _res = {v___x_3706_, v_tag_3709_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3707_, v___y_3708_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_3698_);
lean_dec(v___x_3697_);
lean_dec(v___x_3696_);
lean_dec(v_numNested_3686_);
lean_dec(v_all_3685_);
lean_dec(v_numParams_3684_);
lean_dec(v_indName_3666_);
struct lean_results_1 _res = {v___y_3699_, v___y_3700_};
return _res;
}
}
}
else
{
uint8_t v_tag_3710_; 
lean_dec(v_numNested_3686_);
lean_dec(v_all_3685_);
lean_dec(v_numParams_3684_);
lean_dec(v_indName_3666_);
v_tag_3710_ = 1;
struct lean_results_1 _res = {v___y_3691_, v_tag_3710_};
return _res;
}
}
else
{
lean_object* v___x_3711_; uint8_t v_tag_3712_; 
lean_dec(v_numNested_3686_);
lean_dec(v_all_3685_);
lean_dec(v_numParams_3684_);
lean_dec(v_indName_3666_);
v___x_3711_ = lean_box(0);
v_tag_3712_ = 0;
struct lean_results_1 _res = {v___x_3711_, v_tag_3712_};
return _res;
}
}
else
{
uint8_t v_tag_3713_; 
lean_dec(v_numNested_3686_);
lean_dec(v_all_3685_);
lean_dec(v_numParams_3684_);
lean_dec(v_indName_3666_);
v_tag_3713_ = 1;
struct lean_results_1 _res = {v___y_3688_, v_tag_3713_};
return _res;
}
}
}
else
{
lean_object* v___x_3714_; uint8_t v_tag_3715_; 
lean_dec(v___y_3677_);
lean_dec(v_indName_3666_);
v___x_3714_ = lean_box(0);
v_tag_3715_ = 0;
struct lean_results_1 _res = {v___x_3714_, v_tag_3715_};
return _res;
}
}
else
{
uint8_t v_tag_3716_; 
lean_dec(v_indName_3666_);
v_tag_3716_ = 1;
struct lean_results_1 _res = {v___y_3677_, v_tag_3716_};
return _res;
}
}
else
{
lean_object* v___f_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; uint8_t v___x_3721_; lean_object* v___y_3723_; lean_object* v___y_3724_; lean_object* v_a_3725_; lean_object* v___y_3739_; lean_object* v___y_3740_; lean_object* v_a_3741_; lean_object* v___y_3744_; lean_object* v___y_3745_; lean_object* v_a_3746_; lean_object* v___y_3749_; lean_object* v___y_3750_; lean_object* v_a_3751_; lean_object* v___y_3762_; lean_object* v___y_3763_; lean_object* v_a_3764_; lean_object* v___y_3767_; lean_object* v___y_3768_; lean_object* v_a_3769_; 
lean_inc(v_indName_3666_);
v___f_3717_ = lean_alloc_closure((void*)(l_Lean_mkBelow___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3717_, 0, v_indName_3666_);
v___x_3718_ = ((lean_object*)(l_Lean_mkBRecOn___closed__1));
v___x_3719_ = ((lean_object*)(l_Lean_mkBelow___closed__3));
v___x_3720_ = lean_obj_once(&l_Lean_mkBRecOn___closed__2, &l_Lean_mkBRecOn___closed__2_once, _init_l_Lean_mkBRecOn___closed__2);
v___x_3721_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3674_, v_options_3673_, v___x_3720_);
if (v___x_3721_ == 0)
{
lean_object* v___x_3840_; uint8_t v___x_3841_; 
v___x_3840_ = l_Lean_trace_profiler;
v___x_3841_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_options_3673_, v___x_3840_);
if (v___x_3841_ == 0)
{
lean_object* v___y_3842_; uint8_t v___y_3843_; 
lean_dec_ref(v___f_3717_);
lean_inc(v_indName_3666_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_3666_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3842_ = _res.v0;
v___y_3843_ = _res.v1;
}
if (v___y_3843_ == 0)
{
if (lean_obj_tag(v___y_3842_) == 5)
{
lean_object* v_val_3844_; uint8_t v_isRec_3845_; 
v_val_3844_ = lean_ctor_get(v___y_3842_, 0);
lean_inc_ref(v_val_3844_);
lean_dec_ref_known(v___y_3842_, 1);
v_isRec_3845_ = lean_ctor_get_uint8(v_val_3844_, sizeof(void*)*6);
if (v_isRec_3845_ == 0)
{
lean_object* v___x_3846_; uint8_t v_tag_3847_; 
lean_dec_ref(v_val_3844_);
lean_dec(v_indName_3666_);
v___x_3846_ = lean_box(0);
v_tag_3847_ = 0;
struct lean_results_1 _res = {v___x_3846_, v_tag_3847_};
return _res;
}
else
{
lean_object* v_toConstantVal_3848_; lean_object* v_numParams_3849_; lean_object* v_all_3850_; lean_object* v_numNested_3851_; lean_object* v_type_3852_; lean_object* v___y_3853_; uint8_t v___y_3854_; 
v_toConstantVal_3848_ = lean_ctor_get(v_val_3844_, 0);
lean_inc_ref(v_toConstantVal_3848_);
v_numParams_3849_ = lean_ctor_get(v_val_3844_, 1);
lean_inc(v_numParams_3849_);
v_all_3850_ = lean_ctor_get(v_val_3844_, 3);
lean_inc(v_all_3850_);
v_numNested_3851_ = lean_ctor_get(v_val_3844_, 5);
lean_inc(v_numNested_3851_);
lean_dec_ref(v_val_3844_);
v_type_3852_ = lean_ctor_get(v_toConstantVal_3848_, 2);
lean_inc_ref(v_type_3852_);
lean_dec_ref(v_toConstantVal_3848_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_3852_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3853_ = _res.v0;
v___y_3854_ = _res.v1;
}
if (v___y_3854_ == 0)
{
uint8_t v___x_3855_; 
v___x_3855_ = lean_unbox(v___y_3853_);
lean_dec(v___y_3853_);
if (v___x_3855_ == 0)
{
lean_object* v___y_3856_; uint8_t v___y_3857_; 
lean_inc(v_indName_3666_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_3666_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3856_ = _res.v0;
v___y_3857_ = _res.v1;
}
if (v___y_3857_ == 0)
{
uint8_t v___x_3858_; 
v___x_3858_ = lean_unbox(v___y_3856_);
lean_dec(v___y_3856_);
if (v___x_3858_ == 0)
{
lean_object* v___x_3859_; uint8_t v_tag_3860_; 
lean_dec(v_numNested_3851_);
lean_dec(v_all_3850_);
lean_dec(v_numParams_3849_);
lean_dec(v_indName_3666_);
v___x_3859_ = lean_box(0);
v_tag_3860_ = 0;
struct lean_results_1 _res = {v___x_3859_, v_tag_3860_};
return _res;
}
else
{
lean_object* v___x_3861_; lean_object* v___x_3862_; lean_object* v___x_3863_; lean_object* v___y_3864_; uint8_t v___y_3865_; 
lean_inc_n(v_indName_3666_, 2);
v___x_3861_ = l_Lean_mkRecName(v_indName_3666_);
v___x_3862_ = l_Lean_mkBRecOnName(v_indName_3666_);
lean_inc(v_all_3850_);
v___x_3863_ = lean_array_mk(v_all_3850_);
lean_inc(v___x_3862_);
lean_inc_ref(v___x_3863_);
lean_inc(v_numParams_3849_);
lean_inc(v___x_3861_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v___x_3861_, v_numParams_3849_, v___x_3863_, v___x_3862_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3864_ = _res.v0;
v___y_3865_ = _res.v1;
}
if (v___y_3865_ == 0)
{
lean_object* v___x_3866_; lean_object* v___x_3867_; uint8_t v___x_3868_; 
lean_dec(v___y_3864_);
v___x_3866_ = lean_unsigned_to_nat(0u);
v___x_3867_ = l_List_get_x21Internal___redArg(v___x_3676_, v_all_3850_, v___x_3866_);
lean_dec(v_all_3850_);
v___x_3868_ = lean_name_eq(v___x_3867_, v_indName_3666_);
lean_dec(v_indName_3666_);
lean_dec(v___x_3867_);
if (v___x_3868_ == 0)
{
lean_object* v___x_3869_; uint8_t v_tag_3870_; 
lean_dec_ref(v___x_3863_);
lean_dec(v___x_3862_);
lean_dec(v___x_3861_);
lean_dec(v_numNested_3851_);
lean_dec(v_numParams_3849_);
v___x_3869_ = lean_box(0);
v_tag_3870_ = 0;
struct lean_results_1 _res = {v___x_3869_, v_tag_3870_};
return _res;
}
else
{
lean_object* v___x_3871_; lean_object* v___y_3872_; uint8_t v___y_3873_; 
v___x_3871_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_numNested_3851_, v___x_3861_, v___x_3862_, v_numParams_3849_, v___x_3863_, v___x_3866_, v___x_3871_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3872_ = _res.v0;
v___y_3873_ = _res.v1;
}
lean_dec(v_numNested_3851_);
if (v___y_3873_ == 0)
{
uint8_t v_tag_3874_; 
lean_dec(v___y_3872_);
v_tag_3874_ = 0;
struct lean_results_1 _res = {v___x_3871_, v_tag_3874_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3872_, v___y_3873_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_3863_);
lean_dec(v___x_3862_);
lean_dec(v___x_3861_);
lean_dec(v_numNested_3851_);
lean_dec(v_all_3850_);
lean_dec(v_numParams_3849_);
lean_dec(v_indName_3666_);
struct lean_results_1 _res = {v___y_3864_, v___y_3865_};
return _res;
}
}
}
else
{
uint8_t v_tag_3875_; 
lean_dec(v_numNested_3851_);
lean_dec(v_all_3850_);
lean_dec(v_numParams_3849_);
lean_dec(v_indName_3666_);
v_tag_3875_ = 1;
struct lean_results_1 _res = {v___y_3856_, v_tag_3875_};
return _res;
}
}
else
{
lean_object* v___x_3876_; uint8_t v_tag_3877_; 
lean_dec(v_numNested_3851_);
lean_dec(v_all_3850_);
lean_dec(v_numParams_3849_);
lean_dec(v_indName_3666_);
v___x_3876_ = lean_box(0);
v_tag_3877_ = 0;
struct lean_results_1 _res = {v___x_3876_, v_tag_3877_};
return _res;
}
}
else
{
uint8_t v_tag_3878_; 
lean_dec(v_numNested_3851_);
lean_dec(v_all_3850_);
lean_dec(v_numParams_3849_);
lean_dec(v_indName_3666_);
v_tag_3878_ = 1;
struct lean_results_1 _res = {v___y_3853_, v_tag_3878_};
return _res;
}
}
}
else
{
lean_object* v___x_3879_; uint8_t v_tag_3880_; 
lean_dec(v___y_3842_);
lean_dec(v_indName_3666_);
v___x_3879_ = lean_box(0);
v_tag_3880_ = 0;
struct lean_results_1 _res = {v___x_3879_, v_tag_3880_};
return _res;
}
}
else
{
uint8_t v_tag_3881_; 
lean_dec(v_indName_3666_);
v_tag_3881_ = 1;
struct lean_results_1 _res = {v___y_3842_, v_tag_3881_};
return _res;
}
}
else
{
goto v___jp_3771_;
}
}
else
{
goto v___jp_3771_;
}
v___jp_3722_:
{
lean_object* v___x_3726_; double v___x_3727_; double v___x_3728_; double v___x_3729_; double v___x_3730_; double v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; 
v___x_3726_ = lean_io_mono_nanos_now();
v___x_3727_ = lean_float_of_nat(v___y_3723_);
lean_dec(v___y_3723_);
v___x_3728_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3729_ = lean_float_div(v___x_3727_, v___x_3728_);
v___x_3730_ = lean_float_of_nat(v___x_3726_);
lean_dec(v___x_3726_);
v___x_3731_ = lean_float_div(v___x_3730_, v___x_3728_);
v___x_3732_ = lean_box_float(v___x_3729_);
v___x_3733_ = lean_box_float(v___x_3731_);
v___x_3734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3734_, 0, v___x_3732_);
lean_ctor_set(v___x_3734_, 1, v___x_3733_);
v___x_3735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3735_, 0, v_a_3725_);
lean_ctor_set(v___x_3735_, 1, v___x_3734_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(v___x_3718_, v_hasTrace_3675_, v___x_3719_, v_options_3673_, v___x_3721_, v___y_3724_, v___f_3717_, v___x_3735_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
}
v___jp_3738_:
{
lean_object* v___x_3742_; 
v___x_3742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3742_, 0, v_a_3741_);
v___y_3723_ = v___y_3739_;
v___y_3724_ = v___y_3740_;
v_a_3725_ = v___x_3742_;
goto v___jp_3722_;
}
v___jp_3743_:
{
lean_object* v___x_3747_; 
v___x_3747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3747_, 0, v_a_3746_);
v___y_3723_ = v___y_3744_;
v___y_3724_ = v___y_3745_;
v_a_3725_ = v___x_3747_;
goto v___jp_3722_;
}
v___jp_3748_:
{
lean_object* v___x_3752_; double v___x_3753_; double v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; 
v___x_3752_ = lean_io_get_num_heartbeats();
v___x_3753_ = lean_float_of_nat(v___y_3749_);
lean_dec(v___y_3749_);
v___x_3754_ = lean_float_of_nat(v___x_3752_);
lean_dec(v___x_3752_);
v___x_3755_ = lean_box_float(v___x_3753_);
v___x_3756_ = lean_box_float(v___x_3754_);
v___x_3757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3757_, 0, v___x_3755_);
lean_ctor_set(v___x_3757_, 1, v___x_3756_);
v___x_3758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3758_, 0, v_a_3751_);
lean_ctor_set(v___x_3758_, 1, v___x_3757_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(v___x_3718_, v_hasTrace_3675_, v___x_3719_, v_options_3673_, v___x_3721_, v___y_3750_, v___f_3717_, v___x_3758_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
}
v___jp_3761_:
{
lean_object* v___x_3765_; 
v___x_3765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3765_, 0, v_a_3764_);
v___y_3749_ = v___y_3762_;
v___y_3750_ = v___y_3763_;
v_a_3751_ = v___x_3765_;
goto v___jp_3748_;
}
v___jp_3766_:
{
lean_object* v___x_3770_; 
v___x_3770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3770_, 0, v_a_3769_);
v___y_3749_ = v___y_3767_;
v___y_3750_ = v___y_3768_;
v_a_3751_ = v___x_3770_;
goto v___jp_3748_;
}
v___jp_3771_:
{
lean_object* v___y_3772_; uint8_t v___y_3773_; lean_object* v___x_3774_; uint8_t v___x_3775_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(v_a_3670_);
v___y_3772_ = _res.v0;
v___y_3773_ = _res.v1;
}
v___x_3774_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3775_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_options_3673_, v___x_3774_);
if (v___x_3775_ == 0)
{
lean_object* v___x_3776_; lean_object* v___y_3777_; uint8_t v___y_3778_; 
v___x_3776_ = lean_io_mono_nanos_now();
lean_inc(v_indName_3666_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_3666_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3777_ = _res.v0;
v___y_3778_ = _res.v1;
}
if (v___y_3778_ == 0)
{
if (lean_obj_tag(v___y_3777_) == 5)
{
lean_object* v_val_3779_; uint8_t v_isRec_3780_; 
v_val_3779_ = lean_ctor_get(v___y_3777_, 0);
lean_inc_ref(v_val_3779_);
lean_dec_ref_known(v___y_3777_, 1);
v_isRec_3780_ = lean_ctor_get_uint8(v_val_3779_, sizeof(void*)*6);
if (v_isRec_3780_ == 0)
{
lean_object* v___x_3781_; 
lean_dec_ref(v_val_3779_);
lean_dec(v_indName_3666_);
v___x_3781_ = lean_box(0);
v___y_3739_ = v___x_3776_;
v___y_3740_ = v___y_3772_;
v_a_3741_ = v___x_3781_;
goto v___jp_3738_;
}
else
{
lean_object* v_toConstantVal_3782_; lean_object* v_numParams_3783_; lean_object* v_all_3784_; lean_object* v_numNested_3785_; lean_object* v_type_3786_; lean_object* v___y_3787_; uint8_t v___y_3788_; 
v_toConstantVal_3782_ = lean_ctor_get(v_val_3779_, 0);
lean_inc_ref(v_toConstantVal_3782_);
v_numParams_3783_ = lean_ctor_get(v_val_3779_, 1);
lean_inc(v_numParams_3783_);
v_all_3784_ = lean_ctor_get(v_val_3779_, 3);
lean_inc(v_all_3784_);
v_numNested_3785_ = lean_ctor_get(v_val_3779_, 5);
lean_inc(v_numNested_3785_);
lean_dec_ref(v_val_3779_);
v_type_3786_ = lean_ctor_get(v_toConstantVal_3782_, 2);
lean_inc_ref(v_type_3786_);
lean_dec_ref(v_toConstantVal_3782_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_3786_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3787_ = _res.v0;
v___y_3788_ = _res.v1;
}
if (v___y_3788_ == 0)
{
uint8_t v___x_3789_; 
v___x_3789_ = lean_unbox(v___y_3787_);
lean_dec(v___y_3787_);
if (v___x_3789_ == 0)
{
lean_object* v___y_3790_; uint8_t v___y_3791_; 
lean_inc(v_indName_3666_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_3666_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3790_ = _res.v0;
v___y_3791_ = _res.v1;
}
if (v___y_3791_ == 0)
{
uint8_t v___x_3792_; 
v___x_3792_ = lean_unbox(v___y_3790_);
lean_dec(v___y_3790_);
if (v___x_3792_ == 0)
{
lean_object* v___x_3793_; 
lean_dec(v_numNested_3785_);
lean_dec(v_all_3784_);
lean_dec(v_numParams_3783_);
lean_dec(v_indName_3666_);
v___x_3793_ = lean_box(0);
v___y_3739_ = v___x_3776_;
v___y_3740_ = v___y_3772_;
v_a_3741_ = v___x_3793_;
goto v___jp_3738_;
}
else
{
lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___y_3797_; uint8_t v___y_3798_; 
lean_inc_n(v_indName_3666_, 2);
v___x_3794_ = l_Lean_mkRecName(v_indName_3666_);
v___x_3795_ = l_Lean_mkBRecOnName(v_indName_3666_);
lean_inc(v_all_3784_);
v___x_3796_ = lean_array_mk(v_all_3784_);
lean_inc(v___x_3795_);
lean_inc_ref(v___x_3796_);
lean_inc(v_numParams_3783_);
lean_inc(v___x_3794_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v___x_3794_, v_numParams_3783_, v___x_3796_, v___x_3795_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3797_ = _res.v0;
v___y_3798_ = _res.v1;
}
if (v___y_3798_ == 0)
{
lean_object* v___x_3799_; lean_object* v___x_3800_; uint8_t v___x_3801_; 
lean_dec(v___y_3797_);
v___x_3799_ = lean_unsigned_to_nat(0u);
v___x_3800_ = l_List_get_x21Internal___redArg(v___x_3676_, v_all_3784_, v___x_3799_);
lean_dec(v_all_3784_);
v___x_3801_ = lean_name_eq(v___x_3800_, v_indName_3666_);
lean_dec(v_indName_3666_);
lean_dec(v___x_3800_);
if (v___x_3801_ == 0)
{
lean_object* v___x_3802_; 
lean_dec_ref(v___x_3796_);
lean_dec(v___x_3795_);
lean_dec(v___x_3794_);
lean_dec(v_numNested_3785_);
lean_dec(v_numParams_3783_);
v___x_3802_ = lean_box(0);
v___y_3739_ = v___x_3776_;
v___y_3740_ = v___y_3772_;
v_a_3741_ = v___x_3802_;
goto v___jp_3738_;
}
else
{
lean_object* v___x_3803_; lean_object* v___y_3804_; uint8_t v___y_3805_; 
v___x_3803_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_numNested_3785_, v___x_3794_, v___x_3795_, v_numParams_3783_, v___x_3796_, v___x_3799_, v___x_3803_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3804_ = _res.v0;
v___y_3805_ = _res.v1;
}
lean_dec(v_numNested_3785_);
if (v___y_3805_ == 0)
{
lean_dec(v___y_3804_);
v___y_3739_ = v___x_3776_;
v___y_3740_ = v___y_3772_;
v_a_3741_ = v___x_3803_;
goto v___jp_3738_;
}
else
{
v___y_3744_ = v___x_3776_;
v___y_3745_ = v___y_3772_;
v_a_3746_ = v___y_3804_;
goto v___jp_3743_;
}
}
}
else
{
lean_dec_ref(v___x_3796_);
lean_dec(v___x_3795_);
lean_dec(v___x_3794_);
lean_dec(v_numNested_3785_);
lean_dec(v_all_3784_);
lean_dec(v_numParams_3783_);
lean_dec(v_indName_3666_);
v___y_3744_ = v___x_3776_;
v___y_3745_ = v___y_3772_;
v_a_3746_ = v___y_3797_;
goto v___jp_3743_;
}
}
}
else
{
lean_dec(v_numNested_3785_);
lean_dec(v_all_3784_);
lean_dec(v_numParams_3783_);
lean_dec(v_indName_3666_);
v___y_3744_ = v___x_3776_;
v___y_3745_ = v___y_3772_;
v_a_3746_ = v___y_3790_;
goto v___jp_3743_;
}
}
else
{
lean_object* v___x_3806_; 
lean_dec(v_numNested_3785_);
lean_dec(v_all_3784_);
lean_dec(v_numParams_3783_);
lean_dec(v_indName_3666_);
v___x_3806_ = lean_box(0);
v___y_3739_ = v___x_3776_;
v___y_3740_ = v___y_3772_;
v_a_3741_ = v___x_3806_;
goto v___jp_3738_;
}
}
else
{
lean_dec(v_numNested_3785_);
lean_dec(v_all_3784_);
lean_dec(v_numParams_3783_);
lean_dec(v_indName_3666_);
v___y_3744_ = v___x_3776_;
v___y_3745_ = v___y_3772_;
v_a_3746_ = v___y_3787_;
goto v___jp_3743_;
}
}
}
else
{
lean_object* v___x_3807_; 
lean_dec(v___y_3777_);
lean_dec(v_indName_3666_);
v___x_3807_ = lean_box(0);
v___y_3739_ = v___x_3776_;
v___y_3740_ = v___y_3772_;
v_a_3741_ = v___x_3807_;
goto v___jp_3738_;
}
}
else
{
lean_dec(v_indName_3666_);
v___y_3744_ = v___x_3776_;
v___y_3745_ = v___y_3772_;
v_a_3746_ = v___y_3777_;
goto v___jp_3743_;
}
}
else
{
lean_object* v___x_3808_; lean_object* v___y_3809_; uint8_t v___y_3810_; 
v___x_3808_ = lean_io_get_num_heartbeats();
lean_inc(v_indName_3666_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_3666_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3809_ = _res.v0;
v___y_3810_ = _res.v1;
}
if (v___y_3810_ == 0)
{
if (lean_obj_tag(v___y_3809_) == 5)
{
lean_object* v_val_3811_; uint8_t v_isRec_3812_; 
v_val_3811_ = lean_ctor_get(v___y_3809_, 0);
lean_inc_ref(v_val_3811_);
lean_dec_ref_known(v___y_3809_, 1);
v_isRec_3812_ = lean_ctor_get_uint8(v_val_3811_, sizeof(void*)*6);
if (v_isRec_3812_ == 0)
{
lean_object* v___x_3813_; 
lean_dec_ref(v_val_3811_);
lean_dec(v_indName_3666_);
v___x_3813_ = lean_box(0);
v___y_3762_ = v___x_3808_;
v___y_3763_ = v___y_3772_;
v_a_3764_ = v___x_3813_;
goto v___jp_3761_;
}
else
{
lean_object* v_toConstantVal_3814_; lean_object* v_numParams_3815_; lean_object* v_all_3816_; lean_object* v_numNested_3817_; lean_object* v_type_3818_; lean_object* v___y_3819_; uint8_t v___y_3820_; 
v_toConstantVal_3814_ = lean_ctor_get(v_val_3811_, 0);
lean_inc_ref(v_toConstantVal_3814_);
v_numParams_3815_ = lean_ctor_get(v_val_3811_, 1);
lean_inc(v_numParams_3815_);
v_all_3816_ = lean_ctor_get(v_val_3811_, 3);
lean_inc(v_all_3816_);
v_numNested_3817_ = lean_ctor_get(v_val_3811_, 5);
lean_inc(v_numNested_3817_);
lean_dec_ref(v_val_3811_);
v_type_3818_ = lean_ctor_get(v_toConstantVal_3814_, 2);
lean_inc_ref(v_type_3818_);
lean_dec_ref(v_toConstantVal_3814_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_3818_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3819_ = _res.v0;
v___y_3820_ = _res.v1;
}
if (v___y_3820_ == 0)
{
uint8_t v___x_3821_; 
v___x_3821_ = lean_unbox(v___y_3819_);
lean_dec(v___y_3819_);
if (v___x_3821_ == 0)
{
lean_object* v___y_3822_; uint8_t v___y_3823_; 
lean_inc(v_indName_3666_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_3666_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3822_ = _res.v0;
v___y_3823_ = _res.v1;
}
if (v___y_3823_ == 0)
{
uint8_t v___x_3824_; 
v___x_3824_ = lean_unbox(v___y_3822_);
lean_dec(v___y_3822_);
if (v___x_3824_ == 0)
{
lean_object* v___x_3825_; 
lean_dec(v_numNested_3817_);
lean_dec(v_all_3816_);
lean_dec(v_numParams_3815_);
lean_dec(v_indName_3666_);
v___x_3825_ = lean_box(0);
v___y_3762_ = v___x_3808_;
v___y_3763_ = v___y_3772_;
v_a_3764_ = v___x_3825_;
goto v___jp_3761_;
}
else
{
lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___y_3829_; uint8_t v___y_3830_; 
lean_inc_n(v_indName_3666_, 2);
v___x_3826_ = l_Lean_mkRecName(v_indName_3666_);
v___x_3827_ = l_Lean_mkBRecOnName(v_indName_3666_);
lean_inc(v_all_3816_);
v___x_3828_ = lean_array_mk(v_all_3816_);
lean_inc(v___x_3827_);
lean_inc_ref(v___x_3828_);
lean_inc(v_numParams_3815_);
lean_inc(v___x_3826_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v___x_3826_, v_numParams_3815_, v___x_3828_, v___x_3827_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3829_ = _res.v0;
v___y_3830_ = _res.v1;
}
if (v___y_3830_ == 0)
{
lean_object* v___x_3831_; lean_object* v___x_3832_; uint8_t v___x_3833_; 
lean_dec(v___y_3829_);
v___x_3831_ = lean_unsigned_to_nat(0u);
v___x_3832_ = l_List_get_x21Internal___redArg(v___x_3676_, v_all_3816_, v___x_3831_);
lean_dec(v_all_3816_);
v___x_3833_ = lean_name_eq(v___x_3832_, v_indName_3666_);
lean_dec(v_indName_3666_);
lean_dec(v___x_3832_);
if (v___x_3833_ == 0)
{
lean_object* v___x_3834_; 
lean_dec_ref(v___x_3828_);
lean_dec(v___x_3827_);
lean_dec(v___x_3826_);
lean_dec(v_numNested_3817_);
lean_dec(v_numParams_3815_);
v___x_3834_ = lean_box(0);
v___y_3762_ = v___x_3808_;
v___y_3763_ = v___y_3772_;
v_a_3764_ = v___x_3834_;
goto v___jp_3761_;
}
else
{
lean_object* v___x_3835_; lean_object* v___y_3836_; uint8_t v___y_3837_; 
v___x_3835_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_numNested_3817_, v___x_3826_, v___x_3827_, v_numParams_3815_, v___x_3828_, v___x_3831_, v___x_3835_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_);
v___y_3836_ = _res.v0;
v___y_3837_ = _res.v1;
}
lean_dec(v_numNested_3817_);
if (v___y_3837_ == 0)
{
lean_dec(v___y_3836_);
v___y_3762_ = v___x_3808_;
v___y_3763_ = v___y_3772_;
v_a_3764_ = v___x_3835_;
goto v___jp_3761_;
}
else
{
v___y_3767_ = v___x_3808_;
v___y_3768_ = v___y_3772_;
v_a_3769_ = v___y_3836_;
goto v___jp_3766_;
}
}
}
else
{
lean_dec_ref(v___x_3828_);
lean_dec(v___x_3827_);
lean_dec(v___x_3826_);
lean_dec(v_numNested_3817_);
lean_dec(v_all_3816_);
lean_dec(v_numParams_3815_);
lean_dec(v_indName_3666_);
v___y_3767_ = v___x_3808_;
v___y_3768_ = v___y_3772_;
v_a_3769_ = v___y_3829_;
goto v___jp_3766_;
}
}
}
else
{
lean_dec(v_numNested_3817_);
lean_dec(v_all_3816_);
lean_dec(v_numParams_3815_);
lean_dec(v_indName_3666_);
v___y_3767_ = v___x_3808_;
v___y_3768_ = v___y_3772_;
v_a_3769_ = v___y_3822_;
goto v___jp_3766_;
}
}
else
{
lean_object* v___x_3838_; 
lean_dec(v_numNested_3817_);
lean_dec(v_all_3816_);
lean_dec(v_numParams_3815_);
lean_dec(v_indName_3666_);
v___x_3838_ = lean_box(0);
v___y_3762_ = v___x_3808_;
v___y_3763_ = v___y_3772_;
v_a_3764_ = v___x_3838_;
goto v___jp_3761_;
}
}
else
{
lean_dec(v_numNested_3817_);
lean_dec(v_all_3816_);
lean_dec(v_numParams_3815_);
lean_dec(v_indName_3666_);
v___y_3767_ = v___x_3808_;
v___y_3768_ = v___y_3772_;
v_a_3769_ = v___y_3819_;
goto v___jp_3766_;
}
}
}
else
{
lean_object* v___x_3839_; 
lean_dec(v___y_3809_);
lean_dec(v_indName_3666_);
v___x_3839_ = lean_box(0);
v___y_3762_ = v___x_3808_;
v___y_3763_ = v___y_3772_;
v_a_3764_ = v___x_3839_;
goto v___jp_3761_;
}
}
else
{
lean_dec(v_indName_3666_);
v___y_3767_ = v___x_3808_;
v___y_3768_ = v___y_3772_;
v_a_3769_ = v___y_3809_;
goto v___jp_3766_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkBRecOn___boxed(lean_object* v_indName_3882_, lean_object* v_a_3883_, lean_object* v_a_3884_, lean_object* v_a_3885_, lean_object* v_a_3886_, lean_object* v_a_3887_){
_start:
{
lean_object* v_res_3888_; 
{
struct lean_results_1 _res = l_Lean_mkBRecOn(v_indName_3882_, v_a_3883_, v_a_3884_, v_a_3885_, v_a_3886_);
v_res_3888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3888_, 0, _res.v0);
}
lean_dec(v_a_3886_);
lean_dec_ref(v_a_3885_);
lean_dec(v_a_3884_);
lean_dec_ref(v_a_3883_);
return v_res_3888_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0(lean_object* v_upperBound_3889_, lean_object* v___x_3890_, lean_object* v___x_3891_, lean_object* v___x_3892_, lean_object* v___x_3893_, lean_object* v_inst_3894_, lean_object* v_R_3895_, lean_object* v_a_3896_, lean_object* v_b_3897_, lean_object* v_c_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_upperBound_3889_, v___x_3890_, v___x_3891_, v___x_3892_, v___x_3893_, v_a_3896_, v_b_3897_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___boxed(lean_object* v_upperBound_3906_, lean_object* v___x_3907_, lean_object* v___x_3908_, lean_object* v___x_3909_, lean_object* v___x_3910_, lean_object* v_inst_3911_, lean_object* v_R_3912_, lean_object* v_a_3913_, lean_object* v_b_3914_, lean_object* v_c_3915_, lean_object* v___y_3916_, lean_object* v___y_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_){
_start:
{
lean_object* v_res_3921_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0(v_upperBound_3906_, v___x_3907_, v___x_3908_, v___x_3909_, v___x_3910_, v_inst_3911_, v_R_3912_, v_a_3913_, v_b_3914_, v_c_3915_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_);
v_res_3921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3921_, 0, _res.v0);
}
lean_dec(v___y_3919_);
lean_dec_ref(v___y_3918_);
lean_dec(v___y_3917_);
lean_dec_ref(v___y_3916_);
lean_dec(v_upperBound_3906_);
return v_res_3921_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; 
v___x_3967_ = lean_unsigned_to_nat(2304625798u);
v___x_3968_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_));
v___x_3969_ = l_Lean_Name_num___override(v___x_3968_, v___x_3967_);
return v___x_3969_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3971_; lean_object* v___x_3972_; lean_object* v___x_3973_; 
v___x_3971_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_));
v___x_3972_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_);
v___x_3973_ = l_Lean_Name_str___override(v___x_3972_, v___x_3971_);
return v___x_3973_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; 
v___x_3975_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_));
v___x_3976_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_);
v___x_3977_ = l_Lean_Name_str___override(v___x_3976_, v___x_3975_);
return v___x_3977_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; 
v___x_3978_ = lean_unsigned_to_nat(2u);
v___x_3979_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_);
v___x_3980_ = l_Lean_Name_num___override(v___x_3979_, v___x_3978_);
return v___x_3980_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3982_; uint8_t v___x_3983_; lean_object* v___x_3984_; 
v___x_3982_ = ((lean_object*)(l_Lean_mkBRecOn___closed__1));
v___x_3983_ = 0;
v___x_3984_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_3982_, v___x_3983_, v___x_3984_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2____boxed(lean_object* v_a_3987_){
_start:
{
lean_object* v_res_3988_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_();
v_res_3988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3988_, 0, _res.v0);
}
return v_res_3988_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_PProdN(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cases(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Constructions_BRecOn(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_PProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Constructions_BRecOn(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_PProdN(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cases(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Constructions_BRecOn(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_PProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_BRecOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Constructions_BRecOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Constructions_BRecOn(builtin);
}
#ifdef __cplusplus
}
#endif
