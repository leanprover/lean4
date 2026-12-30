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
lean_object* l_Lean_Meta_typeFormerTypeLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLevelMax(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Meta_PProdN_pack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkPProd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_markAuxRecursor(lean_object*, lean_object*);
lean_object* l_Lean_addProtected(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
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
lean_object* l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRecName(lean_object*);
lean_object* l_Lean_mkBelowName(lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
lean_object* l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_PProdN_mk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkPProdMk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_mkPProdFstM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkPProdSndM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_MVarId_cases(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_mkBelow_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_mkBelow_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkBelow___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkBelow___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkBelow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkBelow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "below_"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "f"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 68, 183, 24, 128, 148, 178, 23)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "F_"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "go"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "eq"};
static const lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkBRecOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "mkBRecOn"};
static const lean_object* l_Lean_mkBRecOn___closed__0 = (const lean_object*)&l_Lean_mkBRecOn___closed__0_value;
static const lean_ctor_object l_Lean_mkBRecOn___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkBelow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_mkBRecOn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkBRecOn___closed__1_value_aux_0),((lean_object*)&l_Lean_mkBRecOn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 5, 240, 19, 65, 164, 203, 201)}};
static const lean_object* l_Lean_mkBRecOn___closed__1 = (const lean_object*)&l_Lean_mkBRecOn___closed__1_value;
static lean_once_cell_t l_Lean_mkBRecOn___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkBRecOn___closed__2;
LEAN_EXPORT lean_object* l_Lean_mkBRecOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkBRecOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v_c_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_9_; 
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_5_);
lean_inc_ref(v___y_4_);
v___x_9_ = lean_apply_7(v_k_1_, v_b_2_, v_c_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, lean_box(0));
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0___boxed(lean_object* v_k_10_, lean_object* v_b_11_, lean_object* v_c_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0(v_k_10_, v_b_11_, v_c_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_);
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(lean_object* v_type_19_, lean_object* v_k_20_, uint8_t v_cleanupAnnotations_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v___f_27_; uint8_t v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v___f_27_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_27_, 0, v_k_20_);
v___x_28_ = 0;
v___x_29_ = lean_box(0);
v___x_30_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_28_, v___x_29_, v_type_19_, v___f_27_, v_cleanupAnnotations_21_, v___x_28_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
if (lean_ptr_tag(v___x_30_) == 0)
{
lean_object* v_a_31_; lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_38_; 
v_a_31_ = lean_ctor_get(v___x_30_, 0);
v_isSharedCheck_38_ = !lean_is_exclusive(v___x_30_);
if (v_isSharedCheck_38_ == 0)
{
v___x_33_ = v___x_30_;
v_isShared_34_ = v_isSharedCheck_38_;
goto v_resetjp_32_;
}
else
{
lean_inc(v_a_31_);
lean_dec(v___x_30_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_38_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v___x_36_; 
if (v_isShared_34_ == 0)
{
v___x_36_ = v___x_33_;
goto v_reusejp_35_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v_a_31_);
v___x_36_ = v_reuseFailAlloc_37_;
goto v_reusejp_35_;
}
v_reusejp_35_:
{
return v___x_36_;
}
}
}
else
{
lean_object* v_a_39_; lean_object* v___x_41_; uint8_t v_isShared_42_; uint8_t v_isSharedCheck_46_; 
v_a_39_ = lean_ctor_get(v___x_30_, 0);
v_isSharedCheck_46_ = !lean_is_exclusive(v___x_30_);
if (v_isSharedCheck_46_ == 0)
{
v___x_41_ = v___x_30_;
v_isShared_42_ = v_isSharedCheck_46_;
goto v_resetjp_40_;
}
else
{
lean_inc(v_a_39_);
lean_dec(v___x_30_);
v___x_41_ = lean_box(0);
v_isShared_42_ = v_isSharedCheck_46_;
goto v_resetjp_40_;
}
v_resetjp_40_:
{
lean_object* v___x_44_; 
if (v_isShared_42_ == 0)
{
v___x_44_ = v___x_41_;
goto v_reusejp_43_;
}
else
{
lean_object* v_reuseFailAlloc_45_; 
v_reuseFailAlloc_45_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_45_, 0, v_a_39_);
v___x_44_ = v_reuseFailAlloc_45_;
goto v_reusejp_43_;
}
v_reusejp_43_:
{
return v___x_44_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg___boxed(lean_object* v_type_47_, lean_object* v_k_48_, lean_object* v_cleanupAnnotations_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_55_; lean_object* v_res_56_; 
v_cleanupAnnotations_boxed_55_ = lean_unbox(v_cleanupAnnotations_49_);
v_res_56_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_type_47_, v_k_48_, v_cleanupAnnotations_boxed_55_, v___y_50_, v___y_51_, v___y_52_, v___y_53_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec(v___y_51_);
lean_dec_ref(v___y_50_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1(lean_object* v_00_u03b1_57_, lean_object* v_type_58_, lean_object* v_k_59_, uint8_t v_cleanupAnnotations_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_type_58_, v_k_59_, v_cleanupAnnotations_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___boxed(lean_object* v_00_u03b1_67_, lean_object* v_type_68_, lean_object* v_k_69_, lean_object* v_cleanupAnnotations_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_76_; lean_object* v_res_77_; 
v_cleanupAnnotations_boxed_76_ = lean_unbox(v_cleanupAnnotations_70_);
v_res_77_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1(v_00_u03b1_67_, v_type_68_, v_k_69_, v_cleanupAnnotations_boxed_76_, v___y_71_, v___y_72_, v___y_73_, v___y_74_);
lean_dec(v___y_74_);
lean_dec_ref(v___y_73_);
lean_dec(v___y_72_);
lean_dec_ref(v___y_71_);
return v_res_77_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0(lean_object* v_rlvl_78_, uint8_t v___x_79_, lean_object* v_args_80_, lean_object* v_x_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_){
_start:
{
lean_object* v___x_87_; uint8_t v___x_88_; uint8_t v___x_89_; lean_object* v___x_90_; 
v___x_87_ = l_Lean_Expr_sort___override(v_rlvl_78_);
v___x_88_ = 0;
v___x_89_ = 1;
v___x_90_ = l_Lean_Meta_mkForallFVars(v_args_80_, v___x_87_, v___x_88_, v___x_79_, v___x_79_, v___x_89_, v___y_82_, v___y_83_, v___y_84_, v___y_85_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0___boxed(lean_object* v_rlvl_91_, lean_object* v___x_92_, lean_object* v_args_93_, lean_object* v_x_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_){
_start:
{
uint8_t v___x_1564__boxed_100_; lean_object* v_res_101_; 
v___x_1564__boxed_100_ = lean_unbox(v___x_92_);
v_res_101_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0(v_rlvl_91_, v___x_1564__boxed_100_, v_args_93_, v_x_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
lean_dec(v___y_98_);
lean_dec_ref(v___y_97_);
lean_dec(v___y_96_);
lean_dec_ref(v___y_95_);
lean_dec_ref(v_x_94_);
lean_dec_ref(v_args_93_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0(lean_object* v_k_102_, lean_object* v_b_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_){
_start:
{
lean_object* v___x_109_; 
lean_inc(v___y_107_);
lean_inc_ref(v___y_106_);
lean_inc(v___y_105_);
lean_inc_ref(v___y_104_);
v___x_109_ = lean_apply_6(v_k_102_, v_b_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, lean_box(0));
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0___boxed(lean_object* v_k_110_, lean_object* v_b_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_){
_start:
{
lean_object* v_res_117_; 
v_res_117_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0(v_k_110_, v_b_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_);
lean_dec(v___y_115_);
lean_dec_ref(v___y_114_);
lean_dec(v___y_113_);
lean_dec_ref(v___y_112_);
return v_res_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg(lean_object* v_name_118_, uint8_t v_bi_119_, lean_object* v_type_120_, lean_object* v_k_121_, uint8_t v_kind_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_){
_start:
{
lean_object* v___f_128_; lean_object* v___x_129_; 
v___f_128_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_128_, 0, v_k_121_);
v___x_129_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_118_, v_bi_119_, v_type_120_, v___f_128_, v_kind_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_);
if (lean_ptr_tag(v___x_129_) == 0)
{
lean_object* v_a_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_137_; 
v_a_130_ = lean_ctor_get(v___x_129_, 0);
v_isSharedCheck_137_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_137_ == 0)
{
v___x_132_ = v___x_129_;
v_isShared_133_ = v_isSharedCheck_137_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_a_130_);
lean_dec(v___x_129_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_137_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v___x_135_; 
if (v_isShared_133_ == 0)
{
v___x_135_ = v___x_132_;
goto v_reusejp_134_;
}
else
{
lean_object* v_reuseFailAlloc_136_; 
v_reuseFailAlloc_136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_136_, 0, v_a_130_);
v___x_135_ = v_reuseFailAlloc_136_;
goto v_reusejp_134_;
}
v_reusejp_134_:
{
return v___x_135_;
}
}
}
else
{
lean_object* v_a_138_; lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_145_; 
v_a_138_ = lean_ctor_get(v___x_129_, 0);
v_isSharedCheck_145_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_145_ == 0)
{
v___x_140_ = v___x_129_;
v_isShared_141_ = v_isSharedCheck_145_;
goto v_resetjp_139_;
}
else
{
lean_inc(v_a_138_);
lean_dec(v___x_129_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_145_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
lean_object* v___x_143_; 
if (v_isShared_141_ == 0)
{
v___x_143_ = v___x_140_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v_a_138_);
v___x_143_ = v_reuseFailAlloc_144_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
return v___x_143_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg___boxed(lean_object* v_name_146_, lean_object* v_bi_147_, lean_object* v_type_148_, lean_object* v_k_149_, lean_object* v_kind_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_){
_start:
{
uint8_t v_bi_boxed_156_; uint8_t v_kind_boxed_157_; lean_object* v_res_158_; 
v_bi_boxed_156_ = lean_unbox(v_bi_147_);
v_kind_boxed_157_ = lean_unbox(v_kind_150_);
v_res_158_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg(v_name_146_, v_bi_boxed_156_, v_type_148_, v_k_149_, v_kind_boxed_157_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
lean_dec(v___y_152_);
lean_dec_ref(v___y_151_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(lean_object* v_name_159_, lean_object* v_type_160_, lean_object* v_k_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_){
_start:
{
uint8_t v___x_167_; uint8_t v___x_168_; lean_object* v___x_169_; 
v___x_167_ = 0;
v___x_168_ = 0;
v___x_169_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg(v_name_159_, v___x_167_, v_type_160_, v_k_161_, v___x_168_, v___y_162_, v___y_163_, v___y_164_, v___y_165_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg___boxed(lean_object* v_name_170_, lean_object* v_type_171_, lean_object* v_k_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_){
_start:
{
lean_object* v_res_178_; 
v_res_178_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(v_name_170_, v_type_171_, v_k_172_, v___y_173_, v___y_174_, v___y_175_, v___y_176_);
lean_dec(v___y_176_);
lean_dec_ref(v___y_175_);
lean_dec(v___y_174_);
lean_dec_ref(v___y_173_);
return v_res_178_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0(lean_object* v_a_179_, lean_object* v_as_180_, size_t v_i_181_, size_t v_stop_182_){
_start:
{
uint8_t v___x_183_; 
v___x_183_ = lean_usize_dec_eq(v_i_181_, v_stop_182_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_184_ = lean_array_uget_borrowed(v_as_180_, v_i_181_);
v___x_185_ = lean_expr_eqv(v_a_179_, v___x_184_);
if (v___x_185_ == 0)
{
size_t v___x_186_; size_t v___x_187_; 
v___x_186_ = ((size_t)1ULL);
v___x_187_ = lean_usize_add(v_i_181_, v___x_186_);
v_i_181_ = v___x_187_;
goto _start;
}
else
{
return v___x_185_;
}
}
else
{
uint8_t v___x_189_; 
v___x_189_ = 0;
return v___x_189_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0___boxed(lean_object* v_a_190_, lean_object* v_as_191_, lean_object* v_i_192_, lean_object* v_stop_193_){
_start:
{
size_t v_i_boxed_194_; size_t v_stop_boxed_195_; uint8_t v_res_196_; lean_object* v_r_197_; 
v_i_boxed_194_ = lean_unbox_usize(v_i_192_);
lean_dec(v_i_192_);
v_stop_boxed_195_ = lean_unbox_usize(v_stop_193_);
lean_dec(v_stop_193_);
v_res_196_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0(v_a_190_, v_as_191_, v_i_boxed_194_, v_stop_boxed_195_);
lean_dec_ref(v_as_191_);
lean_dec_ref(v_a_190_);
v_r_197_ = lean_box(v_res_196_);
return v_r_197_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0(lean_object* v_as_198_, lean_object* v_a_199_){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_200_ = lean_unsigned_to_nat(0u);
v___x_201_ = lean_array_get_size(v_as_198_);
v___x_202_ = lean_nat_dec_lt(v___x_200_, v___x_201_);
if (v___x_202_ == 0)
{
return v___x_202_;
}
else
{
size_t v___x_203_; size_t v___x_204_; uint8_t v___x_205_; 
v___x_203_ = ((size_t)0ULL);
v___x_204_ = lean_usize_of_nat(v___x_201_);
v___x_205_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0_spec__0(v_a_199_, v_as_198_, v___x_203_, v___x_204_);
return v___x_205_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0___boxed(lean_object* v_as_206_, lean_object* v_a_207_){
_start:
{
uint8_t v_res_208_; lean_object* v_r_209_; 
v_res_208_ = l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0(v_as_206_, v_a_207_);
lean_dec_ref(v_a_207_);
lean_dec_ref(v_as_206_);
v_r_209_ = lean_box(v_res_208_);
return v_r_209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1(lean_object* v_arg__args_210_, lean_object* v_arg__type_211_, uint8_t v___x_212_, uint8_t v___x_213_, lean_object* v_prods_214_, lean_object* v_rlvl_215_, lean_object* v_motives_216_, lean_object* v_tail_217_, lean_object* v_arg_x27_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_){
_start:
{
lean_object* v___x_224_; lean_object* v___x_225_; 
lean_inc_ref(v_arg_x27_218_);
v___x_224_ = l_Lean_mkAppN(v_arg_x27_218_, v_arg__args_210_);
v___x_225_ = l_Lean_Meta_mkPProd(v_arg__type_211_, v___x_224_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
if (lean_ptr_tag(v___x_225_) == 0)
{
lean_object* v_a_226_; uint8_t v___x_227_; lean_object* v___x_228_; 
v_a_226_ = lean_ctor_get(v___x_225_, 0);
lean_inc(v_a_226_);
lean_dec_ref_known(v___x_225_, 1);
v___x_227_ = 1;
v___x_228_ = l_Lean_Meta_mkForallFVars(v_arg__args_210_, v_a_226_, v___x_212_, v___x_213_, v___x_213_, v___x_227_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
if (lean_ptr_tag(v___x_228_) == 0)
{
lean_object* v_a_229_; lean_object* v___x_230_; lean_object* v___x_231_; 
v_a_229_ = lean_ctor_get(v___x_228_, 0);
lean_inc(v_a_229_);
lean_dec_ref_known(v___x_228_, 1);
v___x_230_ = lean_array_push(v_prods_214_, v_a_229_);
v___x_231_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(v_rlvl_215_, v_motives_216_, v___x_230_, v_tail_217_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
if (lean_ptr_tag(v___x_231_) == 0)
{
lean_object* v_a_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v_a_232_ = lean_ctor_get(v___x_231_, 0);
lean_inc(v_a_232_);
lean_dec_ref_known(v___x_231_, 1);
v___x_233_ = lean_unsigned_to_nat(1u);
v___x_234_ = lean_mk_empty_array_with_capacity(v___x_233_);
v___x_235_ = lean_array_push(v___x_234_, v_arg_x27_218_);
v___x_236_ = l_Lean_Meta_mkLambdaFVars(v___x_235_, v_a_232_, v___x_212_, v___x_213_, v___x_212_, v___x_213_, v___x_227_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
lean_dec_ref(v___x_235_);
return v___x_236_;
}
else
{
lean_dec_ref(v_arg_x27_218_);
return v___x_231_;
}
}
else
{
lean_dec_ref(v_arg_x27_218_);
lean_dec(v_tail_217_);
lean_dec_ref(v_motives_216_);
lean_dec(v_rlvl_215_);
lean_dec_ref(v_prods_214_);
return v___x_228_;
}
}
else
{
lean_dec_ref(v_arg_x27_218_);
lean_dec(v_tail_217_);
lean_dec_ref(v_motives_216_);
lean_dec(v_rlvl_215_);
lean_dec_ref(v_prods_214_);
return v___x_225_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1___boxed(lean_object* v_arg__args_237_, lean_object* v_arg__type_238_, lean_object* v___x_239_, lean_object* v___x_240_, lean_object* v_prods_241_, lean_object* v_rlvl_242_, lean_object* v_motives_243_, lean_object* v_tail_244_, lean_object* v_arg_x27_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_){
_start:
{
uint8_t v___x_1719__boxed_251_; uint8_t v___x_1720__boxed_252_; lean_object* v_res_253_; 
v___x_1719__boxed_251_ = lean_unbox(v___x_239_);
v___x_1720__boxed_252_ = lean_unbox(v___x_240_);
v_res_253_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1(v_arg__args_237_, v_arg__type_238_, v___x_1719__boxed_251_, v___x_1720__boxed_252_, v_prods_241_, v_rlvl_242_, v_motives_243_, v_tail_244_, v_arg_x27_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_);
lean_dec(v___y_249_);
lean_dec_ref(v___y_248_);
lean_dec(v___y_247_);
lean_dec_ref(v___y_246_);
lean_dec_ref(v_arg__args_237_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2(lean_object* v_motives_254_, lean_object* v_rlvl_255_, lean_object* v_prods_256_, lean_object* v_tail_257_, lean_object* v_head_258_, lean_object* v_a_259_, lean_object* v_arg__args_260_, lean_object* v_arg__type_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v___x_267_; uint8_t v___x_268_; uint8_t v___x_269_; 
v___x_267_ = l_Lean_Expr_getAppFn(v_arg__type_261_);
v___x_268_ = l_Array_contains___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__0(v_motives_254_, v___x_267_);
lean_dec_ref(v___x_267_);
v___x_269_ = 1;
if (v___x_268_ == 0)
{
lean_object* v___x_270_; 
lean_dec_ref(v_arg__type_261_);
lean_dec_ref(v_arg__args_260_);
lean_dec_ref(v_a_259_);
v___x_270_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(v_rlvl_255_, v_motives_254_, v_prods_256_, v_tail_257_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
if (lean_ptr_tag(v___x_270_) == 0)
{
lean_object* v_a_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v___x_275_; lean_object* v___x_276_; 
v_a_271_ = lean_ctor_get(v___x_270_, 0);
lean_inc(v_a_271_);
lean_dec_ref_known(v___x_270_, 1);
v___x_272_ = lean_unsigned_to_nat(1u);
v___x_273_ = lean_mk_empty_array_with_capacity(v___x_272_);
v___x_274_ = lean_array_push(v___x_273_, v_head_258_);
v___x_275_ = 1;
v___x_276_ = l_Lean_Meta_mkLambdaFVars(v___x_274_, v_a_271_, v___x_268_, v___x_269_, v___x_268_, v___x_269_, v___x_275_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
lean_dec_ref(v___x_274_);
return v___x_276_;
}
else
{
lean_dec_ref(v_head_258_);
return v___x_270_;
}
}
else
{
lean_object* v___x_277_; lean_object* v___f_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_277_ = lean_box(v___x_269_);
lean_inc(v_rlvl_255_);
v___f_278_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__0___boxed), 9, 2);
lean_closure_set(v___f_278_, 0, v_rlvl_255_);
lean_closure_set(v___f_278_, 1, v___x_277_);
v___x_279_ = l_Lean_Expr_fvarId_x21(v_head_258_);
lean_dec_ref(v_head_258_);
v___x_280_ = l_Lean_FVarId_getUserName___redArg(v___x_279_, v___y_262_, v___y_264_, v___y_265_);
if (lean_ptr_tag(v___x_280_) == 0)
{
lean_object* v_a_281_; uint8_t v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___f_285_; lean_object* v___x_286_; 
v_a_281_ = lean_ctor_get(v___x_280_, 0);
lean_inc(v_a_281_);
lean_dec_ref_known(v___x_280_, 1);
v___x_282_ = 0;
v___x_283_ = lean_box(v___x_282_);
v___x_284_ = lean_box(v___x_269_);
v___f_285_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__1___boxed), 14, 8);
lean_closure_set(v___f_285_, 0, v_arg__args_260_);
lean_closure_set(v___f_285_, 1, v_arg__type_261_);
lean_closure_set(v___f_285_, 2, v___x_283_);
lean_closure_set(v___f_285_, 3, v___x_284_);
lean_closure_set(v___f_285_, 4, v_prods_256_);
lean_closure_set(v___f_285_, 5, v_rlvl_255_);
lean_closure_set(v___f_285_, 6, v_motives_254_);
lean_closure_set(v___f_285_, 7, v_tail_257_);
v___x_286_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_259_, v___f_278_, v___x_282_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
if (lean_ptr_tag(v___x_286_) == 0)
{
lean_object* v_a_287_; lean_object* v___x_288_; 
v_a_287_ = lean_ctor_get(v___x_286_, 0);
lean_inc(v_a_287_);
lean_dec_ref_known(v___x_286_, 1);
v___x_288_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(v_a_281_, v_a_287_, v___f_285_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
return v___x_288_;
}
else
{
lean_dec_ref(v___f_285_);
lean_dec(v_a_281_);
return v___x_286_;
}
}
else
{
lean_object* v_a_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_296_; 
lean_dec_ref(v___f_278_);
lean_dec_ref(v_arg__type_261_);
lean_dec_ref(v_arg__args_260_);
lean_dec_ref(v_a_259_);
lean_dec(v_tail_257_);
lean_dec_ref(v_prods_256_);
lean_dec(v_rlvl_255_);
lean_dec_ref(v_motives_254_);
v_a_289_ = lean_ctor_get(v___x_280_, 0);
v_isSharedCheck_296_ = !lean_is_exclusive(v___x_280_);
if (v_isSharedCheck_296_ == 0)
{
v___x_291_ = v___x_280_;
v_isShared_292_ = v_isSharedCheck_296_;
goto v_resetjp_290_;
}
else
{
lean_inc(v_a_289_);
lean_dec(v___x_280_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_296_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v___x_294_; 
if (v_isShared_292_ == 0)
{
v___x_294_ = v___x_291_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_295_; 
v_reuseFailAlloc_295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_295_, 0, v_a_289_);
v___x_294_ = v_reuseFailAlloc_295_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
return v___x_294_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2___boxed(lean_object* v_motives_297_, lean_object* v_rlvl_298_, lean_object* v_prods_299_, lean_object* v_tail_300_, lean_object* v_head_301_, lean_object* v_a_302_, lean_object* v_arg__args_303_, lean_object* v_arg__type_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_){
_start:
{
lean_object* v_res_310_; 
v_res_310_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2(v_motives_297_, v_rlvl_298_, v_prods_299_, v_tail_300_, v_head_301_, v_a_302_, v_arg__args_303_, v_arg__type_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
lean_dec(v___y_308_);
lean_dec_ref(v___y_307_);
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(lean_object* v_rlvl_311_, lean_object* v_motives_312_, lean_object* v_prods_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_){
_start:
{
if (!lean_is_scalar(v_a_314_))
{
lean_object* v_head_321_; lean_object* v_tail_322_; lean_object* v___x_323_; 
v_head_321_ = lean_ctor_get(v_a_314_, 0);
lean_inc_n(v_head_321_, 2);
v_tail_322_ = lean_ctor_get(v_a_314_, 1);
lean_inc(v_tail_322_);
lean_dec_ref_known(v_a_314_, 2);
v___x_323_ = lean_infer_type(v_head_321_, v_a_315_, v_a_316_, v_a_317_, v_a_318_);
if (lean_ptr_tag(v___x_323_) == 0)
{
lean_object* v_a_324_; lean_object* v___f_325_; uint8_t v___x_326_; lean_object* v___x_327_; 
v_a_324_ = lean_ctor_get(v___x_323_, 0);
lean_inc_n(v_a_324_, 2);
lean_dec_ref_known(v___x_323_, 1);
v___f_325_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___lam__2___boxed), 13, 6);
lean_closure_set(v___f_325_, 0, v_motives_312_);
lean_closure_set(v___f_325_, 1, v_rlvl_311_);
lean_closure_set(v___f_325_, 2, v_prods_313_);
lean_closure_set(v___f_325_, 3, v_tail_322_);
lean_closure_set(v___f_325_, 4, v_head_321_);
lean_closure_set(v___f_325_, 5, v_a_324_);
v___x_326_ = 0;
v___x_327_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_324_, v___f_325_, v___x_326_, v_a_315_, v_a_316_, v_a_317_, v_a_318_);
return v___x_327_;
}
else
{
lean_dec(v_tail_322_);
lean_dec(v_head_321_);
lean_dec_ref(v_prods_313_);
lean_dec_ref(v_motives_312_);
lean_dec(v_rlvl_311_);
return v___x_323_;
}
}
else
{
lean_object* v___x_320_; 
lean_dec_ref(v_motives_312_);
v___x_320_ = l_Lean_Meta_PProdN_pack(v_rlvl_311_, v_prods_313_, v_a_315_, v_a_316_, v_a_317_, v_a_318_);
return v___x_320_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go___boxed(lean_object* v_rlvl_328_, lean_object* v_motives_329_, lean_object* v_prods_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(v_rlvl_328_, v_motives_329_, v_prods_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_);
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec(v_a_333_);
lean_dec_ref(v_a_332_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3(lean_object* v_00_u03b1_338_, lean_object* v_name_339_, uint8_t v_bi_340_, lean_object* v_type_341_, lean_object* v_k_342_, uint8_t v_kind_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___redArg(v_name_339_, v_bi_340_, v_type_341_, v_k_342_, v_kind_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___boxed(lean_object* v_00_u03b1_350_, lean_object* v_name_351_, lean_object* v_bi_352_, lean_object* v_type_353_, lean_object* v_k_354_, lean_object* v_kind_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_){
_start:
{
uint8_t v_bi_boxed_361_; uint8_t v_kind_boxed_362_; lean_object* v_res_363_; 
v_bi_boxed_361_ = lean_unbox(v_bi_352_);
v_kind_boxed_362_ = lean_unbox(v_kind_355_);
v_res_363_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3(v_00_u03b1_350_, v_name_351_, v_bi_boxed_361_, v_type_353_, v_k_354_, v_kind_boxed_362_, v___y_356_, v___y_357_, v___y_358_, v___y_359_);
lean_dec(v___y_359_);
lean_dec_ref(v___y_358_);
lean_dec(v___y_357_);
lean_dec_ref(v___y_356_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2(lean_object* v_00_u03b1_364_, lean_object* v_name_365_, lean_object* v_type_366_, lean_object* v_k_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
lean_object* v___x_373_; 
v___x_373_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(v_name_365_, v_type_366_, v_k_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___boxed(lean_object* v_00_u03b1_374_, lean_object* v_name_375_, lean_object* v_type_376_, lean_object* v_k_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2(v_00_u03b1_374_, v_name_375_, v_type_376_, v_k_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_);
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_379_);
lean_dec_ref(v___y_378_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0(lean_object* v_rlvl_386_, lean_object* v_motives_387_, lean_object* v_minor__args_388_, lean_object* v_x_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_395_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0));
v___x_396_ = lean_array_to_list(v_minor__args_388_);
v___x_397_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go(v_rlvl_386_, v_motives_387_, v___x_395_, v___x_396_, v___y_390_, v___y_391_, v___y_392_, v___y_393_);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___boxed(lean_object* v_rlvl_398_, lean_object* v_motives_399_, lean_object* v_minor__args_400_, lean_object* v_x_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0(v_rlvl_398_, v_motives_399_, v_minor__args_400_, v_x_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec(v___y_403_);
lean_dec_ref(v___y_402_);
lean_dec_ref(v_x_401_);
return v_res_407_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise(lean_object* v_rlvl_408_, lean_object* v_motives_409_, lean_object* v_minorType_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
lean_object* v___f_416_; uint8_t v___x_417_; lean_object* v___x_418_; 
v___f_416_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___boxed), 9, 2);
lean_closure_set(v___f_416_, 0, v_rlvl_408_);
lean_closure_set(v___f_416_, 1, v_motives_409_);
v___x_417_ = 0;
v___x_418_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_minorType_410_, v___f_416_, v___x_417_, v_a_411_, v_a_412_, v_a_413_, v_a_414_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___boxed(lean_object* v_rlvl_419_, lean_object* v_motives_420_, lean_object* v_minorType_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_){
_start:
{
lean_object* v_res_427_; 
v_res_427_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise(v_rlvl_419_, v_motives_420_, v_minorType_421_, v_a_422_, v_a_423_, v_a_424_, v_a_425_);
lean_dec(v_a_425_);
lean_dec_ref(v_a_424_);
lean_dec(v_a_423_);
lean_dec_ref(v_a_422_);
return v_res_427_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2(lean_object* v_msg_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_){
_start:
{
lean_object* v___f_435_; lean_object* v___x_4990__overap_436_; lean_object* v___x_437_; 
v___f_435_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___closed__0));
v___x_4990__overap_436_ = lean_panic_fn_borrowed(v___f_435_, v_msg_429_);
lean_inc(v___y_433_);
lean_inc_ref(v___y_432_);
lean_inc(v___y_431_);
lean_inc_ref(v___y_430_);
v___x_437_ = lean_apply_5(v___x_4990__overap_436_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, lean_box(0));
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___boxed(lean_object* v_msg_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2(v_msg_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_);
lean_dec(v___y_442_);
lean_dec_ref(v___y_441_);
lean_dec(v___y_440_);
lean_dec_ref(v___y_439_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(lean_object* v_name_445_, lean_object* v_levelParams_446_, lean_object* v_type_447_, lean_object* v_value_448_, lean_object* v_hints_449_, lean_object* v___y_450_){
_start:
{
lean_object* v___x_452_; uint8_t v___y_454_; lean_object* v_env_462_; uint8_t v___x_463_; 
v___x_452_ = lean_st_ref_get(v___y_450_);
v_env_462_ = lean_ctor_get(v___x_452_, 0);
lean_inc_ref_n(v_env_462_, 2);
lean_dec(v___x_452_);
v___x_463_ = l_Lean_Environment_hasUnsafe(v_env_462_, v_type_447_);
if (v___x_463_ == 0)
{
uint8_t v___x_464_; 
v___x_464_ = l_Lean_Environment_hasUnsafe(v_env_462_, v_value_448_);
if (v___x_464_ == 0)
{
uint8_t v___x_465_; 
v___x_465_ = 1;
v___y_454_ = v___x_465_;
goto v___jp_453_;
}
else
{
goto v___jp_460_;
}
}
else
{
lean_dec_ref(v_env_462_);
goto v___jp_460_;
}
v___jp_453_:
{
lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
lean_inc(v_name_445_);
v___x_455_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_455_, 0, v_name_445_);
lean_ctor_set(v___x_455_, 1, v_levelParams_446_);
lean_ctor_set(v___x_455_, 2, v_type_447_);
v___x_456_ = lean_box(0);
v___x_457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_457_, 0, v_name_445_);
lean_ctor_set(v___x_457_, 1, v___x_456_);
v___x_458_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_458_, 0, v___x_455_);
lean_ctor_set(v___x_458_, 1, v_value_448_);
lean_ctor_set(v___x_458_, 2, v_hints_449_);
lean_ctor_set(v___x_458_, 3, v___x_457_);
lean_ctor_set_uint8(v___x_458_, sizeof(void*)*4, v___y_454_);
v___x_459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_459_, 0, v___x_458_);
return v___x_459_;
}
v___jp_460_:
{
uint8_t v___x_461_; 
v___x_461_ = 0;
v___y_454_ = v___x_461_;
goto v___jp_453_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg___boxed(lean_object* v_name_466_, lean_object* v_levelParams_467_, lean_object* v_type_468_, lean_object* v_value_469_, lean_object* v_hints_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
lean_object* v_res_473_; 
v_res_473_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(v_name_466_, v_levelParams_467_, v_type_468_, v_value_469_, v_hints_470_, v___y_471_);
lean_dec(v___y_471_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5(lean_object* v_name_474_, lean_object* v_levelParams_475_, lean_object* v_type_476_, lean_object* v_value_477_, lean_object* v_hints_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(v_name_474_, v_levelParams_475_, v_type_476_, v_value_477_, v_hints_478_, v___y_482_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___boxed(lean_object* v_name_485_, lean_object* v_levelParams_486_, lean_object* v_type_487_, lean_object* v_value_488_, lean_object* v_hints_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5(v_name_485_, v_levelParams_486_, v_type_487_, v_value_488_, v_hints_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_);
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
lean_dec(v___y_491_);
lean_dec_ref(v___y_490_);
return v_res_495_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_496_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_497_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0);
v___x_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg(){
_start:
{
lean_object* v___x_500_; 
v___x_500_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__1);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___boxed(lean_object* v___dummy_501_){
_start:
{
lean_object* v_res_502_; 
v_res_502_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg();
return v_res_502_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0(void){
_start:
{
lean_object* v___x_503_; 
v___x_503_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg();
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9(lean_object* v_00_u03b2_504_){
_start:
{
lean_object* v___x_505_; 
v___x_505_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4(lean_object* v___x_506_, lean_object* v___x_507_, lean_object* v_as_508_, size_t v_sz_509_, size_t v_i_510_, lean_object* v_b_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_){
_start:
{
uint8_t v___x_517_; 
v___x_517_ = lean_usize_dec_lt(v_i_510_, v_sz_509_);
if (v___x_517_ == 0)
{
lean_object* v___x_518_; 
lean_dec_ref(v___x_507_);
lean_dec(v___x_506_);
v___x_518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_518_, 0, v_b_511_);
return v___x_518_;
}
else
{
lean_object* v_a_519_; lean_object* v___x_520_; 
v_a_519_ = lean_array_uget_borrowed(v_as_508_, v_i_510_);
lean_inc(v_a_519_);
v___x_520_ = lean_infer_type(v_a_519_, v___y_512_, v___y_513_, v___y_514_, v___y_515_);
if (lean_ptr_tag(v___x_520_) == 0)
{
lean_object* v_a_521_; lean_object* v___x_522_; 
v_a_521_ = lean_ctor_get(v___x_520_, 0);
lean_inc(v_a_521_);
lean_dec_ref_known(v___x_520_, 1);
lean_inc_ref(v___x_507_);
lean_inc(v___x_506_);
v___x_522_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise(v___x_506_, v___x_507_, v_a_521_, v___y_512_, v___y_513_, v___y_514_, v___y_515_);
if (lean_ptr_tag(v___x_522_) == 0)
{
lean_object* v_a_523_; lean_object* v___x_524_; size_t v___x_525_; size_t v___x_526_; 
v_a_523_ = lean_ctor_get(v___x_522_, 0);
lean_inc(v_a_523_);
lean_dec_ref_known(v___x_522_, 1);
v___x_524_ = l_Lean_Expr_app___override(v_b_511_, v_a_523_);
v___x_525_ = ((size_t)1ULL);
v___x_526_ = lean_usize_add(v_i_510_, v___x_525_);
v_i_510_ = v___x_526_;
v_b_511_ = v___x_524_;
goto _start;
}
else
{
lean_dec_ref(v_b_511_);
lean_dec_ref(v___x_507_);
lean_dec(v___x_506_);
return v___x_522_;
}
}
else
{
lean_dec_ref(v_b_511_);
lean_dec_ref(v___x_507_);
lean_dec(v___x_506_);
return v___x_520_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4___boxed(lean_object* v___x_528_, lean_object* v___x_529_, lean_object* v_as_530_, lean_object* v_sz_531_, lean_object* v_i_532_, lean_object* v_b_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_){
_start:
{
size_t v_sz_boxed_539_; size_t v_i_boxed_540_; lean_object* v_res_541_; 
v_sz_boxed_539_ = lean_unbox_usize(v_sz_531_);
lean_dec(v_sz_531_);
v_i_boxed_540_ = lean_unbox_usize(v_i_532_);
lean_dec(v_i_532_);
v_res_541_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4(v___x_528_, v___x_529_, v_as_530_, v_sz_boxed_539_, v_i_boxed_540_, v_b_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_);
lean_dec(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec(v___y_535_);
lean_dec_ref(v___y_534_);
lean_dec_ref(v_as_530_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0(lean_object* v___x_542_, uint8_t v___x_543_, lean_object* v_targs_544_, lean_object* v_x_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_){
_start:
{
lean_object* v___x_551_; uint8_t v___x_552_; uint8_t v___x_553_; lean_object* v___x_554_; 
v___x_551_ = l_Lean_Expr_sort___override(v___x_542_);
v___x_552_ = 0;
v___x_553_ = 1;
v___x_554_ = l_Lean_Meta_mkLambdaFVars(v_targs_544_, v___x_551_, v___x_552_, v___x_543_, v___x_552_, v___x_543_, v___x_553_, v___y_546_, v___y_547_, v___y_548_, v___y_549_);
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0___boxed(lean_object* v___x_555_, lean_object* v___x_556_, lean_object* v_targs_557_, lean_object* v_x_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_){
_start:
{
uint8_t v___x_8407__boxed_564_; lean_object* v_res_565_; 
v___x_8407__boxed_564_ = lean_unbox(v___x_556_);
v_res_565_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0(v___x_555_, v___x_8407__boxed_564_, v_targs_557_, v_x_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_);
lean_dec(v___y_562_);
lean_dec_ref(v___y_561_);
lean_dec(v___y_560_);
lean_dec_ref(v___y_559_);
lean_dec_ref(v_x_558_);
lean_dec_ref(v_targs_557_);
return v_res_565_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3(lean_object* v___x_566_, lean_object* v___x_567_, lean_object* v___x_568_, lean_object* v_as_569_, size_t v_sz_570_, size_t v_i_571_, lean_object* v_b_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
uint8_t v___x_578_; 
v___x_578_ = lean_usize_dec_lt(v_i_571_, v_sz_570_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; 
lean_dec(v___x_566_);
v___x_579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_579_, 0, v_b_572_);
return v___x_579_;
}
else
{
uint8_t v___x_580_; lean_object* v___x_581_; lean_object* v___f_582_; lean_object* v_a_583_; lean_object* v___x_584_; 
v___x_580_ = lean_nat_dec_lt(v___x_567_, v___x_568_);
v___x_581_ = lean_box(v___x_580_);
lean_inc(v___x_566_);
v___f_582_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___lam__0___boxed), 9, 2);
lean_closure_set(v___f_582_, 0, v___x_566_);
lean_closure_set(v___f_582_, 1, v___x_581_);
v_a_583_ = lean_array_uget_borrowed(v_as_569_, v_i_571_);
lean_inc(v_a_583_);
v___x_584_ = lean_infer_type(v_a_583_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
if (lean_ptr_tag(v___x_584_) == 0)
{
lean_object* v_a_585_; uint8_t v___x_586_; lean_object* v___x_587_; 
v_a_585_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_a_585_);
lean_dec_ref_known(v___x_584_, 1);
v___x_586_ = 0;
v___x_587_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_585_, v___f_582_, v___x_586_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
if (lean_ptr_tag(v___x_587_) == 0)
{
lean_object* v_a_588_; lean_object* v___x_589_; size_t v___x_590_; size_t v___x_591_; 
v_a_588_ = lean_ctor_get(v___x_587_, 0);
lean_inc(v_a_588_);
lean_dec_ref_known(v___x_587_, 1);
v___x_589_ = l_Lean_Expr_app___override(v_b_572_, v_a_588_);
v___x_590_ = ((size_t)1ULL);
v___x_591_ = lean_usize_add(v_i_571_, v___x_590_);
v_i_571_ = v___x_591_;
v_b_572_ = v___x_589_;
goto _start;
}
else
{
lean_dec_ref(v_b_572_);
lean_dec(v___x_566_);
return v___x_587_;
}
}
else
{
lean_dec_ref(v___f_582_);
lean_dec_ref(v_b_572_);
lean_dec(v___x_566_);
return v___x_584_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3___boxed(lean_object* v___x_593_, lean_object* v___x_594_, lean_object* v___x_595_, lean_object* v_as_596_, lean_object* v_sz_597_, lean_object* v_i_598_, lean_object* v_b_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
size_t v_sz_boxed_605_; size_t v_i_boxed_606_; lean_object* v_res_607_; 
v_sz_boxed_605_ = lean_unbox_usize(v_sz_597_);
lean_dec(v_sz_597_);
v_i_boxed_606_ = lean_unbox_usize(v_i_598_);
lean_dec(v_i_598_);
v_res_607_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3(v___x_593_, v___x_594_, v___x_595_, v_as_596_, v_sz_boxed_605_, v_i_boxed_606_, v_b_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_);
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec_ref(v_as_596_);
lean_dec(v___x_595_);
lean_dec(v___x_594_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7(lean_object* v_msgData_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_){
_start:
{
lean_object* v___x_614_; lean_object* v_env_615_; uint8_t v___x_616_; lean_object* v_env_617_; lean_object* v___x_618_; lean_object* v_toCold_619_; lean_object* v_mctx_620_; lean_object* v_lctx_621_; lean_object* v_options_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_614_ = lean_st_ref_get(v___y_612_);
v_env_615_ = lean_ctor_get(v___x_614_, 0);
lean_inc_ref(v_env_615_);
lean_dec(v___x_614_);
v___x_616_ = 0;
v_env_617_ = l_Lean_Environment_setRecordingDeps(v_env_615_, v___x_616_);
v___x_618_ = lean_st_ref_get(v___y_610_);
v_toCold_619_ = lean_ctor_get(v___y_611_, 0);
v_mctx_620_ = lean_ctor_get(v___x_618_, 0);
lean_inc_ref(v_mctx_620_);
lean_dec(v___x_618_);
v_lctx_621_ = lean_ctor_get(v___y_609_, 2);
v_options_622_ = lean_ctor_get(v_toCold_619_, 2);
lean_inc_ref(v_options_622_);
lean_inc_ref(v_lctx_621_);
v___x_623_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_623_, 0, v_env_617_);
lean_ctor_set(v___x_623_, 1, v_mctx_620_);
lean_ctor_set(v___x_623_, 2, v_lctx_621_);
lean_ctor_set(v___x_623_, 3, v_options_622_);
v___x_624_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_624_, 0, v___x_623_);
lean_ctor_set(v___x_624_, 1, v_msgData_608_);
v___x_625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_625_, 0, v___x_624_);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7___boxed(lean_object* v_msgData_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7(v_msgData_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_);
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
lean_dec(v___y_628_);
lean_dec_ref(v___y_627_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(lean_object* v_msg_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_){
_start:
{
lean_object* v_ref_639_; lean_object* v___x_640_; lean_object* v_a_641_; lean_object* v___x_643_; uint8_t v_isShared_644_; uint8_t v_isSharedCheck_649_; 
v_ref_639_ = lean_ctor_get(v___y_636_, 2);
v___x_640_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7(v_msg_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_);
v_a_641_ = lean_ctor_get(v___x_640_, 0);
v_isSharedCheck_649_ = !lean_is_exclusive(v___x_640_);
if (v_isSharedCheck_649_ == 0)
{
v___x_643_ = v___x_640_;
v_isShared_644_ = v_isSharedCheck_649_;
goto v_resetjp_642_;
}
else
{
lean_inc(v_a_641_);
lean_dec(v___x_640_);
v___x_643_ = lean_box(0);
v_isShared_644_ = v_isSharedCheck_649_;
goto v_resetjp_642_;
}
v_resetjp_642_:
{
lean_object* v___x_645_; lean_object* v___x_647_; 
lean_inc(v_ref_639_);
v___x_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_645_, 0, v_ref_639_);
lean_ctor_set(v___x_645_, 1, v_a_641_);
if (v_isShared_644_ == 0)
{
lean_ctor_set_tag(v___x_643_, 1);
lean_ctor_set(v___x_643_, 0, v___x_645_);
v___x_647_ = v___x_643_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_645_);
v___x_647_ = v_reuseFailAlloc_648_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
return v___x_647_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg___boxed(lean_object* v_msg_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v_msg_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_);
lean_dec(v___y_654_);
lean_dec_ref(v___y_653_);
lean_dec(v___y_652_);
lean_dec_ref(v___y_651_);
return v_res_656_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__3(void){
_start:
{
lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; 
v___x_660_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__2));
v___x_661_ = lean_unsigned_to_nat(4u);
v___x_662_ = lean_unsigned_to_nat(68u);
v___x_663_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__1));
v___x_664_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__0));
v___x_665_ = l_mkPanicMessageWithDecl(v___x_664_, v___x_663_, v___x_662_, v___x_661_, v___x_660_);
return v___x_665_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5(void){
_start:
{
lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_667_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__4));
v___x_668_ = l_Lean_stringToMessageData(v___x_667_);
return v___x_668_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7(void){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_670_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__6));
v___x_671_ = l_Lean_stringToMessageData(v___x_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0(lean_object* v_nParams_672_, lean_object* v_numMotives_673_, lean_object* v_numMinors_674_, lean_object* v___x_675_, lean_object* v_head_676_, lean_object* v_tail_677_, lean_object* v_recName_678_, lean_object* v_belowName_679_, lean_object* v_levelParams_680_, lean_object* v_refArgs_681_, lean_object* v_x_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
v___x_688_ = lean_nat_add(v_nParams_672_, v_numMotives_673_);
v___x_689_ = lean_nat_add(v___x_688_, v_numMinors_674_);
v___x_690_ = lean_array_get_size(v_refArgs_681_);
v___x_691_ = lean_nat_dec_lt(v___x_689_, v___x_690_);
if (v___x_691_ == 0)
{
lean_object* v___x_692_; lean_object* v___x_693_; 
lean_dec(v___x_689_);
lean_dec(v___x_688_);
lean_dec_ref(v_refArgs_681_);
lean_dec(v_levelParams_680_);
lean_dec(v_belowName_679_);
lean_dec(v_recName_678_);
lean_dec(v_tail_677_);
lean_dec(v_head_676_);
lean_dec(v_nParams_672_);
v___x_692_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__3, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__3_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__3);
v___x_693_ = l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2(v___x_692_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
return v___x_693_;
}
else
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_694_ = lean_unsigned_to_nat(0u);
lean_inc(v_nParams_672_);
lean_inc_ref_n(v_refArgs_681_, 4);
v___x_695_ = l_Array_toSubarray___redArg(v_refArgs_681_, v___x_694_, v_nParams_672_);
v___x_696_ = l_Subarray_copy___redArg(v___x_695_);
lean_inc(v___x_688_);
v___x_697_ = l_Array_toSubarray___redArg(v_refArgs_681_, v_nParams_672_, v___x_688_);
v___x_698_ = l_Subarray_copy___redArg(v___x_697_);
lean_inc_n(v___x_689_, 2);
v___x_699_ = l_Array_toSubarray___redArg(v_refArgs_681_, v___x_688_, v___x_689_);
v___x_700_ = l_Subarray_copy___redArg(v___x_699_);
v___x_701_ = lean_unsigned_to_nat(1u);
v___x_702_ = lean_nat_sub(v___x_690_, v___x_701_);
lean_inc(v___x_702_);
v___x_703_ = l_Array_toSubarray___redArg(v_refArgs_681_, v___x_689_, v___x_702_);
v___x_704_ = l_Subarray_copy___redArg(v___x_703_);
v___x_705_ = lean_array_get(v___x_675_, v_refArgs_681_, v___x_702_);
lean_dec(v___x_702_);
lean_dec_ref(v_refArgs_681_);
lean_inc(v___x_705_);
v___x_706_ = lean_infer_type(v___x_705_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
if (lean_ptr_tag(v___x_706_) == 0)
{
lean_object* v_a_707_; lean_object* v___x_708_; 
v_a_707_ = lean_ctor_get(v___x_706_, 0);
lean_inc(v_a_707_);
lean_dec_ref_known(v___x_706_, 1);
v___x_708_ = lean_infer_type(v_a_707_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
if (lean_ptr_tag(v___x_708_) == 0)
{
lean_object* v_a_709_; lean_object* v___x_710_; 
v_a_709_ = lean_ctor_get(v___x_708_, 0);
lean_inc(v_a_709_);
lean_dec_ref_known(v___x_708_, 1);
v___x_710_ = l_Lean_Meta_typeFormerTypeLevel(v_a_709_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
if (lean_ptr_tag(v___x_710_) == 0)
{
lean_object* v_a_711_; 
v_a_711_ = lean_ctor_get(v___x_710_, 0);
lean_inc(v_a_711_);
lean_dec_ref_known(v___x_710_, 1);
if (lean_obj_tag(v_a_711_) == 1)
{
lean_object* v_val_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; size_t v_sz_718_; size_t v___x_719_; lean_object* v___x_720_; 
v_val_712_ = lean_ctor_get(v_a_711_, 0);
lean_inc(v_val_712_);
lean_dec_ref_known(v_a_711_, 1);
v___x_713_ = l_Lean_mkLevelMax(v_val_712_, v_head_676_);
lean_inc_n(v___x_713_, 2);
v___x_714_ = l_Lean_Level_succ___override(v___x_713_);
v___x_715_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_715_, 0, v___x_714_);
lean_ctor_set(v___x_715_, 1, v_tail_677_);
v___x_716_ = l_Lean_Expr_const___override(v_recName_678_, v___x_715_);
v___x_717_ = l_Lean_mkAppN(v___x_716_, v___x_696_);
v_sz_718_ = lean_array_size(v___x_698_);
v___x_719_ = ((size_t)0ULL);
v___x_720_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__3(v___x_713_, v___x_689_, v___x_690_, v___x_698_, v_sz_718_, v___x_719_, v___x_717_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
lean_dec(v___x_689_);
if (lean_ptr_tag(v___x_720_) == 0)
{
lean_object* v_a_721_; size_t v_sz_722_; lean_object* v___x_723_; 
v_a_721_ = lean_ctor_get(v___x_720_, 0);
lean_inc(v_a_721_);
lean_dec_ref_known(v___x_720_, 1);
v_sz_722_ = lean_array_size(v___x_700_);
lean_inc_ref(v___x_698_);
lean_inc(v___x_713_);
v___x_723_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__4(v___x_713_, v___x_698_, v___x_700_, v_sz_722_, v___x_719_, v_a_721_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
lean_dec_ref(v___x_700_);
if (lean_ptr_tag(v___x_723_) == 0)
{
lean_object* v_a_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; uint8_t v___x_733_; uint8_t v___x_734_; lean_object* v___x_735_; 
v_a_724_ = lean_ctor_get(v___x_723_, 0);
lean_inc(v_a_724_);
lean_dec_ref_known(v___x_723_, 1);
v___x_725_ = l_Lean_mkAppN(v_a_724_, v___x_704_);
lean_inc(v___x_705_);
v___x_726_ = l_Lean_Expr_app___override(v___x_725_, v___x_705_);
v___x_727_ = l_Array_append___redArg(v___x_696_, v___x_698_);
lean_dec_ref(v___x_698_);
v___x_728_ = l_Array_append___redArg(v___x_727_, v___x_704_);
lean_dec_ref(v___x_704_);
v___x_729_ = lean_mk_empty_array_with_capacity(v___x_701_);
v___x_730_ = lean_array_push(v___x_729_, v___x_705_);
v___x_731_ = l_Array_append___redArg(v___x_728_, v___x_730_);
lean_dec_ref(v___x_730_);
v___x_732_ = l_Lean_Expr_sort___override(v___x_713_);
v___x_733_ = 0;
v___x_734_ = 1;
v___x_735_ = l_Lean_Meta_mkForallFVars(v___x_731_, v___x_732_, v___x_733_, v___x_691_, v___x_691_, v___x_734_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
if (lean_ptr_tag(v___x_735_) == 0)
{
lean_object* v_a_736_; lean_object* v___x_737_; 
v_a_736_ = lean_ctor_get(v___x_735_, 0);
lean_inc(v_a_736_);
lean_dec_ref_known(v___x_735_, 1);
v___x_737_ = l_Lean_Meta_mkLambdaFVars(v___x_731_, v___x_726_, v___x_733_, v___x_691_, v___x_733_, v___x_691_, v___x_734_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
lean_dec_ref(v___x_731_);
if (lean_ptr_tag(v___x_737_) == 0)
{
lean_object* v_a_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
v_a_738_ = lean_ctor_get(v___x_737_, 0);
lean_inc(v_a_738_);
lean_dec_ref_known(v___x_737_, 1);
v___x_739_ = lean_box(1);
v___x_740_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(v_belowName_679_, v_levelParams_680_, v_a_736_, v_a_738_, v___x_739_, v___y_686_);
return v___x_740_;
}
else
{
lean_object* v_a_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_748_; 
lean_dec(v_a_736_);
lean_dec(v_levelParams_680_);
lean_dec(v_belowName_679_);
v_a_741_ = lean_ctor_get(v___x_737_, 0);
v_isSharedCheck_748_ = !lean_is_exclusive(v___x_737_);
if (v_isSharedCheck_748_ == 0)
{
v___x_743_ = v___x_737_;
v_isShared_744_ = v_isSharedCheck_748_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_a_741_);
lean_dec(v___x_737_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_748_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_746_; 
if (v_isShared_744_ == 0)
{
v___x_746_ = v___x_743_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v_a_741_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
}
}
else
{
lean_object* v_a_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_756_; 
lean_dec_ref(v___x_731_);
lean_dec_ref(v___x_726_);
lean_dec(v_levelParams_680_);
lean_dec(v_belowName_679_);
v_a_749_ = lean_ctor_get(v___x_735_, 0);
v_isSharedCheck_756_ = !lean_is_exclusive(v___x_735_);
if (v_isSharedCheck_756_ == 0)
{
v___x_751_ = v___x_735_;
v_isShared_752_ = v_isSharedCheck_756_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_a_749_);
lean_dec(v___x_735_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_756_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v___x_754_; 
if (v_isShared_752_ == 0)
{
v___x_754_ = v___x_751_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v_a_749_);
v___x_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
return v___x_754_;
}
}
}
}
else
{
lean_object* v_a_757_; lean_object* v___x_759_; uint8_t v_isShared_760_; uint8_t v_isSharedCheck_764_; 
lean_dec(v___x_713_);
lean_dec(v___x_705_);
lean_dec_ref(v___x_704_);
lean_dec_ref(v___x_698_);
lean_dec_ref(v___x_696_);
lean_dec(v_levelParams_680_);
lean_dec(v_belowName_679_);
v_a_757_ = lean_ctor_get(v___x_723_, 0);
v_isSharedCheck_764_ = !lean_is_exclusive(v___x_723_);
if (v_isSharedCheck_764_ == 0)
{
v___x_759_ = v___x_723_;
v_isShared_760_ = v_isSharedCheck_764_;
goto v_resetjp_758_;
}
else
{
lean_inc(v_a_757_);
lean_dec(v___x_723_);
v___x_759_ = lean_box(0);
v_isShared_760_ = v_isSharedCheck_764_;
goto v_resetjp_758_;
}
v_resetjp_758_:
{
lean_object* v___x_762_; 
if (v_isShared_760_ == 0)
{
v___x_762_ = v___x_759_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v_a_757_);
v___x_762_ = v_reuseFailAlloc_763_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
return v___x_762_;
}
}
}
}
else
{
lean_object* v_a_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_772_; 
lean_dec(v___x_713_);
lean_dec(v___x_705_);
lean_dec_ref(v___x_704_);
lean_dec_ref(v___x_700_);
lean_dec_ref(v___x_698_);
lean_dec_ref(v___x_696_);
lean_dec(v_levelParams_680_);
lean_dec(v_belowName_679_);
v_a_765_ = lean_ctor_get(v___x_720_, 0);
v_isSharedCheck_772_ = !lean_is_exclusive(v___x_720_);
if (v_isSharedCheck_772_ == 0)
{
v___x_767_ = v___x_720_;
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_a_765_);
lean_dec(v___x_720_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v___x_770_; 
if (v_isShared_768_ == 0)
{
v___x_770_ = v___x_767_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_a_765_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
}
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
lean_dec(v_a_711_);
lean_dec_ref(v___x_704_);
lean_dec_ref(v___x_700_);
lean_dec_ref(v___x_698_);
lean_dec_ref(v___x_696_);
lean_dec(v___x_689_);
lean_dec(v_levelParams_680_);
lean_dec(v_belowName_679_);
lean_dec(v_recName_678_);
lean_dec(v_tail_677_);
lean_dec(v_head_676_);
v___x_773_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5);
v___x_774_ = l_Lean_MessageData_ofExpr(v___x_705_);
v___x_775_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_775_, 0, v___x_773_);
lean_ctor_set(v___x_775_, 1, v___x_774_);
v___x_776_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7);
v___x_777_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_777_, 0, v___x_775_);
lean_ctor_set(v___x_777_, 1, v___x_776_);
v___x_778_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_777_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
return v___x_778_;
}
}
else
{
lean_object* v_a_779_; lean_object* v___x_781_; uint8_t v_isShared_782_; uint8_t v_isSharedCheck_786_; 
lean_dec(v___x_705_);
lean_dec_ref(v___x_704_);
lean_dec_ref(v___x_700_);
lean_dec_ref(v___x_698_);
lean_dec_ref(v___x_696_);
lean_dec(v___x_689_);
lean_dec(v_levelParams_680_);
lean_dec(v_belowName_679_);
lean_dec(v_recName_678_);
lean_dec(v_tail_677_);
lean_dec(v_head_676_);
v_a_779_ = lean_ctor_get(v___x_710_, 0);
v_isSharedCheck_786_ = !lean_is_exclusive(v___x_710_);
if (v_isSharedCheck_786_ == 0)
{
v___x_781_ = v___x_710_;
v_isShared_782_ = v_isSharedCheck_786_;
goto v_resetjp_780_;
}
else
{
lean_inc(v_a_779_);
lean_dec(v___x_710_);
v___x_781_ = lean_box(0);
v_isShared_782_ = v_isSharedCheck_786_;
goto v_resetjp_780_;
}
v_resetjp_780_:
{
lean_object* v___x_784_; 
if (v_isShared_782_ == 0)
{
v___x_784_ = v___x_781_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_a_779_);
v___x_784_ = v_reuseFailAlloc_785_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
return v___x_784_;
}
}
}
}
else
{
lean_object* v_a_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_794_; 
lean_dec(v___x_705_);
lean_dec_ref(v___x_704_);
lean_dec_ref(v___x_700_);
lean_dec_ref(v___x_698_);
lean_dec_ref(v___x_696_);
lean_dec(v___x_689_);
lean_dec(v_levelParams_680_);
lean_dec(v_belowName_679_);
lean_dec(v_recName_678_);
lean_dec(v_tail_677_);
lean_dec(v_head_676_);
v_a_787_ = lean_ctor_get(v___x_708_, 0);
v_isSharedCheck_794_ = !lean_is_exclusive(v___x_708_);
if (v_isSharedCheck_794_ == 0)
{
v___x_789_ = v___x_708_;
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_a_787_);
lean_dec(v___x_708_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_792_; 
if (v_isShared_790_ == 0)
{
v___x_792_ = v___x_789_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_a_787_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
}
else
{
lean_object* v_a_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_802_; 
lean_dec(v___x_705_);
lean_dec_ref(v___x_704_);
lean_dec_ref(v___x_700_);
lean_dec_ref(v___x_698_);
lean_dec_ref(v___x_696_);
lean_dec(v___x_689_);
lean_dec(v_levelParams_680_);
lean_dec(v_belowName_679_);
lean_dec(v_recName_678_);
lean_dec(v_tail_677_);
lean_dec(v_head_676_);
v_a_795_ = lean_ctor_get(v___x_706_, 0);
v_isSharedCheck_802_ = !lean_is_exclusive(v___x_706_);
if (v_isSharedCheck_802_ == 0)
{
v___x_797_ = v___x_706_;
v_isShared_798_ = v_isSharedCheck_802_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_a_795_);
lean_dec(v___x_706_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_802_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___x_800_; 
if (v_isShared_798_ == 0)
{
v___x_800_ = v___x_797_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v_a_795_);
v___x_800_ = v_reuseFailAlloc_801_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
return v___x_800_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___boxed(lean_object* v_nParams_803_, lean_object* v_numMotives_804_, lean_object* v_numMinors_805_, lean_object* v___x_806_, lean_object* v_head_807_, lean_object* v_tail_808_, lean_object* v_recName_809_, lean_object* v_belowName_810_, lean_object* v_levelParams_811_, lean_object* v_refArgs_812_, lean_object* v_x_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0(v_nParams_803_, v_numMotives_804_, v_numMinors_805_, v___x_806_, v_head_807_, v_tail_808_, v_recName_809_, v_belowName_810_, v_levelParams_811_, v_refArgs_812_, v_x_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_);
lean_dec(v___y_817_);
lean_dec_ref(v___y_816_);
lean_dec(v___y_815_);
lean_dec_ref(v___y_814_);
lean_dec_ref(v_x_813_);
lean_dec_ref(v___x_806_);
lean_dec(v_numMinors_805_);
lean_dec(v_numMotives_804_);
return v_res_819_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_820_; lean_object* v___x_821_; 
v___x_820_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0);
v___x_821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_821_, 0, v___x_820_);
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg(){
_start:
{
lean_object* v___x_823_; 
v___x_823_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___closed__0);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg___boxed(lean_object* v___dummy_824_){
_start:
{
lean_object* v_res_825_; 
v_res_825_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg();
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__1(lean_object* v_a_826_, lean_object* v_a_827_){
_start:
{
if (!lean_is_scalar(v_a_826_))
{
lean_object* v_head_829_; lean_object* v_tail_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_839_; 
v_head_829_ = lean_ctor_get(v_a_826_, 0);
v_tail_830_ = lean_ctor_get(v_a_826_, 1);
v_isSharedCheck_839_ = !lean_is_exclusive(v_a_826_);
if (v_isSharedCheck_839_ == 0)
{
v___x_832_ = v_a_826_;
v_isShared_833_ = v_isSharedCheck_839_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_tail_830_);
lean_inc(v_head_829_);
lean_dec(v_a_826_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_839_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
lean_object* v___x_834_; lean_object* v___x_836_; 
v___x_834_ = l_Lean_Level_param___override(v_head_829_);
if (v_isShared_833_ == 0)
{
lean_ctor_set(v___x_832_, 1, v_a_827_);
lean_ctor_set(v___x_832_, 0, v___x_834_);
v___x_836_ = v___x_832_;
goto v_reusejp_835_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v___x_834_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v_a_827_);
v___x_836_ = v_reuseFailAlloc_838_;
goto v_reusejp_835_;
}
v_reusejp_835_:
{
v_a_826_ = v_tail_830_;
v_a_827_ = v___x_836_;
goto _start;
}
}
}
else
{
lean_object* v___x_828_; 
v___x_828_ = l_List_reverse___redArg(v_a_827_);
return v___x_828_;
}
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_840_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0);
v___x_841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
return v___x_841_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_842_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0);
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v___x_842_);
lean_ctor_set(v___x_843_, 1, v___x_842_);
return v___x_843_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2(void){
_start:
{
lean_object* v___x_844_; 
v___x_844_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11___redArg();
return v___x_844_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3(void){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; 
v___x_845_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0);
v___x_846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_845_);
lean_ctor_set(v___x_846_, 1, v___x_845_);
return v___x_846_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__4(void){
_start:
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_847_ = lean_unsigned_to_nat(0u);
v___x_848_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0);
v___x_849_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
lean_ctor_set(v___x_849_, 1, v___x_848_);
lean_ctor_set(v___x_849_, 2, v___x_847_);
return v___x_849_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5(void){
_start:
{
lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_850_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0);
v___x_851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
lean_ctor_set(v___x_851_, 1, v___x_850_);
return v___x_851_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6(void){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; 
v___x_852_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0);
v___x_853_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5);
v___x_854_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__4, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__4_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__4);
v___x_855_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3);
v___x_856_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0);
v___x_857_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2);
v___x_858_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_858_, 0, v___x_857_);
lean_ctor_set(v___x_858_, 1, v___x_856_);
lean_ctor_set(v___x_858_, 2, v___x_855_);
lean_ctor_set(v___x_858_, 3, v___x_856_);
lean_ctor_set(v___x_858_, 4, v___x_856_);
lean_ctor_set(v___x_858_, 5, v___x_856_);
lean_ctor_set(v___x_858_, 6, v___x_854_);
lean_ctor_set(v___x_858_, 7, v___x_853_);
lean_ctor_set(v___x_858_, 8, v___x_852_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg(lean_object* v_declName_859_, uint8_t v_s_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
lean_object* v___x_864_; lean_object* v_env_865_; lean_object* v_nextMacroScope_866_; lean_object* v_ngen_867_; lean_object* v_auxDeclNGen_868_; lean_object* v_traceState_869_; lean_object* v_recordedDeps_870_; lean_object* v_messages_871_; lean_object* v_infoState_872_; lean_object* v_snapshotTasks_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_902_; 
v___x_864_ = lean_st_ref_take(v___y_862_);
v_env_865_ = lean_ctor_get(v___x_864_, 0);
v_nextMacroScope_866_ = lean_ctor_get(v___x_864_, 1);
v_ngen_867_ = lean_ctor_get(v___x_864_, 2);
v_auxDeclNGen_868_ = lean_ctor_get(v___x_864_, 3);
v_traceState_869_ = lean_ctor_get(v___x_864_, 4);
v_recordedDeps_870_ = lean_ctor_get(v___x_864_, 6);
v_messages_871_ = lean_ctor_get(v___x_864_, 7);
v_infoState_872_ = lean_ctor_get(v___x_864_, 8);
v_snapshotTasks_873_ = lean_ctor_get(v___x_864_, 9);
v_isSharedCheck_902_ = !lean_is_exclusive(v___x_864_);
if (v_isSharedCheck_902_ == 0)
{
lean_object* v_unused_903_; 
v_unused_903_ = lean_ctor_get(v___x_864_, 5);
lean_dec(v_unused_903_);
v___x_875_ = v___x_864_;
v_isShared_876_ = v_isSharedCheck_902_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_snapshotTasks_873_);
lean_inc(v_infoState_872_);
lean_inc(v_messages_871_);
lean_inc(v_recordedDeps_870_);
lean_inc(v_traceState_869_);
lean_inc(v_auxDeclNGen_868_);
lean_inc(v_ngen_867_);
lean_inc(v_nextMacroScope_866_);
lean_inc(v_env_865_);
lean_dec(v___x_864_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_902_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
uint8_t v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_882_; 
v___x_877_ = 0;
v___x_878_ = lean_box(0);
v___x_879_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_865_, v_declName_859_, v_s_860_, v___x_877_, v___x_878_);
v___x_880_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1);
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 5, v___x_880_);
lean_ctor_set(v___x_875_, 0, v___x_879_);
v___x_882_ = v___x_875_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v___x_879_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v_nextMacroScope_866_);
lean_ctor_set(v_reuseFailAlloc_901_, 2, v_ngen_867_);
lean_ctor_set(v_reuseFailAlloc_901_, 3, v_auxDeclNGen_868_);
lean_ctor_set(v_reuseFailAlloc_901_, 4, v_traceState_869_);
lean_ctor_set(v_reuseFailAlloc_901_, 5, v___x_880_);
lean_ctor_set(v_reuseFailAlloc_901_, 6, v_recordedDeps_870_);
lean_ctor_set(v_reuseFailAlloc_901_, 7, v_messages_871_);
lean_ctor_set(v_reuseFailAlloc_901_, 8, v_infoState_872_);
lean_ctor_set(v_reuseFailAlloc_901_, 9, v_snapshotTasks_873_);
v___x_882_ = v_reuseFailAlloc_901_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v_mctx_885_; lean_object* v_zetaDeltaFVarIds_886_; lean_object* v_postponed_887_; lean_object* v_diag_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_899_; 
v___x_883_ = lean_st_ref_put(v___y_862_, v___x_882_);
v___x_884_ = lean_st_ref_take(v___y_861_);
v_mctx_885_ = lean_ctor_get(v___x_884_, 0);
v_zetaDeltaFVarIds_886_ = lean_ctor_get(v___x_884_, 2);
v_postponed_887_ = lean_ctor_get(v___x_884_, 3);
v_diag_888_ = lean_ctor_get(v___x_884_, 4);
v_isSharedCheck_899_ = !lean_is_exclusive(v___x_884_);
if (v_isSharedCheck_899_ == 0)
{
lean_object* v_unused_900_; 
v_unused_900_ = lean_ctor_get(v___x_884_, 1);
lean_dec(v_unused_900_);
v___x_890_ = v___x_884_;
v_isShared_891_ = v_isSharedCheck_899_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_diag_888_);
lean_inc(v_postponed_887_);
lean_inc(v_zetaDeltaFVarIds_886_);
lean_inc(v_mctx_885_);
lean_dec(v___x_884_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_899_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_895_; 
v___x_892_ = lean_box(0);
v___x_893_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 1, v___x_893_);
v___x_895_ = v___x_890_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v_mctx_885_);
lean_ctor_set(v_reuseFailAlloc_898_, 1, v___x_893_);
lean_ctor_set(v_reuseFailAlloc_898_, 2, v_zetaDeltaFVarIds_886_);
lean_ctor_set(v_reuseFailAlloc_898_, 3, v_postponed_887_);
lean_ctor_set(v_reuseFailAlloc_898_, 4, v_diag_888_);
v___x_895_ = v_reuseFailAlloc_898_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_896_ = lean_st_ref_put(v___y_861_, v___x_895_);
v___x_897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_897_, 0, v___x_892_);
return v___x_897_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___boxed(lean_object* v_declName_904_, lean_object* v_s_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_){
_start:
{
uint8_t v_s_boxed_909_; lean_object* v_res_910_; 
v_s_boxed_909_ = lean_unbox(v_s_905_);
v_res_910_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg(v_declName_904_, v_s_boxed_909_, v___y_906_, v___y_907_);
lean_dec(v___y_907_);
lean_dec(v___y_906_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(lean_object* v_declName_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_){
_start:
{
uint8_t v___x_917_; lean_object* v___x_918_; 
v___x_917_ = 0;
v___x_918_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg(v_declName_911_, v___x_917_, v___y_913_, v___y_915_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7___boxed(lean_object* v_declName_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
lean_object* v_res_925_; 
v_res_925_ = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(v_declName_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
lean_dec(v___y_921_);
lean_dec_ref(v___y_920_);
return v_res_925_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0(void){
_start:
{
lean_object* v___x_926_; lean_object* v___x_927_; 
v___x_926_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___redArg___closed__0);
v___x_927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_927_, 0, v___x_926_);
return v___x_927_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__1(void){
_start:
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_928_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0);
v___x_929_ = lean_unsigned_to_nat(0u);
v___x_930_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_930_, 0, v___x_929_);
lean_ctor_set(v___x_930_, 1, v___x_929_);
lean_ctor_set(v___x_930_, 2, v___x_929_);
lean_ctor_set(v___x_930_, 3, v___x_929_);
lean_ctor_set(v___x_930_, 4, v___x_928_);
lean_ctor_set(v___x_930_, 5, v___x_928_);
lean_ctor_set(v___x_930_, 6, v___x_928_);
lean_ctor_set(v___x_930_, 7, v___x_928_);
lean_ctor_set(v___x_930_, 8, v___x_928_);
lean_ctor_set(v___x_930_, 9, v___x_928_);
lean_ctor_set(v___x_930_, 10, v___x_928_);
return v___x_930_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__2(void){
_start:
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_931_ = lean_unsigned_to_nat(32u);
v___x_932_ = lean_mk_empty_array_with_capacity(v___x_931_);
v___x_933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
return v___x_933_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__3(void){
_start:
{
size_t v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; 
v___x_934_ = ((size_t)5ULL);
v___x_935_ = lean_unsigned_to_nat(0u);
v___x_936_ = lean_unsigned_to_nat(32u);
v___x_937_ = lean_mk_empty_array_with_capacity(v___x_936_);
v___x_938_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__2);
v___x_939_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_939_, 0, v___x_938_);
lean_ctor_set(v___x_939_, 1, v___x_937_);
lean_ctor_set(v___x_939_, 2, v___x_935_);
lean_ctor_set(v___x_939_, 3, v___x_935_);
lean_ctor_set_usize(v___x_939_, 4, v___x_934_);
return v___x_939_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__4(void){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_940_ = lean_box(1);
v___x_941_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__3);
v___x_942_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__0);
v___x_943_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_943_, 0, v___x_942_);
lean_ctor_set(v___x_943_, 1, v___x_941_);
lean_ctor_set(v___x_943_, 2, v___x_940_);
return v___x_943_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6(void){
_start:
{
lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_945_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__5));
v___x_946_ = l_Lean_stringToMessageData(v___x_945_);
return v___x_946_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__8(void){
_start:
{
lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_948_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__7));
v___x_949_ = l_Lean_stringToMessageData(v___x_948_);
return v___x_949_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__10(void){
_start:
{
lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_951_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__9));
v___x_952_ = l_Lean_stringToMessageData(v___x_951_);
return v___x_952_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__12(void){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__11));
v___x_955_ = l_Lean_stringToMessageData(v___x_954_);
return v___x_955_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__14(void){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__13));
v___x_958_ = l_Lean_stringToMessageData(v___x_957_);
return v___x_958_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__16(void){
_start:
{
lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_960_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__15));
v___x_961_ = l_Lean_stringToMessageData(v___x_960_);
return v___x_961_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__18(void){
_start:
{
lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_963_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__17));
v___x_964_ = l_Lean_stringToMessageData(v___x_963_);
return v___x_964_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__20(void){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_966_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__19));
v___x_967_ = l_Lean_stringToMessageData(v___x_966_);
return v___x_967_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__22(void){
_start:
{
lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_969_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__21));
v___x_970_ = l_Lean_stringToMessageData(v___x_969_);
return v___x_970_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__24(void){
_start:
{
lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_972_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__23));
v___x_973_ = l_Lean_stringToMessageData(v___x_972_);
return v___x_973_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__26(void){
_start:
{
lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_975_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__25));
v___x_976_ = l_Lean_stringToMessageData(v___x_975_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg(lean_object* v_msg_977_, lean_object* v_declHint_978_, lean_object* v___y_979_){
_start:
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v_env_983_; uint8_t v___x_984_; 
v___x_981_ = lean_box(0);
v___x_982_ = lean_st_ref_get(v___y_979_);
v_env_983_ = lean_ctor_get(v___x_982_, 0);
lean_inc_ref(v_env_983_);
lean_dec(v___x_982_);
v___x_984_ = l_Lean_Name_isAnonymous(v_declHint_978_);
if (v___x_984_ == 0)
{
uint8_t v_isExporting_985_; 
v_isExporting_985_ = lean_ctor_get_uint8(v_env_983_, sizeof(void*)*13);
if (v_isExporting_985_ == 0)
{
lean_object* v___x_986_; 
lean_dec_ref(v_env_983_);
lean_dec(v_declHint_978_);
v___x_986_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_986_, 0, v_msg_977_);
return v___x_986_;
}
else
{
lean_object* v___x_987_; uint8_t v___x_988_; 
lean_inc_ref(v_env_983_);
v___x_987_ = l_Lean_Environment_setExporting(v_env_983_, v___x_984_);
v___x_988_ = l_Lean_Environment_contains(v___x_987_, v_declHint_978_, v_isExporting_985_);
if (v___x_988_ == 0)
{
lean_object* v___x_989_; 
lean_dec_ref(v___x_987_);
lean_dec_ref(v_env_983_);
lean_dec(v_declHint_978_);
v___x_989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_989_, 0, v_msg_977_);
return v___x_989_;
}
else
{
lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v_c_995_; lean_object* v___x_996_; 
v___x_990_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__1);
v___x_991_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__4);
v___x_992_ = l_Lean_Options_empty;
lean_inc_ref(v___x_987_);
v___x_993_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_993_, 0, v___x_987_);
lean_ctor_set(v___x_993_, 1, v___x_990_);
lean_ctor_set(v___x_993_, 2, v___x_991_);
lean_ctor_set(v___x_993_, 3, v___x_992_);
lean_inc(v_declHint_978_);
v___x_994_ = l_Lean_MessageData_ofConstName(v_declHint_978_, v___x_984_);
v_c_995_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_995_, 0, v___x_993_);
lean_ctor_set(v_c_995_, 1, v___x_994_);
v___x_996_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_987_, v_declHint_978_);
lean_dec_ref(v___x_987_);
if (!lean_is_scalar(v___x_996_))
{
lean_object* v_val_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1057_; 
v_val_1004_ = lean_ctor_get(v___x_996_, 0);
v_isSharedCheck_1057_ = !lean_is_exclusive(v___x_996_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1006_ = v___x_996_;
v_isShared_1007_ = v_isSharedCheck_1057_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_val_1004_);
lean_dec(v___x_996_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1057_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___x_1008_; lean_object* v_modules_1009_; lean_object* v_moduleNames_1010_; lean_object* v_mod_1011_; uint8_t v___x_1026_; 
v___x_1008_ = l_Lean_Environment_header(v_env_983_);
lean_dec_ref(v_env_983_);
v_modules_1009_ = lean_ctor_get(v___x_1008_, 3);
lean_inc_ref(v_modules_1009_);
v_moduleNames_1010_ = lean_ctor_get(v___x_1008_, 4);
lean_inc_ref(v_moduleNames_1010_);
lean_dec_ref(v___x_1008_);
v_mod_1011_ = lean_array_get(v___x_981_, v_moduleNames_1010_, v_val_1004_);
lean_dec_ref(v_moduleNames_1010_);
v___x_1026_ = l_Lean_isPrivateName(v_declHint_978_);
lean_dec(v_declHint_978_);
if (v___x_1026_ == 0)
{
lean_object* v___x_1027_; uint8_t v___x_1028_; 
v___x_1027_ = lean_array_get_size(v_modules_1009_);
v___x_1028_ = lean_nat_dec_lt(v_val_1004_, v___x_1027_);
if (v___x_1028_ == 0)
{
lean_dec_ref(v_modules_1009_);
lean_dec(v_val_1004_);
goto v___jp_1012_;
}
else
{
lean_object* v___x_1029_; lean_object* v_toImport_1030_; uint8_t v_isExported_1031_; 
v___x_1029_ = lean_array_fget(v_modules_1009_, v_val_1004_);
lean_dec(v_val_1004_);
lean_dec_ref(v_modules_1009_);
v_toImport_1030_ = lean_ctor_get(v___x_1029_, 0);
lean_inc_ref(v_toImport_1030_);
lean_dec(v___x_1029_);
v_isExported_1031_ = lean_ctor_get_uint8(v_toImport_1030_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1030_);
if (v_isExported_1031_ == 0)
{
goto v___jp_1012_;
}
else
{
lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
lean_del_object(v___x_1006_);
v___x_1032_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__16);
v___x_1033_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1032_);
lean_ctor_set(v___x_1033_, 1, v_c_995_);
v___x_1034_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__18);
v___x_1035_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1033_);
lean_ctor_set(v___x_1035_, 1, v___x_1034_);
v___x_1036_ = l_Lean_MessageData_ofName(v_mod_1011_);
lean_inc_ref(v___x_1036_);
v___x_1037_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___x_1035_);
lean_ctor_set(v___x_1037_, 1, v___x_1036_);
v___x_1038_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__20);
v___x_1039_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1039_, 0, v___x_1037_);
lean_ctor_set(v___x_1039_, 1, v___x_1038_);
v___x_1040_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1040_, 0, v___x_1039_);
lean_ctor_set(v___x_1040_, 1, v___x_1036_);
v___x_1041_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__22);
v___x_1042_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1040_);
lean_ctor_set(v___x_1042_, 1, v___x_1041_);
v___x_1043_ = l_Lean_MessageData_note(v___x_1042_);
v___x_1044_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1044_, 0, v_msg_977_);
lean_ctor_set(v___x_1044_, 1, v___x_1043_);
v___x_1045_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1044_);
return v___x_1045_;
}
}
}
else
{
lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; 
lean_dec_ref(v_modules_1009_);
lean_del_object(v___x_1006_);
lean_dec(v_val_1004_);
v___x_1046_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6);
v___x_1047_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1047_, 0, v___x_1046_);
lean_ctor_set(v___x_1047_, 1, v_c_995_);
v___x_1048_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__24);
v___x_1049_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1047_);
lean_ctor_set(v___x_1049_, 1, v___x_1048_);
v___x_1050_ = l_Lean_MessageData_ofName(v_mod_1011_);
v___x_1051_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1051_, 0, v___x_1049_);
lean_ctor_set(v___x_1051_, 1, v___x_1050_);
v___x_1052_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__26);
v___x_1053_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1051_);
lean_ctor_set(v___x_1053_, 1, v___x_1052_);
v___x_1054_ = l_Lean_MessageData_note(v___x_1053_);
v___x_1055_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1055_, 0, v_msg_977_);
lean_ctor_set(v___x_1055_, 1, v___x_1054_);
v___x_1056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1055_);
return v___x_1056_;
}
v___jp_1012_:
{
lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1024_; 
v___x_1013_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__10);
v___x_1014_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1014_, 0, v___x_1013_);
lean_ctor_set(v___x_1014_, 1, v_c_995_);
v___x_1015_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__12);
v___x_1016_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1014_);
lean_ctor_set(v___x_1016_, 1, v___x_1015_);
v___x_1017_ = l_Lean_MessageData_ofName(v_mod_1011_);
v___x_1018_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1018_, 0, v___x_1016_);
lean_ctor_set(v___x_1018_, 1, v___x_1017_);
v___x_1019_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__14);
v___x_1020_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1020_, 0, v___x_1018_);
lean_ctor_set(v___x_1020_, 1, v___x_1019_);
v___x_1021_ = l_Lean_MessageData_note(v___x_1020_);
v___x_1022_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1022_, 0, v_msg_977_);
lean_ctor_set(v___x_1022_, 1, v___x_1021_);
if (v_isShared_1007_ == 0)
{
lean_ctor_set_tag(v___x_1006_, 0);
lean_ctor_set(v___x_1006_, 0, v___x_1022_);
v___x_1024_ = v___x_1006_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v___x_1022_);
v___x_1024_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
return v___x_1024_;
}
}
}
}
else
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; 
lean_dec_ref(v_env_983_);
lean_dec(v_declHint_978_);
v___x_997_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__6);
v___x_998_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_998_, 0, v___x_997_);
lean_ctor_set(v___x_998_, 1, v_c_995_);
v___x_999_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___closed__8);
v___x_1000_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1000_, 0, v___x_998_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
v___x_1001_ = l_Lean_MessageData_note(v___x_1000_);
v___x_1002_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1002_, 0, v_msg_977_);
lean_ctor_set(v___x_1002_, 1, v___x_1001_);
v___x_1003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1002_);
return v___x_1003_;
}
}
}
}
else
{
lean_object* v___x_1058_; 
lean_dec_ref(v_env_983_);
lean_dec(v_declHint_978_);
v___x_1058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1058_, 0, v_msg_977_);
return v___x_1058_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg___boxed(lean_object* v_msg_1059_, lean_object* v_declHint_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_){
_start:
{
lean_object* v_res_1063_; 
v_res_1063_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg(v_msg_1059_, v_declHint_1060_, v___y_1061_);
lean_dec(v___y_1061_);
return v_res_1063_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15(lean_object* v_msg_1064_, lean_object* v_declHint_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v___x_1071_; lean_object* v_a_1072_; lean_object* v___x_1074_; uint8_t v_isShared_1075_; uint8_t v_isSharedCheck_1081_; 
v___x_1071_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg(v_msg_1064_, v_declHint_1065_, v___y_1069_);
v_a_1072_ = lean_ctor_get(v___x_1071_, 0);
v_isSharedCheck_1081_ = !lean_is_exclusive(v___x_1071_);
if (v_isSharedCheck_1081_ == 0)
{
v___x_1074_ = v___x_1071_;
v_isShared_1075_ = v_isSharedCheck_1081_;
goto v_resetjp_1073_;
}
else
{
lean_inc(v_a_1072_);
lean_dec(v___x_1071_);
v___x_1074_ = lean_box(0);
v_isShared_1075_ = v_isSharedCheck_1081_;
goto v_resetjp_1073_;
}
v_resetjp_1073_:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1079_; 
v___x_1076_ = l_Lean_unknownIdentifierMessageTag;
v___x_1077_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
lean_ctor_set(v___x_1077_, 1, v_a_1072_);
if (v_isShared_1075_ == 0)
{
lean_ctor_set(v___x_1074_, 0, v___x_1077_);
v___x_1079_ = v___x_1074_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v___x_1077_);
v___x_1079_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
return v___x_1079_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15___boxed(lean_object* v_msg_1082_, lean_object* v_declHint_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_){
_start:
{
lean_object* v_res_1089_; 
v_res_1089_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15(v_msg_1082_, v_declHint_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_);
lean_dec(v___y_1087_);
lean_dec_ref(v___y_1086_);
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg(lean_object* v_ref_1090_, lean_object* v_msg_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
lean_object* v_toCold_1097_; lean_object* v_currRecDepth_1098_; lean_object* v_ref_1099_; uint16_t v_optionFlags_1100_; uint8_t v_suppressElabErrors_1101_; uint8_t v_checkDeprecated_1102_; uint8_t v_isRecordingDeps_1103_; lean_object* v_ref_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
v_toCold_1097_ = lean_ctor_get(v___y_1094_, 0);
v_currRecDepth_1098_ = lean_ctor_get(v___y_1094_, 1);
v_ref_1099_ = lean_ctor_get(v___y_1094_, 2);
v_optionFlags_1100_ = lean_ctor_get_uint16(v___y_1094_, sizeof(void*)*3);
v_suppressElabErrors_1101_ = lean_ctor_get_uint8(v___y_1094_, sizeof(void*)*3 + 2);
v_checkDeprecated_1102_ = lean_ctor_get_uint8(v___y_1094_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1103_ = lean_ctor_get_uint8(v___y_1094_, sizeof(void*)*3 + 4);
v_ref_1104_ = l_Lean_replaceRef(v_ref_1090_, v_ref_1099_);
lean_inc(v_currRecDepth_1098_);
lean_inc_ref(v_toCold_1097_);
v___x_1105_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1105_, 0, v_toCold_1097_);
lean_ctor_set(v___x_1105_, 1, v_currRecDepth_1098_);
lean_ctor_set(v___x_1105_, 2, v_ref_1104_);
lean_ctor_set_uint16(v___x_1105_, sizeof(void*)*3, v_optionFlags_1100_);
lean_ctor_set_uint8(v___x_1105_, sizeof(void*)*3 + 2, v_suppressElabErrors_1101_);
lean_ctor_set_uint8(v___x_1105_, sizeof(void*)*3 + 3, v_checkDeprecated_1102_);
lean_ctor_set_uint8(v___x_1105_, sizeof(void*)*3 + 4, v_isRecordingDeps_1103_);
v___x_1106_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v_msg_1091_, v___y_1092_, v___y_1093_, v___x_1105_, v___y_1095_);
lean_dec_ref_known(v___x_1105_, 3);
return v___x_1106_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg___boxed(lean_object* v_ref_1107_, lean_object* v_msg_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v_res_1114_; 
v_res_1114_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg(v_ref_1107_, v_msg_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v_ref_1107_);
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg(lean_object* v_ref_1115_, lean_object* v_msg_1116_, lean_object* v_declHint_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_){
_start:
{
lean_object* v___x_1123_; lean_object* v_a_1124_; lean_object* v___x_1125_; 
v___x_1123_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15(v_msg_1116_, v_declHint_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_);
v_a_1124_ = lean_ctor_get(v___x_1123_, 0);
lean_inc(v_a_1124_);
lean_dec_ref(v___x_1123_);
v___x_1125_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg(v_ref_1115_, v_a_1124_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_);
return v___x_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg___boxed(lean_object* v_ref_1126_, lean_object* v_msg_1127_, lean_object* v_declHint_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_){
_start:
{
lean_object* v_res_1134_; 
v_res_1134_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg(v_ref_1126_, v_msg_1127_, v_declHint_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
lean_dec(v___y_1130_);
lean_dec_ref(v___y_1129_);
lean_dec(v_ref_1126_);
return v_res_1134_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_1136_; lean_object* v___x_1137_; 
v___x_1136_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__0));
v___x_1137_ = l_Lean_stringToMessageData(v___x_1136_);
return v___x_1137_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_1139_; lean_object* v___x_1140_; 
v___x_1139_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__2));
v___x_1140_ = l_Lean_stringToMessageData(v___x_1139_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg(lean_object* v_ref_1141_, lean_object* v_constName_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
lean_object* v___x_1148_; uint8_t v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1148_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__1);
v___x_1149_ = 0;
lean_inc(v_constName_1142_);
v___x_1150_ = l_Lean_MessageData_ofConstName(v_constName_1142_, v___x_1149_);
v___x_1151_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1148_);
lean_ctor_set(v___x_1151_, 1, v___x_1150_);
v___x_1152_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___closed__3);
v___x_1153_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1153_, 0, v___x_1151_);
lean_ctor_set(v___x_1153_, 1, v___x_1152_);
v___x_1154_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg(v_ref_1141_, v___x_1153_, v_constName_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_ref_1155_, lean_object* v_constName_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
lean_object* v_res_1162_; 
v_res_1162_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg(v_ref_1155_, v_constName_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
lean_dec(v_ref_1155_);
return v_res_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg(lean_object* v_constName_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_){
_start:
{
lean_object* v_ref_1169_; lean_object* v___x_1170_; 
v_ref_1169_ = lean_ctor_get(v___y_1166_, 2);
v___x_1170_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg(v_ref_1169_, v_constName_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
lean_object* v_res_1177_; 
v_res_1177_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg(v_constName_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
lean_dec(v___y_1175_);
lean_dec_ref(v___y_1174_);
lean_dec(v___y_1173_);
lean_dec_ref(v___y_1172_);
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(lean_object* v_constName_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
lean_object* v___x_1184_; lean_object* v_env_1185_; uint8_t v___x_1186_; lean_object* v___x_1187_; 
v___x_1184_ = lean_st_ref_get(v___y_1182_);
v_env_1185_ = lean_ctor_get(v___x_1184_, 0);
lean_inc_ref(v_env_1185_);
lean_dec(v___x_1184_);
v___x_1186_ = 0;
v___x_1187_ = l_Lean_Environment_find_x3f(v_env_1185_, v_constName_1178_, v___x_1186_);
lean_dec_ref(v_env_1185_);
if (!lean_is_scalar(v___x_1187_))
{
lean_object* v_val_1189_; lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1196_; 
lean_dec(v_constName_1178_);
v_val_1189_ = lean_ctor_get(v___x_1187_, 0);
v_isSharedCheck_1196_ = !lean_is_exclusive(v___x_1187_);
if (v_isSharedCheck_1196_ == 0)
{
v___x_1191_ = v___x_1187_;
v_isShared_1192_ = v_isSharedCheck_1196_;
goto v_resetjp_1190_;
}
else
{
lean_inc(v_val_1189_);
lean_dec(v___x_1187_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1196_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v___x_1194_; 
if (v_isShared_1192_ == 0)
{
lean_ctor_set_tag(v___x_1191_, 0);
v___x_1194_ = v___x_1191_;
goto v_reusejp_1193_;
}
else
{
lean_object* v_reuseFailAlloc_1195_; 
v_reuseFailAlloc_1195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1195_, 0, v_val_1189_);
v___x_1194_ = v_reuseFailAlloc_1195_;
goto v_reusejp_1193_;
}
v_reusejp_1193_:
{
return v___x_1194_;
}
}
}
else
{
lean_object* v___x_1188_; 
v___x_1188_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg(v_constName_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_);
return v___x_1188_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0___boxed(lean_object* v_constName_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
lean_object* v_res_1203_; 
v_res_1203_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_constName_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_);
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
lean_dec(v___y_1199_);
lean_dec_ref(v___y_1198_);
return v_res_1203_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1(void){
_start:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; 
v___x_1205_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__0));
v___x_1206_ = l_Lean_stringToMessageData(v___x_1205_);
return v___x_1206_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3(void){
_start:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__2));
v___x_1209_ = l_Lean_stringToMessageData(v___x_1208_);
return v___x_1209_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__5(void){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__4));
v___x_1212_ = l_Lean_stringToMessageData(v___x_1211_);
return v___x_1212_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(lean_object* v_recName_1213_, lean_object* v_nParams_1214_, lean_object* v_belowName_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_){
_start:
{
lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1221_ = l_Lean_instInhabitedExpr;
lean_inc(v_recName_1213_);
v___x_1222_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_recName_1213_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_);
if (lean_ptr_tag(v___x_1222_) == 0)
{
lean_object* v_a_1223_; 
v_a_1223_ = lean_ctor_get(v___x_1222_, 0);
lean_inc(v_a_1223_);
lean_dec_ref_known(v___x_1222_, 1);
if (lean_obj_tag(v_a_1223_) == 7)
{
lean_object* v_val_1224_; lean_object* v___x_1226_; uint8_t v_isShared_1227_; uint8_t v_isSharedCheck_1341_; 
v_val_1224_ = lean_ctor_get(v_a_1223_, 0);
v_isSharedCheck_1341_ = !lean_is_exclusive(v_a_1223_);
if (v_isSharedCheck_1341_ == 0)
{
v___x_1226_ = v_a_1223_;
v_isShared_1227_ = v_isSharedCheck_1341_;
goto v_resetjp_1225_;
}
else
{
lean_inc(v_val_1224_);
lean_dec(v_a_1223_);
v___x_1226_ = lean_box(0);
v_isShared_1227_ = v_isSharedCheck_1341_;
goto v_resetjp_1225_;
}
v_resetjp_1225_:
{
lean_object* v_toConstantVal_1228_; lean_object* v_numMotives_1229_; lean_object* v_numMinors_1230_; lean_object* v_levelParams_1231_; lean_object* v_type_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v_toConstantVal_1228_ = lean_ctor_get(v_val_1224_, 0);
lean_inc_ref(v_toConstantVal_1228_);
v_numMotives_1229_ = lean_ctor_get(v_val_1224_, 4);
lean_inc(v_numMotives_1229_);
v_numMinors_1230_ = lean_ctor_get(v_val_1224_, 5);
lean_inc(v_numMinors_1230_);
lean_dec_ref(v_val_1224_);
v_levelParams_1231_ = lean_ctor_get(v_toConstantVal_1228_, 1);
lean_inc_n(v_levelParams_1231_, 2);
v_type_1232_ = lean_ctor_get(v_toConstantVal_1228_, 2);
lean_inc_ref(v_type_1232_);
lean_dec_ref(v_toConstantVal_1228_);
v___x_1233_ = lean_box(0);
v___x_1234_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__1(v_levelParams_1231_, v___x_1233_);
if (lean_obj_tag(v___x_1234_) == 1)
{
lean_object* v_head_1235_; lean_object* v_tail_1236_; lean_object* v___f_1237_; uint8_t v___x_1238_; lean_object* v___x_1239_; 
v_head_1235_ = lean_ctor_get(v___x_1234_, 0);
lean_inc(v_head_1235_);
v_tail_1236_ = lean_ctor_get(v___x_1234_, 1);
lean_inc(v_tail_1236_);
lean_dec_ref_known(v___x_1234_, 2);
v___f_1237_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___boxed), 16, 9);
lean_closure_set(v___f_1237_, 0, v_nParams_1214_);
lean_closure_set(v___f_1237_, 1, v_numMotives_1229_);
lean_closure_set(v___f_1237_, 2, v_numMinors_1230_);
lean_closure_set(v___f_1237_, 3, v___x_1221_);
lean_closure_set(v___f_1237_, 4, v_head_1235_);
lean_closure_set(v___f_1237_, 5, v_tail_1236_);
lean_closure_set(v___f_1237_, 6, v_recName_1213_);
lean_closure_set(v___f_1237_, 7, v_belowName_1215_);
lean_closure_set(v___f_1237_, 8, v_levelParams_1231_);
v___x_1238_ = 0;
v___x_1239_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_type_1232_, v___f_1237_, v___x_1238_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_);
if (lean_ptr_tag(v___x_1239_) == 0)
{
lean_object* v_a_1240_; lean_object* v___x_1242_; 
v_a_1240_ = lean_ctor_get(v___x_1239_, 0);
lean_inc_n(v_a_1240_, 2);
lean_dec_ref_known(v___x_1239_, 1);
if (v_isShared_1227_ == 0)
{
lean_ctor_set_tag(v___x_1226_, 1);
lean_ctor_set(v___x_1226_, 0, v_a_1240_);
v___x_1242_ = v___x_1226_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v_a_1240_);
v___x_1242_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
lean_object* v___x_1243_; 
v___x_1243_ = l_Lean_addDecl(v___x_1242_, v___x_1238_, v_a_1218_, v_a_1219_);
if (lean_ptr_tag(v___x_1243_) == 0)
{
lean_object* v_toConstantVal_1244_; lean_object* v_name_1245_; lean_object* v___x_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1324_; 
lean_dec_ref_known(v___x_1243_, 1);
v_toConstantVal_1244_ = lean_ctor_get(v_a_1240_, 0);
lean_inc_ref(v_toConstantVal_1244_);
lean_dec(v_a_1240_);
v_name_1245_ = lean_ctor_get(v_toConstantVal_1244_, 0);
lean_inc_n(v_name_1245_, 2);
lean_dec_ref(v_toConstantVal_1244_);
v___x_1246_ = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(v_name_1245_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_);
v_isSharedCheck_1324_ = !lean_is_exclusive(v___x_1246_);
if (v_isSharedCheck_1324_ == 0)
{
lean_object* v_unused_1325_; 
v_unused_1325_ = lean_ctor_get(v___x_1246_, 0);
lean_dec(v_unused_1325_);
v___x_1248_ = v___x_1246_;
v_isShared_1249_ = v_isSharedCheck_1324_;
goto v_resetjp_1247_;
}
else
{
lean_dec(v___x_1246_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1324_;
goto v_resetjp_1247_;
}
v_resetjp_1247_:
{
lean_object* v___x_1250_; lean_object* v_env_1251_; lean_object* v_nextMacroScope_1252_; lean_object* v_ngen_1253_; lean_object* v_auxDeclNGen_1254_; lean_object* v_traceState_1255_; lean_object* v_recordedDeps_1256_; lean_object* v_messages_1257_; lean_object* v_infoState_1258_; lean_object* v_snapshotTasks_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1322_; 
v___x_1250_ = lean_st_ref_take(v_a_1219_);
v_env_1251_ = lean_ctor_get(v___x_1250_, 0);
v_nextMacroScope_1252_ = lean_ctor_get(v___x_1250_, 1);
v_ngen_1253_ = lean_ctor_get(v___x_1250_, 2);
v_auxDeclNGen_1254_ = lean_ctor_get(v___x_1250_, 3);
v_traceState_1255_ = lean_ctor_get(v___x_1250_, 4);
v_recordedDeps_1256_ = lean_ctor_get(v___x_1250_, 6);
v_messages_1257_ = lean_ctor_get(v___x_1250_, 7);
v_infoState_1258_ = lean_ctor_get(v___x_1250_, 8);
v_snapshotTasks_1259_ = lean_ctor_get(v___x_1250_, 9);
v_isSharedCheck_1322_ = !lean_is_exclusive(v___x_1250_);
if (v_isSharedCheck_1322_ == 0)
{
lean_object* v_unused_1323_; 
v_unused_1323_ = lean_ctor_get(v___x_1250_, 5);
lean_dec(v_unused_1323_);
v___x_1261_ = v___x_1250_;
v_isShared_1262_ = v_isSharedCheck_1322_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_snapshotTasks_1259_);
lean_inc(v_infoState_1258_);
lean_inc(v_messages_1257_);
lean_inc(v_recordedDeps_1256_);
lean_inc(v_traceState_1255_);
lean_inc(v_auxDeclNGen_1254_);
lean_inc(v_ngen_1253_);
lean_inc(v_nextMacroScope_1252_);
lean_inc(v_env_1251_);
lean_dec(v___x_1250_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1322_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1266_; 
lean_inc(v_name_1245_);
v___x_1263_ = l_Lean_markAuxRecursor(v_env_1251_, v_name_1245_);
v___x_1264_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1);
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 5, v___x_1264_);
lean_ctor_set(v___x_1261_, 0, v___x_1263_);
v___x_1266_ = v___x_1261_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v___x_1263_);
lean_ctor_set(v_reuseFailAlloc_1321_, 1, v_nextMacroScope_1252_);
lean_ctor_set(v_reuseFailAlloc_1321_, 2, v_ngen_1253_);
lean_ctor_set(v_reuseFailAlloc_1321_, 3, v_auxDeclNGen_1254_);
lean_ctor_set(v_reuseFailAlloc_1321_, 4, v_traceState_1255_);
lean_ctor_set(v_reuseFailAlloc_1321_, 5, v___x_1264_);
lean_ctor_set(v_reuseFailAlloc_1321_, 6, v_recordedDeps_1256_);
lean_ctor_set(v_reuseFailAlloc_1321_, 7, v_messages_1257_);
lean_ctor_set(v_reuseFailAlloc_1321_, 8, v_infoState_1258_);
lean_ctor_set(v_reuseFailAlloc_1321_, 9, v_snapshotTasks_1259_);
v___x_1266_ = v_reuseFailAlloc_1321_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v_mctx_1269_; lean_object* v_zetaDeltaFVarIds_1270_; lean_object* v_postponed_1271_; lean_object* v_diag_1272_; lean_object* v___x_1274_; uint8_t v_isShared_1275_; uint8_t v_isSharedCheck_1319_; 
v___x_1267_ = lean_st_ref_put(v_a_1219_, v___x_1266_);
v___x_1268_ = lean_st_ref_take(v_a_1217_);
v_mctx_1269_ = lean_ctor_get(v___x_1268_, 0);
v_zetaDeltaFVarIds_1270_ = lean_ctor_get(v___x_1268_, 2);
v_postponed_1271_ = lean_ctor_get(v___x_1268_, 3);
v_diag_1272_ = lean_ctor_get(v___x_1268_, 4);
v_isSharedCheck_1319_ = !lean_is_exclusive(v___x_1268_);
if (v_isSharedCheck_1319_ == 0)
{
lean_object* v_unused_1320_; 
v_unused_1320_ = lean_ctor_get(v___x_1268_, 1);
lean_dec(v_unused_1320_);
v___x_1274_ = v___x_1268_;
v_isShared_1275_ = v_isSharedCheck_1319_;
goto v_resetjp_1273_;
}
else
{
lean_inc(v_diag_1272_);
lean_inc(v_postponed_1271_);
lean_inc(v_zetaDeltaFVarIds_1270_);
lean_inc(v_mctx_1269_);
lean_dec(v___x_1268_);
v___x_1274_ = lean_box(0);
v_isShared_1275_ = v_isSharedCheck_1319_;
goto v_resetjp_1273_;
}
v_resetjp_1273_:
{
lean_object* v___x_1276_; lean_object* v___x_1278_; 
v___x_1276_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__6);
if (v_isShared_1275_ == 0)
{
lean_ctor_set(v___x_1274_, 1, v___x_1276_);
v___x_1278_ = v___x_1274_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v_mctx_1269_);
lean_ctor_set(v_reuseFailAlloc_1318_, 1, v___x_1276_);
lean_ctor_set(v_reuseFailAlloc_1318_, 2, v_zetaDeltaFVarIds_1270_);
lean_ctor_set(v_reuseFailAlloc_1318_, 3, v_postponed_1271_);
lean_ctor_set(v_reuseFailAlloc_1318_, 4, v_diag_1272_);
v___x_1278_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v_env_1281_; lean_object* v_nextMacroScope_1282_; lean_object* v_ngen_1283_; lean_object* v_auxDeclNGen_1284_; lean_object* v_traceState_1285_; lean_object* v_recordedDeps_1286_; lean_object* v_messages_1287_; lean_object* v_infoState_1288_; lean_object* v_snapshotTasks_1289_; lean_object* v___x_1291_; uint8_t v_isShared_1292_; uint8_t v_isSharedCheck_1316_; 
v___x_1279_ = lean_st_ref_put(v_a_1217_, v___x_1278_);
v___x_1280_ = lean_st_ref_take(v_a_1219_);
v_env_1281_ = lean_ctor_get(v___x_1280_, 0);
v_nextMacroScope_1282_ = lean_ctor_get(v___x_1280_, 1);
v_ngen_1283_ = lean_ctor_get(v___x_1280_, 2);
v_auxDeclNGen_1284_ = lean_ctor_get(v___x_1280_, 3);
v_traceState_1285_ = lean_ctor_get(v___x_1280_, 4);
v_recordedDeps_1286_ = lean_ctor_get(v___x_1280_, 6);
v_messages_1287_ = lean_ctor_get(v___x_1280_, 7);
v_infoState_1288_ = lean_ctor_get(v___x_1280_, 8);
v_snapshotTasks_1289_ = lean_ctor_get(v___x_1280_, 9);
v_isSharedCheck_1316_ = !lean_is_exclusive(v___x_1280_);
if (v_isSharedCheck_1316_ == 0)
{
lean_object* v_unused_1317_; 
v_unused_1317_ = lean_ctor_get(v___x_1280_, 5);
lean_dec(v_unused_1317_);
v___x_1291_ = v___x_1280_;
v_isShared_1292_ = v_isSharedCheck_1316_;
goto v_resetjp_1290_;
}
else
{
lean_inc(v_snapshotTasks_1289_);
lean_inc(v_infoState_1288_);
lean_inc(v_messages_1287_);
lean_inc(v_recordedDeps_1286_);
lean_inc(v_traceState_1285_);
lean_inc(v_auxDeclNGen_1284_);
lean_inc(v_ngen_1283_);
lean_inc(v_nextMacroScope_1282_);
lean_inc(v_env_1281_);
lean_dec(v___x_1280_);
v___x_1291_ = lean_box(0);
v_isShared_1292_ = v_isSharedCheck_1316_;
goto v_resetjp_1290_;
}
v_resetjp_1290_:
{
lean_object* v___x_1293_; lean_object* v___x_1295_; 
v___x_1293_ = l_Lean_addProtected(v_env_1281_, v_name_1245_);
if (v_isShared_1292_ == 0)
{
lean_ctor_set(v___x_1291_, 5, v___x_1264_);
lean_ctor_set(v___x_1291_, 0, v___x_1293_);
v___x_1295_ = v___x_1291_;
goto v_reusejp_1294_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v___x_1293_);
lean_ctor_set(v_reuseFailAlloc_1315_, 1, v_nextMacroScope_1282_);
lean_ctor_set(v_reuseFailAlloc_1315_, 2, v_ngen_1283_);
lean_ctor_set(v_reuseFailAlloc_1315_, 3, v_auxDeclNGen_1284_);
lean_ctor_set(v_reuseFailAlloc_1315_, 4, v_traceState_1285_);
lean_ctor_set(v_reuseFailAlloc_1315_, 5, v___x_1264_);
lean_ctor_set(v_reuseFailAlloc_1315_, 6, v_recordedDeps_1286_);
lean_ctor_set(v_reuseFailAlloc_1315_, 7, v_messages_1287_);
lean_ctor_set(v_reuseFailAlloc_1315_, 8, v_infoState_1288_);
lean_ctor_set(v_reuseFailAlloc_1315_, 9, v_snapshotTasks_1289_);
v___x_1295_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1294_;
}
v_reusejp_1294_:
{
lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v_mctx_1298_; lean_object* v_zetaDeltaFVarIds_1299_; lean_object* v_postponed_1300_; lean_object* v_diag_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1313_; 
v___x_1296_ = lean_st_ref_put(v_a_1219_, v___x_1295_);
v___x_1297_ = lean_st_ref_take(v_a_1217_);
v_mctx_1298_ = lean_ctor_get(v___x_1297_, 0);
v_zetaDeltaFVarIds_1299_ = lean_ctor_get(v___x_1297_, 2);
v_postponed_1300_ = lean_ctor_get(v___x_1297_, 3);
v_diag_1301_ = lean_ctor_get(v___x_1297_, 4);
v_isSharedCheck_1313_ = !lean_is_exclusive(v___x_1297_);
if (v_isSharedCheck_1313_ == 0)
{
lean_object* v_unused_1314_; 
v_unused_1314_ = lean_ctor_get(v___x_1297_, 1);
lean_dec(v_unused_1314_);
v___x_1303_ = v___x_1297_;
v_isShared_1304_ = v_isSharedCheck_1313_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_diag_1301_);
lean_inc(v_postponed_1300_);
lean_inc(v_zetaDeltaFVarIds_1299_);
lean_inc(v_mctx_1298_);
lean_dec(v___x_1297_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1313_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
lean_object* v___x_1305_; lean_object* v___x_1307_; 
v___x_1305_ = lean_box(0);
if (v_isShared_1304_ == 0)
{
lean_ctor_set(v___x_1303_, 1, v___x_1276_);
v___x_1307_ = v___x_1303_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1312_; 
v_reuseFailAlloc_1312_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1312_, 0, v_mctx_1298_);
lean_ctor_set(v_reuseFailAlloc_1312_, 1, v___x_1276_);
lean_ctor_set(v_reuseFailAlloc_1312_, 2, v_zetaDeltaFVarIds_1299_);
lean_ctor_set(v_reuseFailAlloc_1312_, 3, v_postponed_1300_);
lean_ctor_set(v_reuseFailAlloc_1312_, 4, v_diag_1301_);
v___x_1307_ = v_reuseFailAlloc_1312_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
lean_object* v___x_1308_; lean_object* v___x_1310_; 
v___x_1308_ = lean_st_ref_put(v_a_1217_, v___x_1307_);
if (v_isShared_1249_ == 0)
{
lean_ctor_set(v___x_1248_, 0, v___x_1305_);
v___x_1310_ = v___x_1248_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1311_; 
v_reuseFailAlloc_1311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1311_, 0, v___x_1305_);
v___x_1310_ = v_reuseFailAlloc_1311_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
return v___x_1310_;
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
lean_dec(v_a_1240_);
return v___x_1243_;
}
}
}
else
{
lean_object* v_a_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1334_; 
lean_del_object(v___x_1226_);
v_a_1327_ = lean_ctor_get(v___x_1239_, 0);
v_isSharedCheck_1334_ = !lean_is_exclusive(v___x_1239_);
if (v_isSharedCheck_1334_ == 0)
{
v___x_1329_ = v___x_1239_;
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_a_1327_);
lean_dec(v___x_1239_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1332_; 
if (v_isShared_1330_ == 0)
{
v___x_1332_ = v___x_1329_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v_a_1327_);
v___x_1332_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
return v___x_1332_;
}
}
}
}
else
{
lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
lean_dec(v___x_1234_);
lean_dec_ref(v_type_1232_);
lean_dec(v_levelParams_1231_);
lean_dec(v_numMinors_1230_);
lean_dec(v_numMotives_1229_);
lean_del_object(v___x_1226_);
lean_dec(v_belowName_1215_);
lean_dec(v_nParams_1214_);
v___x_1335_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1);
v___x_1336_ = l_Lean_MessageData_ofName(v_recName_1213_);
v___x_1337_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1335_);
lean_ctor_set(v___x_1337_, 1, v___x_1336_);
v___x_1338_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3);
v___x_1339_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1337_);
lean_ctor_set(v___x_1339_, 1, v___x_1338_);
v___x_1340_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_1339_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_);
return v___x_1340_;
}
}
}
else
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
lean_dec(v_a_1223_);
lean_dec(v_belowName_1215_);
lean_dec(v_nParams_1214_);
v___x_1342_ = l_Lean_MessageData_ofName(v_recName_1213_);
v___x_1343_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__5, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__5_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__5);
v___x_1344_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1344_, 0, v___x_1342_);
lean_ctor_set(v___x_1344_, 1, v___x_1343_);
v___x_1345_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_1344_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_);
return v___x_1345_;
}
}
else
{
lean_object* v_a_1346_; lean_object* v___x_1348_; uint8_t v_isShared_1349_; uint8_t v_isSharedCheck_1353_; 
lean_dec(v_belowName_1215_);
lean_dec(v_nParams_1214_);
lean_dec(v_recName_1213_);
v_a_1346_ = lean_ctor_get(v___x_1222_, 0);
v_isSharedCheck_1353_ = !lean_is_exclusive(v___x_1222_);
if (v_isSharedCheck_1353_ == 0)
{
v___x_1348_ = v___x_1222_;
v_isShared_1349_ = v_isSharedCheck_1353_;
goto v_resetjp_1347_;
}
else
{
lean_inc(v_a_1346_);
lean_dec(v___x_1222_);
v___x_1348_ = lean_box(0);
v_isShared_1349_ = v_isSharedCheck_1353_;
goto v_resetjp_1347_;
}
v_resetjp_1347_:
{
lean_object* v___x_1351_; 
if (v_isShared_1349_ == 0)
{
v___x_1351_ = v___x_1348_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1352_; 
v_reuseFailAlloc_1352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1352_, 0, v_a_1346_);
v___x_1351_ = v_reuseFailAlloc_1352_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
return v___x_1351_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___boxed(lean_object* v_recName_1354_, lean_object* v_nParams_1355_, lean_object* v_belowName_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_){
_start:
{
lean_object* v_res_1362_; 
v_res_1362_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v_recName_1354_, v_nParams_1355_, v_belowName_1356_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_);
lean_dec(v_a_1360_);
lean_dec_ref(v_a_1359_);
lean_dec(v_a_1358_);
lean_dec_ref(v_a_1357_);
return v_res_1362_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6(lean_object* v_00_u03b1_1363_, lean_object* v_msg_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v___x_1370_; 
v___x_1370_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v_msg_1364_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_);
return v___x_1370_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___boxed(lean_object* v_00_u03b1_1371_, lean_object* v_msg_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_){
_start:
{
lean_object* v_res_1378_; 
v_res_1378_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6(v_00_u03b1_1371_, v_msg_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_);
lean_dec(v___y_1376_);
lean_dec_ref(v___y_1375_);
lean_dec(v___y_1374_);
lean_dec_ref(v___y_1373_);
return v_res_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8_spec__11(lean_object* v_00_u03b2_1379_){
_start:
{
lean_object* v___x_1380_; 
v___x_1380_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2);
return v___x_1380_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8___redArg(){
_start:
{
lean_object* v___x_1382_; 
v___x_1382_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2);
return v___x_1382_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8___redArg___boxed(lean_object* v___dummy_1383_){
_start:
{
lean_object* v_res_1384_; 
v_res_1384_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8___redArg();
return v_res_1384_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__8(lean_object* v_00_u03b2_1385_){
_start:
{
lean_object* v___x_1386_; 
v___x_1386_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0(lean_object* v_00_u03b1_1387_, lean_object* v_constName_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_){
_start:
{
lean_object* v___x_1394_; 
v___x_1394_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___redArg(v_constName_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1395_, lean_object* v_constName_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_){
_start:
{
lean_object* v_res_1402_; 
v_res_1402_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0(v_00_u03b1_1395_, v_constName_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
return v_res_1402_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9(lean_object* v_declName_1403_, uint8_t v_s_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_){
_start:
{
lean_object* v___x_1410_; 
v___x_1410_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg(v_declName_1403_, v_s_1404_, v___y_1406_, v___y_1408_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___boxed(lean_object* v_declName_1411_, lean_object* v_s_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
uint8_t v_s_boxed_1418_; lean_object* v_res_1419_; 
v_s_boxed_1418_ = lean_unbox(v_s_1412_);
v_res_1419_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9(v_declName_1411_, v_s_boxed_1418_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
return v_res_1419_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_1420_, lean_object* v_ref_1421_, lean_object* v_constName_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_){
_start:
{
lean_object* v___x_1428_; 
v___x_1428_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___redArg(v_ref_1421_, v_constName_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_);
return v___x_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_1429_, lean_object* v_ref_1430_, lean_object* v_constName_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_){
_start:
{
lean_object* v_res_1437_; 
v_res_1437_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4(v_00_u03b1_1429_, v_ref_1430_, v_constName_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_);
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v_ref_1430_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13(lean_object* v_00_u03b1_1438_, lean_object* v_ref_1439_, lean_object* v_msg_1440_, lean_object* v_declHint_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_){
_start:
{
lean_object* v___x_1447_; 
v___x_1447_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___redArg(v_ref_1439_, v_msg_1440_, v_declHint_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_);
return v___x_1447_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13___boxed(lean_object* v_00_u03b1_1448_, lean_object* v_ref_1449_, lean_object* v_msg_1450_, lean_object* v_declHint_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_){
_start:
{
lean_object* v_res_1457_; 
v_res_1457_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13(v_00_u03b1_1448_, v_ref_1449_, v_msg_1450_, v_declHint_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
lean_dec(v___y_1455_);
lean_dec_ref(v___y_1454_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
lean_dec(v_ref_1449_);
return v_res_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16(lean_object* v_msg_1458_, lean_object* v_declHint_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_){
_start:
{
lean_object* v___x_1465_; 
v___x_1465_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___redArg(v_msg_1458_, v_declHint_1459_, v___y_1463_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16___boxed(lean_object* v_msg_1466_, lean_object* v_declHint_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_){
_start:
{
lean_object* v_res_1473_; 
v_res_1473_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__15_spec__16(v_msg_1466_, v_declHint_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
lean_dec(v___y_1471_);
lean_dec_ref(v___y_1470_);
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16(lean_object* v_00_u03b1_1474_, lean_object* v_ref_1475_, lean_object* v_msg_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_){
_start:
{
lean_object* v___x_1482_; 
v___x_1482_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___redArg(v_ref_1475_, v_msg_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16___boxed(lean_object* v_00_u03b1_1483_, lean_object* v_ref_1484_, lean_object* v_msg_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_){
_start:
{
lean_object* v_res_1491_; 
v_res_1491_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0_spec__0_spec__4_spec__13_spec__16(v_00_u03b1_1483_, v_ref_1484_, v_msg_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_);
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1488_);
lean_dec(v___y_1487_);
lean_dec_ref(v___y_1486_);
lean_dec(v_ref_1484_);
return v_res_1491_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; 
v___x_1492_ = lean_unsigned_to_nat(32u);
v___x_1493_ = lean_mk_empty_array_with_capacity(v___x_1492_);
v___x_1494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1494_, 0, v___x_1493_);
return v___x_1494_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1(void){
_start:
{
size_t v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1495_ = ((size_t)5ULL);
v___x_1496_ = lean_unsigned_to_nat(0u);
v___x_1497_ = lean_unsigned_to_nat(32u);
v___x_1498_ = lean_mk_empty_array_with_capacity(v___x_1497_);
v___x_1499_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__0);
v___x_1500_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1500_, 0, v___x_1499_);
lean_ctor_set(v___x_1500_, 1, v___x_1498_);
lean_ctor_set(v___x_1500_, 2, v___x_1496_);
lean_ctor_set(v___x_1500_, 3, v___x_1496_);
lean_ctor_set_usize(v___x_1500_, 4, v___x_1495_);
return v___x_1500_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(lean_object* v___y_1501_){
_start:
{
lean_object* v___x_1503_; lean_object* v_traceState_1504_; lean_object* v_traces_1505_; lean_object* v___x_1506_; lean_object* v_traceState_1507_; lean_object* v_env_1508_; lean_object* v_nextMacroScope_1509_; lean_object* v_ngen_1510_; lean_object* v_auxDeclNGen_1511_; lean_object* v_cache_1512_; lean_object* v_recordedDeps_1513_; lean_object* v_messages_1514_; lean_object* v_infoState_1515_; lean_object* v_snapshotTasks_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1535_; 
v___x_1503_ = lean_st_ref_get(v___y_1501_);
v_traceState_1504_ = lean_ctor_get(v___x_1503_, 4);
lean_inc_ref(v_traceState_1504_);
lean_dec(v___x_1503_);
v_traces_1505_ = lean_ctor_get(v_traceState_1504_, 0);
lean_inc_ref(v_traces_1505_);
lean_dec_ref(v_traceState_1504_);
v___x_1506_ = lean_st_ref_take(v___y_1501_);
v_traceState_1507_ = lean_ctor_get(v___x_1506_, 4);
v_env_1508_ = lean_ctor_get(v___x_1506_, 0);
v_nextMacroScope_1509_ = lean_ctor_get(v___x_1506_, 1);
v_ngen_1510_ = lean_ctor_get(v___x_1506_, 2);
v_auxDeclNGen_1511_ = lean_ctor_get(v___x_1506_, 3);
v_cache_1512_ = lean_ctor_get(v___x_1506_, 5);
v_recordedDeps_1513_ = lean_ctor_get(v___x_1506_, 6);
v_messages_1514_ = lean_ctor_get(v___x_1506_, 7);
v_infoState_1515_ = lean_ctor_get(v___x_1506_, 8);
v_snapshotTasks_1516_ = lean_ctor_get(v___x_1506_, 9);
v_isSharedCheck_1535_ = !lean_is_exclusive(v___x_1506_);
if (v_isSharedCheck_1535_ == 0)
{
v___x_1518_ = v___x_1506_;
v_isShared_1519_ = v_isSharedCheck_1535_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_snapshotTasks_1516_);
lean_inc(v_infoState_1515_);
lean_inc(v_messages_1514_);
lean_inc(v_recordedDeps_1513_);
lean_inc(v_cache_1512_);
lean_inc(v_traceState_1507_);
lean_inc(v_auxDeclNGen_1511_);
lean_inc(v_ngen_1510_);
lean_inc(v_nextMacroScope_1509_);
lean_inc(v_env_1508_);
lean_dec(v___x_1506_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1535_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
uint64_t v_tid_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1533_; 
v_tid_1520_ = lean_ctor_get_uint64(v_traceState_1507_, sizeof(void*)*1);
v_isSharedCheck_1533_ = !lean_is_exclusive(v_traceState_1507_);
if (v_isSharedCheck_1533_ == 0)
{
lean_object* v_unused_1534_; 
v_unused_1534_ = lean_ctor_get(v_traceState_1507_, 0);
lean_dec(v_unused_1534_);
v___x_1522_ = v_traceState_1507_;
v_isShared_1523_ = v_isSharedCheck_1533_;
goto v_resetjp_1521_;
}
else
{
lean_dec(v_traceState_1507_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1533_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
lean_object* v___x_1524_; lean_object* v___x_1526_; 
v___x_1524_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___closed__1);
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 0, v___x_1524_);
v___x_1526_ = v___x_1522_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1532_; 
v_reuseFailAlloc_1532_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1532_, 0, v___x_1524_);
lean_ctor_set_uint64(v_reuseFailAlloc_1532_, sizeof(void*)*1, v_tid_1520_);
v___x_1526_ = v_reuseFailAlloc_1532_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
lean_object* v___x_1528_; 
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 4, v___x_1526_);
v___x_1528_ = v___x_1518_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1531_; 
v_reuseFailAlloc_1531_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1531_, 0, v_env_1508_);
lean_ctor_set(v_reuseFailAlloc_1531_, 1, v_nextMacroScope_1509_);
lean_ctor_set(v_reuseFailAlloc_1531_, 2, v_ngen_1510_);
lean_ctor_set(v_reuseFailAlloc_1531_, 3, v_auxDeclNGen_1511_);
lean_ctor_set(v_reuseFailAlloc_1531_, 4, v___x_1526_);
lean_ctor_set(v_reuseFailAlloc_1531_, 5, v_cache_1512_);
lean_ctor_set(v_reuseFailAlloc_1531_, 6, v_recordedDeps_1513_);
lean_ctor_set(v_reuseFailAlloc_1531_, 7, v_messages_1514_);
lean_ctor_set(v_reuseFailAlloc_1531_, 8, v_infoState_1515_);
lean_ctor_set(v_reuseFailAlloc_1531_, 9, v_snapshotTasks_1516_);
v___x_1528_ = v_reuseFailAlloc_1531_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
lean_object* v___x_1529_; lean_object* v___x_1530_; 
v___x_1529_ = lean_st_ref_put(v___y_1501_, v___x_1528_);
v___x_1530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1530_, 0, v_traces_1505_);
return v___x_1530_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg___boxed(lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v_res_1538_; 
v_res_1538_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(v___y_1536_);
lean_dec(v___y_1536_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2(lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_){
_start:
{
lean_object* v___x_1544_; 
v___x_1544_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(v___y_1542_);
return v___x_1544_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___boxed(lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
lean_object* v_res_1550_; 
v_res_1550_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2(v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_);
lean_dec(v___y_1548_);
lean_dec_ref(v___y_1547_);
lean_dec(v___y_1546_);
lean_dec_ref(v___y_1545_);
return v_res_1550_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_mkBelow_spec__3(lean_object* v_opts_1551_, lean_object* v_opt_1552_){
_start:
{
lean_object* v_name_1553_; lean_object* v_defValue_1554_; lean_object* v_map_1555_; lean_object* v___x_1556_; 
v_name_1553_ = lean_ctor_get(v_opt_1552_, 0);
v_defValue_1554_ = lean_ctor_get(v_opt_1552_, 1);
v_map_1555_ = lean_ctor_get(v_opts_1551_, 0);
v___x_1556_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1555_, v_name_1553_);
if (!lean_is_scalar(v___x_1556_))
{
lean_object* v_val_1558_; 
v_val_1558_ = lean_ctor_get(v___x_1556_, 0);
lean_inc(v_val_1558_);
lean_dec_ref_known(v___x_1556_, 1);
if (lean_obj_tag(v_val_1558_) == 1)
{
uint8_t v_v_1559_; 
v_v_1559_ = lean_ctor_get_uint8(v_val_1558_, 0);
lean_dec_ref_known(v_val_1558_, 0);
return v_v_1559_;
}
else
{
uint8_t v___x_1560_; 
lean_dec(v_val_1558_);
v___x_1560_ = lean_unbox(v_defValue_1554_);
return v___x_1560_;
}
}
else
{
uint8_t v___x_1557_; 
v___x_1557_ = lean_unbox(v_defValue_1554_);
return v___x_1557_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_mkBelow_spec__3___boxed(lean_object* v_opts_1561_, lean_object* v_opt_1562_){
_start:
{
uint8_t v_res_1563_; lean_object* v_r_1564_; 
v_res_1563_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_opts_1561_, v_opt_1562_);
lean_dec_ref(v_opt_1562_);
lean_dec_ref(v_opts_1561_);
v_r_1564_ = lean_box(v_res_1563_);
return v_r_1564_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkBelow___lam__0(lean_object* v_indName_1565_, lean_object* v_x_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_){
_start:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___x_1572_ = l_Lean_MessageData_ofName(v_indName_1565_);
v___x_1573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1573_, 0, v___x_1572_);
return v___x_1573_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkBelow___lam__0___boxed(lean_object* v_indName_1574_, lean_object* v_x_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_){
_start:
{
lean_object* v_res_1581_; 
v_res_1581_ = l_Lean_mkBelow___lam__0(v_indName_1574_, v_x_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
lean_dec_ref(v___y_1576_);
lean_dec_ref(v_x_1575_);
return v_res_1581_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(lean_object* v_upperBound_1582_, lean_object* v___x_1583_, lean_object* v___x_1584_, lean_object* v___x_1585_, lean_object* v_a_1586_, lean_object* v_b_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
uint8_t v___x_1593_; 
v___x_1593_ = lean_nat_dec_lt(v_a_1586_, v_upperBound_1582_);
if (v___x_1593_ == 0)
{
lean_object* v___x_1594_; 
lean_dec(v_a_1586_);
lean_dec(v___x_1585_);
lean_dec(v___x_1584_);
lean_dec(v___x_1583_);
v___x_1594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1594_, 0, v_b_1587_);
return v___x_1594_;
}
else
{
lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; 
v___x_1595_ = lean_box(0);
v___x_1596_ = lean_unsigned_to_nat(1u);
v___x_1597_ = lean_nat_add(v_a_1586_, v___x_1596_);
lean_dec(v_a_1586_);
lean_inc_n(v___x_1597_, 2);
lean_inc(v___x_1583_);
v___x_1598_ = lean_name_append_index_after(v___x_1583_, v___x_1597_);
lean_inc(v___x_1584_);
v___x_1599_ = lean_name_append_index_after(v___x_1584_, v___x_1597_);
lean_inc(v___x_1585_);
v___x_1600_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v___x_1598_, v___x_1585_, v___x_1599_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
if (lean_ptr_tag(v___x_1600_) == 0)
{
lean_dec_ref_known(v___x_1600_, 1);
v_a_1586_ = v___x_1597_;
v_b_1587_ = v___x_1595_;
goto _start;
}
else
{
lean_dec(v___x_1597_);
lean_dec(v___x_1585_);
lean_dec(v___x_1584_);
lean_dec(v___x_1583_);
return v___x_1600_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg___boxed(lean_object* v_upperBound_1602_, lean_object* v___x_1603_, lean_object* v___x_1604_, lean_object* v___x_1605_, lean_object* v_a_1606_, lean_object* v_b_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_){
_start:
{
lean_object* v_res_1613_; 
v_res_1613_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_upperBound_1602_, v___x_1603_, v___x_1604_, v___x_1605_, v_a_1606_, v_b_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v_upperBound_1602_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7(lean_object* v_opts_1614_, lean_object* v_opt_1615_){
_start:
{
lean_object* v_name_1616_; lean_object* v_defValue_1617_; lean_object* v_map_1618_; lean_object* v___x_1619_; 
v_name_1616_ = lean_ctor_get(v_opt_1615_, 0);
v_defValue_1617_ = lean_ctor_get(v_opt_1615_, 1);
v_map_1618_ = lean_ctor_get(v_opts_1614_, 0);
v___x_1619_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1618_, v_name_1616_);
if (!lean_is_scalar(v___x_1619_))
{
lean_object* v_val_1620_; 
v_val_1620_ = lean_ctor_get(v___x_1619_, 0);
lean_inc(v_val_1620_);
lean_dec_ref_known(v___x_1619_, 1);
if (lean_obj_tag(v_val_1620_) == 3)
{
lean_object* v_v_1621_; 
v_v_1621_ = lean_ctor_get(v_val_1620_, 0);
lean_inc(v_v_1621_);
lean_dec_ref_known(v_val_1620_, 1);
return v_v_1621_;
}
else
{
lean_dec(v_val_1620_);
lean_inc(v_defValue_1617_);
return v_defValue_1617_;
}
}
else
{
lean_inc(v_defValue_1617_);
return v_defValue_1617_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7___boxed(lean_object* v_opts_1622_, lean_object* v_opt_1623_){
_start:
{
lean_object* v_res_1624_; 
v_res_1624_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7(v_opts_1622_, v_opt_1623_);
lean_dec_ref(v_opt_1623_);
lean_dec_ref(v_opts_1622_);
return v_res_1624_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5(size_t v_sz_1625_, size_t v_i_1626_, lean_object* v_bs_1627_){
_start:
{
uint8_t v___x_1628_; 
v___x_1628_ = lean_usize_dec_lt(v_i_1626_, v_sz_1625_);
if (v___x_1628_ == 0)
{
return v_bs_1627_;
}
else
{
lean_object* v_v_1629_; lean_object* v_msg_1630_; lean_object* v___x_1631_; lean_object* v_bs_x27_1632_; size_t v___x_1633_; size_t v___x_1634_; lean_object* v___x_1635_; 
v_v_1629_ = lean_array_uget_borrowed(v_bs_1627_, v_i_1626_);
v_msg_1630_ = lean_ctor_get(v_v_1629_, 1);
lean_inc_ref(v_msg_1630_);
v___x_1631_ = lean_unsigned_to_nat(0u);
v_bs_x27_1632_ = lean_array_uset(v_bs_1627_, v_i_1626_, v___x_1631_);
v___x_1633_ = ((size_t)1ULL);
v___x_1634_ = lean_usize_add(v_i_1626_, v___x_1633_);
v___x_1635_ = lean_array_uset(v_bs_x27_1632_, v_i_1626_, v_msg_1630_);
v_i_1626_ = v___x_1634_;
v_bs_1627_ = v___x_1635_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5___boxed(lean_object* v_sz_1637_, lean_object* v_i_1638_, lean_object* v_bs_1639_){
_start:
{
size_t v_sz_boxed_1640_; size_t v_i_boxed_1641_; lean_object* v_res_1642_; 
v_sz_boxed_1640_ = lean_unbox_usize(v_sz_1637_);
lean_dec(v_sz_1637_);
v_i_boxed_1641_ = lean_unbox_usize(v_i_1638_);
lean_dec(v_i_1638_);
v_res_1642_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5(v_sz_boxed_1640_, v_i_boxed_1641_, v_bs_1639_);
return v_res_1642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4(lean_object* v_oldTraces_1643_, lean_object* v_data_1644_, lean_object* v_ref_1645_, lean_object* v_msg_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_){
_start:
{
lean_object* v_toCold_1652_; lean_object* v_currRecDepth_1653_; lean_object* v_ref_1654_; uint16_t v_optionFlags_1655_; uint8_t v_suppressElabErrors_1656_; uint8_t v_checkDeprecated_1657_; uint8_t v_isRecordingDeps_1658_; lean_object* v_ref_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v_traceState_1662_; lean_object* v_traces_1663_; lean_object* v___x_1664_; size_t v_sz_1665_; size_t v___x_1666_; lean_object* v___x_1667_; lean_object* v_msg_1668_; lean_object* v___x_1669_; lean_object* v_a_1670_; lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1708_; 
v_toCold_1652_ = lean_ctor_get(v___y_1649_, 0);
v_currRecDepth_1653_ = lean_ctor_get(v___y_1649_, 1);
v_ref_1654_ = lean_ctor_get(v___y_1649_, 2);
v_optionFlags_1655_ = lean_ctor_get_uint16(v___y_1649_, sizeof(void*)*3);
v_suppressElabErrors_1656_ = lean_ctor_get_uint8(v___y_1649_, sizeof(void*)*3 + 2);
v_checkDeprecated_1657_ = lean_ctor_get_uint8(v___y_1649_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1658_ = lean_ctor_get_uint8(v___y_1649_, sizeof(void*)*3 + 4);
v_ref_1659_ = l_Lean_replaceRef(v_ref_1645_, v_ref_1654_);
lean_inc(v_currRecDepth_1653_);
lean_inc_ref(v_toCold_1652_);
v___x_1660_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1660_, 0, v_toCold_1652_);
lean_ctor_set(v___x_1660_, 1, v_currRecDepth_1653_);
lean_ctor_set(v___x_1660_, 2, v_ref_1659_);
lean_ctor_set_uint16(v___x_1660_, sizeof(void*)*3, v_optionFlags_1655_);
lean_ctor_set_uint8(v___x_1660_, sizeof(void*)*3 + 2, v_suppressElabErrors_1656_);
lean_ctor_set_uint8(v___x_1660_, sizeof(void*)*3 + 3, v_checkDeprecated_1657_);
lean_ctor_set_uint8(v___x_1660_, sizeof(void*)*3 + 4, v_isRecordingDeps_1658_);
v___x_1661_ = lean_st_ref_get(v___y_1650_);
v_traceState_1662_ = lean_ctor_get(v___x_1661_, 4);
lean_inc_ref(v_traceState_1662_);
lean_dec(v___x_1661_);
v_traces_1663_ = lean_ctor_get(v_traceState_1662_, 0);
lean_inc_ref(v_traces_1663_);
lean_dec_ref(v_traceState_1662_);
v___x_1664_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1663_);
lean_dec_ref(v_traces_1663_);
v_sz_1665_ = lean_array_size(v___x_1664_);
v___x_1666_ = ((size_t)0ULL);
v___x_1667_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4_spec__5(v_sz_1665_, v___x_1666_, v___x_1664_);
v_msg_1668_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1668_, 0, v_data_1644_);
lean_ctor_set(v_msg_1668_, 1, v_msg_1646_);
lean_ctor_set(v_msg_1668_, 2, v___x_1667_);
v___x_1669_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6_spec__7(v_msg_1668_, v___y_1647_, v___y_1648_, v___x_1660_, v___y_1650_);
lean_dec_ref_known(v___x_1660_, 3);
v_a_1670_ = lean_ctor_get(v___x_1669_, 0);
v_isSharedCheck_1708_ = !lean_is_exclusive(v___x_1669_);
if (v_isSharedCheck_1708_ == 0)
{
v___x_1672_ = v___x_1669_;
v_isShared_1673_ = v_isSharedCheck_1708_;
goto v_resetjp_1671_;
}
else
{
lean_inc(v_a_1670_);
lean_dec(v___x_1669_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1708_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
lean_object* v___x_1674_; lean_object* v_traceState_1675_; lean_object* v_env_1676_; lean_object* v_nextMacroScope_1677_; lean_object* v_ngen_1678_; lean_object* v_auxDeclNGen_1679_; lean_object* v_cache_1680_; lean_object* v_recordedDeps_1681_; lean_object* v_messages_1682_; lean_object* v_infoState_1683_; lean_object* v_snapshotTasks_1684_; lean_object* v___x_1686_; uint8_t v_isShared_1687_; uint8_t v_isSharedCheck_1707_; 
v___x_1674_ = lean_st_ref_take(v___y_1650_);
v_traceState_1675_ = lean_ctor_get(v___x_1674_, 4);
v_env_1676_ = lean_ctor_get(v___x_1674_, 0);
v_nextMacroScope_1677_ = lean_ctor_get(v___x_1674_, 1);
v_ngen_1678_ = lean_ctor_get(v___x_1674_, 2);
v_auxDeclNGen_1679_ = lean_ctor_get(v___x_1674_, 3);
v_cache_1680_ = lean_ctor_get(v___x_1674_, 5);
v_recordedDeps_1681_ = lean_ctor_get(v___x_1674_, 6);
v_messages_1682_ = lean_ctor_get(v___x_1674_, 7);
v_infoState_1683_ = lean_ctor_get(v___x_1674_, 8);
v_snapshotTasks_1684_ = lean_ctor_get(v___x_1674_, 9);
v_isSharedCheck_1707_ = !lean_is_exclusive(v___x_1674_);
if (v_isSharedCheck_1707_ == 0)
{
v___x_1686_ = v___x_1674_;
v_isShared_1687_ = v_isSharedCheck_1707_;
goto v_resetjp_1685_;
}
else
{
lean_inc(v_snapshotTasks_1684_);
lean_inc(v_infoState_1683_);
lean_inc(v_messages_1682_);
lean_inc(v_recordedDeps_1681_);
lean_inc(v_cache_1680_);
lean_inc(v_traceState_1675_);
lean_inc(v_auxDeclNGen_1679_);
lean_inc(v_ngen_1678_);
lean_inc(v_nextMacroScope_1677_);
lean_inc(v_env_1676_);
lean_dec(v___x_1674_);
v___x_1686_ = lean_box(0);
v_isShared_1687_ = v_isSharedCheck_1707_;
goto v_resetjp_1685_;
}
v_resetjp_1685_:
{
uint64_t v_tid_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1705_; 
v_tid_1688_ = lean_ctor_get_uint64(v_traceState_1675_, sizeof(void*)*1);
v_isSharedCheck_1705_ = !lean_is_exclusive(v_traceState_1675_);
if (v_isSharedCheck_1705_ == 0)
{
lean_object* v_unused_1706_; 
v_unused_1706_ = lean_ctor_get(v_traceState_1675_, 0);
lean_dec(v_unused_1706_);
v___x_1690_ = v_traceState_1675_;
v_isShared_1691_ = v_isSharedCheck_1705_;
goto v_resetjp_1689_;
}
else
{
lean_dec(v_traceState_1675_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1705_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1696_; 
v___x_1692_ = lean_box(0);
v___x_1693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1693_, 0, v_ref_1645_);
lean_ctor_set(v___x_1693_, 1, v_a_1670_);
v___x_1694_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1643_, v___x_1693_);
if (v_isShared_1691_ == 0)
{
lean_ctor_set(v___x_1690_, 0, v___x_1694_);
v___x_1696_ = v___x_1690_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v___x_1694_);
lean_ctor_set_uint64(v_reuseFailAlloc_1704_, sizeof(void*)*1, v_tid_1688_);
v___x_1696_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
lean_object* v___x_1698_; 
if (v_isShared_1687_ == 0)
{
lean_ctor_set(v___x_1686_, 4, v___x_1696_);
v___x_1698_ = v___x_1686_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v_env_1676_);
lean_ctor_set(v_reuseFailAlloc_1703_, 1, v_nextMacroScope_1677_);
lean_ctor_set(v_reuseFailAlloc_1703_, 2, v_ngen_1678_);
lean_ctor_set(v_reuseFailAlloc_1703_, 3, v_auxDeclNGen_1679_);
lean_ctor_set(v_reuseFailAlloc_1703_, 4, v___x_1696_);
lean_ctor_set(v_reuseFailAlloc_1703_, 5, v_cache_1680_);
lean_ctor_set(v_reuseFailAlloc_1703_, 6, v_recordedDeps_1681_);
lean_ctor_set(v_reuseFailAlloc_1703_, 7, v_messages_1682_);
lean_ctor_set(v_reuseFailAlloc_1703_, 8, v_infoState_1683_);
lean_ctor_set(v_reuseFailAlloc_1703_, 9, v_snapshotTasks_1684_);
v___x_1698_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
lean_object* v___x_1699_; lean_object* v___x_1701_; 
v___x_1699_ = lean_st_ref_put(v___y_1650_, v___x_1698_);
if (v_isShared_1673_ == 0)
{
lean_ctor_set(v___x_1672_, 0, v___x_1692_);
v___x_1701_ = v___x_1672_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v___x_1692_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4___boxed(lean_object* v_oldTraces_1709_, lean_object* v_data_1710_, lean_object* v_ref_1711_, lean_object* v_msg_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_){
_start:
{
lean_object* v_res_1718_; 
v_res_1718_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4(v_oldTraces_1709_, v_data_1710_, v_ref_1711_, v_msg_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_);
lean_dec(v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(lean_object* v_x_1719_){
_start:
{
if (lean_ptr_tag(v_x_1719_) == 0)
{
lean_object* v_a_1721_; lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1728_; 
v_a_1721_ = lean_ctor_get(v_x_1719_, 0);
v_isSharedCheck_1728_ = !lean_is_exclusive(v_x_1719_);
if (v_isSharedCheck_1728_ == 0)
{
v___x_1723_ = v_x_1719_;
v_isShared_1724_ = v_isSharedCheck_1728_;
goto v_resetjp_1722_;
}
else
{
lean_inc(v_a_1721_);
lean_dec(v_x_1719_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1728_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
lean_object* v___x_1726_; 
if (v_isShared_1724_ == 0)
{
lean_ctor_set_tag(v___x_1723_, 1);
v___x_1726_ = v___x_1723_;
goto v_reusejp_1725_;
}
else
{
lean_object* v_reuseFailAlloc_1727_; 
v_reuseFailAlloc_1727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1727_, 0, v_a_1721_);
v___x_1726_ = v_reuseFailAlloc_1727_;
goto v_reusejp_1725_;
}
v_reusejp_1725_:
{
return v___x_1726_;
}
}
}
else
{
lean_object* v_a_1729_; lean_object* v___x_1731_; uint8_t v_isShared_1732_; uint8_t v_isSharedCheck_1736_; 
v_a_1729_ = lean_ctor_get(v_x_1719_, 0);
v_isSharedCheck_1736_ = !lean_is_exclusive(v_x_1719_);
if (v_isSharedCheck_1736_ == 0)
{
v___x_1731_ = v_x_1719_;
v_isShared_1732_ = v_isSharedCheck_1736_;
goto v_resetjp_1730_;
}
else
{
lean_inc(v_a_1729_);
lean_dec(v_x_1719_);
v___x_1731_ = lean_box(0);
v_isShared_1732_ = v_isSharedCheck_1736_;
goto v_resetjp_1730_;
}
v_resetjp_1730_:
{
lean_object* v___x_1734_; 
if (v_isShared_1732_ == 0)
{
lean_ctor_set_tag(v___x_1731_, 0);
v___x_1734_ = v___x_1731_;
goto v_reusejp_1733_;
}
else
{
lean_object* v_reuseFailAlloc_1735_; 
v_reuseFailAlloc_1735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1735_, 0, v_a_1729_);
v___x_1734_ = v_reuseFailAlloc_1735_;
goto v_reusejp_1733_;
}
v_reusejp_1733_:
{
return v___x_1734_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg___boxed(lean_object* v_x_1737_, lean_object* v___y_1738_){
_start:
{
lean_object* v_res_1739_; 
v_res_1739_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(v_x_1737_);
return v_res_1739_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6(lean_object* v_e_1740_){
_start:
{
if (lean_ptr_tag(v_e_1740_) == 0)
{
uint8_t v___x_1741_; 
v___x_1741_ = 2;
return v___x_1741_;
}
else
{
uint8_t v___x_1742_; 
v___x_1742_ = 0;
return v___x_1742_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6___boxed(lean_object* v_e_1743_){
_start:
{
uint8_t v_res_1744_; lean_object* v_r_1745_; 
v_res_1744_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6(v_e_1743_);
lean_dec_ref(v_e_1743_);
v_r_1745_ = lean_box(v_res_1744_);
return v_r_1745_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1747_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__0));
v___x_1748_ = l_Lean_stringToMessageData(v___x_1747_);
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(lean_object* v_cls_1749_, uint8_t v_collapsed_1750_, lean_object* v_tag_1751_, lean_object* v_opts_1752_, uint8_t v_clsEnabled_1753_, lean_object* v_oldTraces_1754_, lean_object* v_msg_1755_, lean_object* v_resStartStop_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_){
_start:
{
lean_object* v_fst_1762_; lean_object* v_snd_1763_; lean_object* v___y_1765_; lean_object* v___y_1766_; lean_object* v_data_1767_; lean_object* v_fst_1770_; lean_object* v_snd_1771_; lean_object* v___x_1772_; uint8_t v___x_1773_; lean_object* v___y_1775_; lean_object* v_a_1776_; uint8_t v___y_1791_; double v___y_1823_; 
v_fst_1762_ = lean_ctor_get(v_resStartStop_1756_, 0);
lean_inc(v_fst_1762_);
v_snd_1763_ = lean_ctor_get(v_resStartStop_1756_, 1);
lean_inc(v_snd_1763_);
lean_dec_ref(v_resStartStop_1756_);
v_fst_1770_ = lean_ctor_get(v_snd_1763_, 0);
lean_inc(v_fst_1770_);
v_snd_1771_ = lean_ctor_get(v_snd_1763_, 1);
lean_inc(v_snd_1771_);
lean_dec(v_snd_1763_);
v___x_1772_ = l_Lean_trace_profiler;
v___x_1773_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_opts_1752_, v___x_1772_);
if (v___x_1773_ == 0)
{
v___y_1791_ = v___x_1773_;
goto v___jp_1790_;
}
else
{
lean_object* v___x_1828_; uint8_t v___x_1829_; 
v___x_1828_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1829_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_opts_1752_, v___x_1828_);
if (v___x_1829_ == 0)
{
lean_object* v___x_1830_; lean_object* v___x_1831_; double v___x_1832_; double v___x_1833_; double v___x_1834_; 
v___x_1830_ = l_Lean_trace_profiler_threshold;
v___x_1831_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7(v_opts_1752_, v___x_1830_);
v___x_1832_ = lean_float_of_nat(v___x_1831_);
lean_dec(v___x_1831_);
v___x_1833_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1834_ = lean_float_div(v___x_1832_, v___x_1833_);
v___y_1823_ = v___x_1834_;
goto v___jp_1822_;
}
else
{
lean_object* v___x_1835_; lean_object* v___x_1836_; double v___x_1837_; 
v___x_1835_ = l_Lean_trace_profiler_threshold;
v___x_1836_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__7(v_opts_1752_, v___x_1835_);
v___x_1837_ = lean_float_of_nat(v___x_1836_);
lean_dec(v___x_1836_);
v___y_1823_ = v___x_1837_;
goto v___jp_1822_;
}
}
v___jp_1764_:
{
lean_object* v___x_1768_; 
lean_inc(v___y_1766_);
v___x_1768_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__4(v_oldTraces_1754_, v_data_1767_, v___y_1766_, v___y_1765_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_);
if (lean_ptr_tag(v___x_1768_) == 0)
{
lean_object* v___x_1769_; 
lean_dec_ref_known(v___x_1768_, 1);
v___x_1769_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(v_fst_1762_);
return v___x_1769_;
}
else
{
lean_dec(v_fst_1762_);
return v___x_1768_;
}
}
v___jp_1774_:
{
uint8_t v_result_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; double v___x_1780_; lean_object* v_data_1781_; 
v_result_1777_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__6(v_fst_1762_);
v___x_1778_ = lean_box(v_result_1777_);
v___x_1779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1779_, 0, v___x_1778_);
v___x_1780_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1751_);
lean_inc_ref(v___x_1779_);
lean_inc(v_cls_1749_);
v_data_1781_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1781_, 0, v_cls_1749_);
lean_ctor_set(v_data_1781_, 1, v___x_1779_);
lean_ctor_set(v_data_1781_, 2, v_tag_1751_);
lean_ctor_set_float(v_data_1781_, sizeof(void*)*3, v___x_1780_);
lean_ctor_set_float(v_data_1781_, sizeof(void*)*3 + 8, v___x_1780_);
lean_ctor_set_uint8(v_data_1781_, sizeof(void*)*3 + 16, v_collapsed_1750_);
if (v___x_1773_ == 0)
{
lean_dec_ref_known(v___x_1779_, 1);
lean_dec(v_snd_1771_);
lean_dec(v_fst_1770_);
lean_dec_ref(v_tag_1751_);
lean_dec(v_cls_1749_);
v___y_1765_ = v_a_1776_;
v___y_1766_ = v___y_1775_;
v_data_1767_ = v_data_1781_;
goto v___jp_1764_;
}
else
{
lean_object* v_data_1782_; double v___x_1783_; double v___x_1784_; 
lean_dec_ref_known(v_data_1781_, 3);
v_data_1782_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1782_, 0, v_cls_1749_);
lean_ctor_set(v_data_1782_, 1, v___x_1779_);
lean_ctor_set(v_data_1782_, 2, v_tag_1751_);
v___x_1783_ = lean_unbox_float(v_fst_1770_);
lean_dec(v_fst_1770_);
lean_ctor_set_float(v_data_1782_, sizeof(void*)*3, v___x_1783_);
v___x_1784_ = lean_unbox_float(v_snd_1771_);
lean_dec(v_snd_1771_);
lean_ctor_set_float(v_data_1782_, sizeof(void*)*3 + 8, v___x_1784_);
lean_ctor_set_uint8(v_data_1782_, sizeof(void*)*3 + 16, v_collapsed_1750_);
v___y_1765_ = v_a_1776_;
v___y_1766_ = v___y_1775_;
v_data_1767_ = v_data_1782_;
goto v___jp_1764_;
}
}
v___jp_1785_:
{
lean_object* v_ref_1786_; lean_object* v___x_1787_; 
v_ref_1786_ = lean_ctor_get(v___y_1759_, 2);
lean_inc(v___y_1760_);
lean_inc_ref(v___y_1759_);
lean_inc(v___y_1758_);
lean_inc_ref(v___y_1757_);
lean_inc(v_fst_1762_);
v___x_1787_ = lean_apply_6(v_msg_1755_, v_fst_1762_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, lean_box(0));
if (lean_ptr_tag(v___x_1787_) == 0)
{
lean_object* v_a_1788_; 
v_a_1788_ = lean_ctor_get(v___x_1787_, 0);
lean_inc(v_a_1788_);
lean_dec_ref_known(v___x_1787_, 1);
v___y_1775_ = v_ref_1786_;
v_a_1776_ = v_a_1788_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1789_; 
lean_dec_ref_known(v___x_1787_, 1);
v___x_1789_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___closed__1);
v___y_1775_ = v_ref_1786_;
v_a_1776_ = v___x_1789_;
goto v___jp_1774_;
}
}
v___jp_1790_:
{
if (v_clsEnabled_1753_ == 0)
{
if (v___y_1791_ == 0)
{
lean_object* v___x_1792_; lean_object* v_traceState_1793_; lean_object* v_env_1794_; lean_object* v_nextMacroScope_1795_; lean_object* v_ngen_1796_; lean_object* v_auxDeclNGen_1797_; lean_object* v_cache_1798_; lean_object* v_recordedDeps_1799_; lean_object* v_messages_1800_; lean_object* v_infoState_1801_; lean_object* v_snapshotTasks_1802_; lean_object* v___x_1804_; uint8_t v_isShared_1805_; uint8_t v_isSharedCheck_1821_; 
lean_dec(v_snd_1771_);
lean_dec(v_fst_1770_);
lean_dec_ref(v_msg_1755_);
lean_dec_ref(v_tag_1751_);
lean_dec(v_cls_1749_);
v___x_1792_ = lean_st_ref_take(v___y_1760_);
v_traceState_1793_ = lean_ctor_get(v___x_1792_, 4);
v_env_1794_ = lean_ctor_get(v___x_1792_, 0);
v_nextMacroScope_1795_ = lean_ctor_get(v___x_1792_, 1);
v_ngen_1796_ = lean_ctor_get(v___x_1792_, 2);
v_auxDeclNGen_1797_ = lean_ctor_get(v___x_1792_, 3);
v_cache_1798_ = lean_ctor_get(v___x_1792_, 5);
v_recordedDeps_1799_ = lean_ctor_get(v___x_1792_, 6);
v_messages_1800_ = lean_ctor_get(v___x_1792_, 7);
v_infoState_1801_ = lean_ctor_get(v___x_1792_, 8);
v_snapshotTasks_1802_ = lean_ctor_get(v___x_1792_, 9);
v_isSharedCheck_1821_ = !lean_is_exclusive(v___x_1792_);
if (v_isSharedCheck_1821_ == 0)
{
v___x_1804_ = v___x_1792_;
v_isShared_1805_ = v_isSharedCheck_1821_;
goto v_resetjp_1803_;
}
else
{
lean_inc(v_snapshotTasks_1802_);
lean_inc(v_infoState_1801_);
lean_inc(v_messages_1800_);
lean_inc(v_recordedDeps_1799_);
lean_inc(v_cache_1798_);
lean_inc(v_traceState_1793_);
lean_inc(v_auxDeclNGen_1797_);
lean_inc(v_ngen_1796_);
lean_inc(v_nextMacroScope_1795_);
lean_inc(v_env_1794_);
lean_dec(v___x_1792_);
v___x_1804_ = lean_box(0);
v_isShared_1805_ = v_isSharedCheck_1821_;
goto v_resetjp_1803_;
}
v_resetjp_1803_:
{
uint64_t v_tid_1806_; lean_object* v_traces_1807_; lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1820_; 
v_tid_1806_ = lean_ctor_get_uint64(v_traceState_1793_, sizeof(void*)*1);
v_traces_1807_ = lean_ctor_get(v_traceState_1793_, 0);
v_isSharedCheck_1820_ = !lean_is_exclusive(v_traceState_1793_);
if (v_isSharedCheck_1820_ == 0)
{
v___x_1809_ = v_traceState_1793_;
v_isShared_1810_ = v_isSharedCheck_1820_;
goto v_resetjp_1808_;
}
else
{
lean_inc(v_traces_1807_);
lean_dec(v_traceState_1793_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1820_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
lean_object* v___x_1811_; lean_object* v___x_1813_; 
v___x_1811_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1754_, v_traces_1807_);
lean_dec_ref(v_traces_1807_);
if (v_isShared_1810_ == 0)
{
lean_ctor_set(v___x_1809_, 0, v___x_1811_);
v___x_1813_ = v___x_1809_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v___x_1811_);
lean_ctor_set_uint64(v_reuseFailAlloc_1819_, sizeof(void*)*1, v_tid_1806_);
v___x_1813_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
lean_object* v___x_1815_; 
if (v_isShared_1805_ == 0)
{
lean_ctor_set(v___x_1804_, 4, v___x_1813_);
v___x_1815_ = v___x_1804_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_env_1794_);
lean_ctor_set(v_reuseFailAlloc_1818_, 1, v_nextMacroScope_1795_);
lean_ctor_set(v_reuseFailAlloc_1818_, 2, v_ngen_1796_);
lean_ctor_set(v_reuseFailAlloc_1818_, 3, v_auxDeclNGen_1797_);
lean_ctor_set(v_reuseFailAlloc_1818_, 4, v___x_1813_);
lean_ctor_set(v_reuseFailAlloc_1818_, 5, v_cache_1798_);
lean_ctor_set(v_reuseFailAlloc_1818_, 6, v_recordedDeps_1799_);
lean_ctor_set(v_reuseFailAlloc_1818_, 7, v_messages_1800_);
lean_ctor_set(v_reuseFailAlloc_1818_, 8, v_infoState_1801_);
lean_ctor_set(v_reuseFailAlloc_1818_, 9, v_snapshotTasks_1802_);
v___x_1815_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
lean_object* v___x_1816_; lean_object* v___x_1817_; 
v___x_1816_ = lean_st_ref_put(v___y_1760_, v___x_1815_);
v___x_1817_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(v_fst_1762_);
return v___x_1817_;
}
}
}
}
}
else
{
goto v___jp_1785_;
}
}
else
{
goto v___jp_1785_;
}
}
v___jp_1822_:
{
double v___x_1824_; double v___x_1825_; double v___x_1826_; uint8_t v___x_1827_; 
v___x_1824_ = lean_unbox_float(v_snd_1771_);
v___x_1825_ = lean_unbox_float(v_fst_1770_);
v___x_1826_ = lean_float_sub(v___x_1824_, v___x_1825_);
v___x_1827_ = lean_float_decLt(v___y_1823_, v___x_1826_);
v___y_1791_ = v___x_1827_;
goto v___jp_1790_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4___boxed(lean_object* v_cls_1838_, lean_object* v_collapsed_1839_, lean_object* v_tag_1840_, lean_object* v_opts_1841_, lean_object* v_clsEnabled_1842_, lean_object* v_oldTraces_1843_, lean_object* v_msg_1844_, lean_object* v_resStartStop_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_){
_start:
{
uint8_t v_collapsed_boxed_1851_; uint8_t v_clsEnabled_boxed_1852_; lean_object* v_res_1853_; 
v_collapsed_boxed_1851_ = lean_unbox(v_collapsed_1839_);
v_clsEnabled_boxed_1852_ = lean_unbox(v_clsEnabled_1842_);
v_res_1853_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(v_cls_1838_, v_collapsed_boxed_1851_, v_tag_1840_, v_opts_1841_, v_clsEnabled_boxed_1852_, v_oldTraces_1843_, v_msg_1844_, v_resStartStop_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_);
lean_dec(v___y_1849_);
lean_dec_ref(v___y_1848_);
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
lean_dec_ref(v_opts_1841_);
return v_res_1853_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(lean_object* v_declName_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_){
_start:
{
lean_object* v___x_1860_; 
v___x_1860_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_declName_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_);
if (lean_ptr_tag(v___x_1860_) == 0)
{
lean_object* v_a_1861_; lean_object* v___x_1863_; uint8_t v_isShared_1864_; uint8_t v_isSharedCheck_1876_; 
v_a_1861_ = lean_ctor_get(v___x_1860_, 0);
v_isSharedCheck_1876_ = !lean_is_exclusive(v___x_1860_);
if (v_isSharedCheck_1876_ == 0)
{
v___x_1863_ = v___x_1860_;
v_isShared_1864_ = v_isSharedCheck_1876_;
goto v_resetjp_1862_;
}
else
{
lean_inc(v_a_1861_);
lean_dec(v___x_1860_);
v___x_1863_ = lean_box(0);
v_isShared_1864_ = v_isSharedCheck_1876_;
goto v_resetjp_1862_;
}
v_resetjp_1862_:
{
if (lean_obj_tag(v_a_1861_) == 5)
{
lean_object* v_val_1865_; uint8_t v_hasLargeElim_1866_; lean_object* v___x_1867_; lean_object* v___x_1869_; 
v_val_1865_ = lean_ctor_get(v_a_1861_, 0);
lean_inc_ref(v_val_1865_);
lean_dec_ref_known(v_a_1861_, 1);
v_hasLargeElim_1866_ = lean_ctor_get_uint8(v_val_1865_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_1865_);
v___x_1867_ = lean_box(v_hasLargeElim_1866_);
if (v_isShared_1864_ == 0)
{
lean_ctor_set(v___x_1863_, 0, v___x_1867_);
v___x_1869_ = v___x_1863_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v___x_1867_);
v___x_1869_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
return v___x_1869_;
}
}
else
{
uint8_t v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1874_; 
lean_dec(v_a_1861_);
v___x_1871_ = 0;
v___x_1872_ = lean_box(v___x_1871_);
if (v_isShared_1864_ == 0)
{
lean_ctor_set(v___x_1863_, 0, v___x_1872_);
v___x_1874_ = v___x_1863_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v___x_1872_);
v___x_1874_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
return v___x_1874_;
}
}
}
}
else
{
lean_object* v_a_1877_; lean_object* v___x_1879_; uint8_t v_isShared_1880_; uint8_t v_isSharedCheck_1884_; 
v_a_1877_ = lean_ctor_get(v___x_1860_, 0);
v_isSharedCheck_1884_ = !lean_is_exclusive(v___x_1860_);
if (v_isSharedCheck_1884_ == 0)
{
v___x_1879_ = v___x_1860_;
v_isShared_1880_ = v_isSharedCheck_1884_;
goto v_resetjp_1878_;
}
else
{
lean_inc(v_a_1877_);
lean_dec(v___x_1860_);
v___x_1879_ = lean_box(0);
v_isShared_1880_ = v_isSharedCheck_1884_;
goto v_resetjp_1878_;
}
v_resetjp_1878_:
{
lean_object* v___x_1882_; 
if (v_isShared_1880_ == 0)
{
v___x_1882_ = v___x_1879_;
goto v_reusejp_1881_;
}
else
{
lean_object* v_reuseFailAlloc_1883_; 
v_reuseFailAlloc_1883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1883_, 0, v_a_1877_);
v___x_1882_ = v_reuseFailAlloc_1883_;
goto v_reusejp_1881_;
}
v_reusejp_1881_:
{
return v___x_1882_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0___boxed(lean_object* v_declName_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_){
_start:
{
lean_object* v_res_1891_; 
v_res_1891_ = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_declName_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_);
lean_dec(v___y_1889_);
lean_dec_ref(v___y_1888_);
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
return v_res_1891_;
}
}
static lean_object* _init_l_Lean_mkBelow___closed__6(void){
_start:
{
lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; 
v___x_1901_ = ((lean_object*)(l_Lean_mkBelow___closed__2));
v___x_1902_ = ((lean_object*)(l_Lean_mkBelow___closed__5));
v___x_1903_ = l_Lean_Name_append(v___x_1902_, v___x_1901_);
return v___x_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkBelow(lean_object* v_indName_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_){
_start:
{
lean_object* v_toCold_1910_; lean_object* v_options_1911_; lean_object* v_inheritedTraceOptions_1912_; uint8_t v_hasTrace_1913_; lean_object* v___x_1914_; 
v_toCold_1910_ = lean_ctor_get(v_a_1907_, 0);
v_options_1911_ = lean_ctor_get(v_toCold_1910_, 2);
v_inheritedTraceOptions_1912_ = lean_ctor_get(v_toCold_1910_, 11);
v_hasTrace_1913_ = lean_ctor_get_uint8(v_options_1911_, sizeof(void*)*1);
v___x_1914_ = lean_box(0);
if (v_hasTrace_1913_ == 0)
{
lean_object* v___x_1915_; 
lean_inc(v_indName_1904_);
v___x_1915_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_1915_) == 0)
{
lean_object* v_a_1916_; lean_object* v___x_1918_; uint8_t v_isShared_1919_; uint8_t v_isSharedCheck_1998_; 
v_a_1916_ = lean_ctor_get(v___x_1915_, 0);
v_isSharedCheck_1998_ = !lean_is_exclusive(v___x_1915_);
if (v_isSharedCheck_1998_ == 0)
{
v___x_1918_ = v___x_1915_;
v_isShared_1919_ = v_isSharedCheck_1998_;
goto v_resetjp_1917_;
}
else
{
lean_inc(v_a_1916_);
lean_dec(v___x_1915_);
v___x_1918_ = lean_box(0);
v_isShared_1919_ = v_isSharedCheck_1998_;
goto v_resetjp_1917_;
}
v_resetjp_1917_:
{
if (lean_obj_tag(v_a_1916_) == 5)
{
lean_object* v_val_1920_; uint8_t v_isRec_1921_; 
v_val_1920_ = lean_ctor_get(v_a_1916_, 0);
lean_inc_ref(v_val_1920_);
lean_dec_ref_known(v_a_1916_, 1);
v_isRec_1921_ = lean_ctor_get_uint8(v_val_1920_, sizeof(void*)*6);
if (v_isRec_1921_ == 0)
{
lean_object* v___x_1922_; lean_object* v___x_1924_; 
lean_dec_ref(v_val_1920_);
lean_dec(v_indName_1904_);
v___x_1922_ = lean_box(0);
if (v_isShared_1919_ == 0)
{
lean_ctor_set(v___x_1918_, 0, v___x_1922_);
v___x_1924_ = v___x_1918_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v___x_1922_);
v___x_1924_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
return v___x_1924_;
}
}
else
{
lean_object* v_toConstantVal_1926_; lean_object* v_numParams_1927_; lean_object* v_all_1928_; lean_object* v_numNested_1929_; lean_object* v_type_1930_; lean_object* v___x_1931_; 
lean_del_object(v___x_1918_);
v_toConstantVal_1926_ = lean_ctor_get(v_val_1920_, 0);
lean_inc_ref(v_toConstantVal_1926_);
v_numParams_1927_ = lean_ctor_get(v_val_1920_, 1);
lean_inc(v_numParams_1927_);
v_all_1928_ = lean_ctor_get(v_val_1920_, 3);
lean_inc(v_all_1928_);
v_numNested_1929_ = lean_ctor_get(v_val_1920_, 5);
lean_inc(v_numNested_1929_);
lean_dec_ref(v_val_1920_);
v_type_1930_ = lean_ctor_get(v_toConstantVal_1926_, 2);
lean_inc_ref(v_type_1930_);
lean_dec_ref(v_toConstantVal_1926_);
v___x_1931_ = l_Lean_Meta_isPropFormerType(v_type_1930_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_1931_) == 0)
{
lean_object* v_a_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1985_; 
v_a_1932_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1934_ = v___x_1931_;
v_isShared_1935_ = v_isSharedCheck_1985_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_a_1932_);
lean_dec(v___x_1931_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1985_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
uint8_t v___x_1936_; 
v___x_1936_ = lean_unbox(v_a_1932_);
lean_dec(v_a_1932_);
if (v___x_1936_ == 0)
{
lean_object* v___x_1937_; 
lean_del_object(v___x_1934_);
lean_inc(v_indName_1904_);
v___x_1937_ = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_1937_) == 0)
{
lean_object* v_a_1938_; lean_object* v___x_1940_; uint8_t v_isShared_1941_; uint8_t v_isSharedCheck_1972_; 
v_a_1938_ = lean_ctor_get(v___x_1937_, 0);
v_isSharedCheck_1972_ = !lean_is_exclusive(v___x_1937_);
if (v_isSharedCheck_1972_ == 0)
{
v___x_1940_ = v___x_1937_;
v_isShared_1941_ = v_isSharedCheck_1972_;
goto v_resetjp_1939_;
}
else
{
lean_inc(v_a_1938_);
lean_dec(v___x_1937_);
v___x_1940_ = lean_box(0);
v_isShared_1941_ = v_isSharedCheck_1972_;
goto v_resetjp_1939_;
}
v_resetjp_1939_:
{
uint8_t v___x_1942_; 
v___x_1942_ = lean_unbox(v_a_1938_);
lean_dec(v_a_1938_);
if (v___x_1942_ == 0)
{
lean_object* v___x_1943_; lean_object* v___x_1945_; 
lean_dec(v_numNested_1929_);
lean_dec(v_all_1928_);
lean_dec(v_numParams_1927_);
lean_dec(v_indName_1904_);
v___x_1943_ = lean_box(0);
if (v_isShared_1941_ == 0)
{
lean_ctor_set(v___x_1940_, 0, v___x_1943_);
v___x_1945_ = v___x_1940_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v___x_1943_);
v___x_1945_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
return v___x_1945_;
}
}
else
{
lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
lean_del_object(v___x_1940_);
lean_inc_n(v_indName_1904_, 2);
v___x_1947_ = l_Lean_mkRecName(v_indName_1904_);
v___x_1948_ = l_Lean_mkBelowName(v_indName_1904_);
lean_inc(v___x_1948_);
lean_inc(v_numParams_1927_);
lean_inc(v___x_1947_);
v___x_1949_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v___x_1947_, v_numParams_1927_, v___x_1948_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_1949_) == 0)
{
lean_object* v___x_1951_; uint8_t v_isShared_1952_; uint8_t v_isSharedCheck_1970_; 
v_isSharedCheck_1970_ = !lean_is_exclusive(v___x_1949_);
if (v_isSharedCheck_1970_ == 0)
{
lean_object* v_unused_1971_; 
v_unused_1971_ = lean_ctor_get(v___x_1949_, 0);
lean_dec(v_unused_1971_);
v___x_1951_ = v___x_1949_;
v_isShared_1952_ = v_isSharedCheck_1970_;
goto v_resetjp_1950_;
}
else
{
lean_dec(v___x_1949_);
v___x_1951_ = lean_box(0);
v_isShared_1952_ = v_isSharedCheck_1970_;
goto v_resetjp_1950_;
}
v_resetjp_1950_:
{
lean_object* v___x_1953_; lean_object* v___x_1954_; uint8_t v___x_1955_; 
v___x_1953_ = lean_unsigned_to_nat(0u);
v___x_1954_ = l_List_get_x21Internal___redArg(v___x_1914_, v_all_1928_, v___x_1953_);
lean_dec(v_all_1928_);
v___x_1955_ = lean_name_eq(v___x_1954_, v_indName_1904_);
lean_dec(v_indName_1904_);
lean_dec(v___x_1954_);
if (v___x_1955_ == 0)
{
lean_object* v___x_1956_; lean_object* v___x_1958_; 
lean_dec(v___x_1948_);
lean_dec(v___x_1947_);
lean_dec(v_numNested_1929_);
lean_dec(v_numParams_1927_);
v___x_1956_ = lean_box(0);
if (v_isShared_1952_ == 0)
{
lean_ctor_set(v___x_1951_, 0, v___x_1956_);
v___x_1958_ = v___x_1951_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v___x_1956_);
v___x_1958_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
return v___x_1958_;
}
}
else
{
lean_object* v___x_1960_; lean_object* v___x_1961_; 
lean_del_object(v___x_1951_);
v___x_1960_ = lean_box(0);
v___x_1961_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_numNested_1929_, v___x_1947_, v___x_1948_, v_numParams_1927_, v___x_1953_, v___x_1960_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
lean_dec(v_numNested_1929_);
if (lean_ptr_tag(v___x_1961_) == 0)
{
lean_object* v___x_1963_; uint8_t v_isShared_1964_; uint8_t v_isSharedCheck_1968_; 
v_isSharedCheck_1968_ = !lean_is_exclusive(v___x_1961_);
if (v_isSharedCheck_1968_ == 0)
{
lean_object* v_unused_1969_; 
v_unused_1969_ = lean_ctor_get(v___x_1961_, 0);
lean_dec(v_unused_1969_);
v___x_1963_ = v___x_1961_;
v_isShared_1964_ = v_isSharedCheck_1968_;
goto v_resetjp_1962_;
}
else
{
lean_dec(v___x_1961_);
v___x_1963_ = lean_box(0);
v_isShared_1964_ = v_isSharedCheck_1968_;
goto v_resetjp_1962_;
}
v_resetjp_1962_:
{
lean_object* v___x_1966_; 
if (v_isShared_1964_ == 0)
{
lean_ctor_set(v___x_1963_, 0, v___x_1960_);
v___x_1966_ = v___x_1963_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v___x_1960_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
return v___x_1966_;
}
}
}
else
{
return v___x_1961_;
}
}
}
}
else
{
lean_dec(v___x_1948_);
lean_dec(v___x_1947_);
lean_dec(v_numNested_1929_);
lean_dec(v_all_1928_);
lean_dec(v_numParams_1927_);
lean_dec(v_indName_1904_);
return v___x_1949_;
}
}
}
}
else
{
lean_object* v_a_1973_; lean_object* v___x_1975_; uint8_t v_isShared_1976_; uint8_t v_isSharedCheck_1980_; 
lean_dec(v_numNested_1929_);
lean_dec(v_all_1928_);
lean_dec(v_numParams_1927_);
lean_dec(v_indName_1904_);
v_a_1973_ = lean_ctor_get(v___x_1937_, 0);
v_isSharedCheck_1980_ = !lean_is_exclusive(v___x_1937_);
if (v_isSharedCheck_1980_ == 0)
{
v___x_1975_ = v___x_1937_;
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
else
{
lean_inc(v_a_1973_);
lean_dec(v___x_1937_);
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
else
{
lean_object* v___x_1981_; lean_object* v___x_1983_; 
lean_dec(v_numNested_1929_);
lean_dec(v_all_1928_);
lean_dec(v_numParams_1927_);
lean_dec(v_indName_1904_);
v___x_1981_ = lean_box(0);
if (v_isShared_1935_ == 0)
{
lean_ctor_set(v___x_1934_, 0, v___x_1981_);
v___x_1983_ = v___x_1934_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v___x_1981_);
v___x_1983_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
return v___x_1983_;
}
}
}
}
else
{
lean_object* v_a_1986_; lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_1993_; 
lean_dec(v_numNested_1929_);
lean_dec(v_all_1928_);
lean_dec(v_numParams_1927_);
lean_dec(v_indName_1904_);
v_a_1986_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1993_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1993_ == 0)
{
v___x_1988_ = v___x_1931_;
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
else
{
lean_inc(v_a_1986_);
lean_dec(v___x_1931_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v___x_1991_; 
if (v_isShared_1989_ == 0)
{
v___x_1991_ = v___x_1988_;
goto v_reusejp_1990_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v_a_1986_);
v___x_1991_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1990_;
}
v_reusejp_1990_:
{
return v___x_1991_;
}
}
}
}
}
else
{
lean_object* v___x_1994_; lean_object* v___x_1996_; 
lean_dec(v_a_1916_);
lean_dec(v_indName_1904_);
v___x_1994_ = lean_box(0);
if (v_isShared_1919_ == 0)
{
lean_ctor_set(v___x_1918_, 0, v___x_1994_);
v___x_1996_ = v___x_1918_;
goto v_reusejp_1995_;
}
else
{
lean_object* v_reuseFailAlloc_1997_; 
v_reuseFailAlloc_1997_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1997_, 0, v___x_1994_);
v___x_1996_ = v_reuseFailAlloc_1997_;
goto v_reusejp_1995_;
}
v_reusejp_1995_:
{
return v___x_1996_;
}
}
}
}
else
{
lean_object* v_a_1999_; lean_object* v___x_2001_; uint8_t v_isShared_2002_; uint8_t v_isSharedCheck_2006_; 
lean_dec(v_indName_1904_);
v_a_1999_ = lean_ctor_get(v___x_1915_, 0);
v_isSharedCheck_2006_ = !lean_is_exclusive(v___x_1915_);
if (v_isSharedCheck_2006_ == 0)
{
v___x_2001_ = v___x_1915_;
v_isShared_2002_ = v_isSharedCheck_2006_;
goto v_resetjp_2000_;
}
else
{
lean_inc(v_a_1999_);
lean_dec(v___x_1915_);
v___x_2001_ = lean_box(0);
v_isShared_2002_ = v_isSharedCheck_2006_;
goto v_resetjp_2000_;
}
v_resetjp_2000_:
{
lean_object* v___x_2004_; 
if (v_isShared_2002_ == 0)
{
v___x_2004_ = v___x_2001_;
goto v_reusejp_2003_;
}
else
{
lean_object* v_reuseFailAlloc_2005_; 
v_reuseFailAlloc_2005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2005_, 0, v_a_1999_);
v___x_2004_ = v_reuseFailAlloc_2005_;
goto v_reusejp_2003_;
}
v_reusejp_2003_:
{
return v___x_2004_;
}
}
}
}
else
{
lean_object* v___f_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; uint8_t v___x_2011_; lean_object* v___y_2013_; lean_object* v___y_2014_; lean_object* v_a_2015_; lean_object* v___y_2028_; lean_object* v___y_2029_; lean_object* v_a_2030_; lean_object* v___y_2033_; lean_object* v___y_2034_; lean_object* v_a_2035_; lean_object* v___y_2038_; lean_object* v___y_2039_; lean_object* v_a_2040_; lean_object* v___y_2050_; lean_object* v___y_2051_; lean_object* v_a_2052_; lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v_a_2057_; 
lean_inc(v_indName_1904_);
v___f_2007_ = lean_alloc_closure((void*)(l_Lean_mkBelow___lam__0___boxed), 7, 1);
lean_closure_set(v___f_2007_, 0, v_indName_1904_);
v___x_2008_ = ((lean_object*)(l_Lean_mkBelow___closed__2));
v___x_2009_ = ((lean_object*)(l_Lean_mkBelow___closed__3));
v___x_2010_ = lean_obj_once(&l_Lean_mkBelow___closed__6, &l_Lean_mkBelow___closed__6_once, _init_l_Lean_mkBelow___closed__6);
v___x_2011_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1912_, v_options_1911_, v___x_2010_);
if (v___x_2011_ == 0)
{
lean_object* v___x_2132_; uint8_t v___x_2133_; 
v___x_2132_ = l_Lean_trace_profiler;
v___x_2133_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_options_1911_, v___x_2132_);
if (v___x_2133_ == 0)
{
lean_object* v___x_2134_; 
lean_dec_ref(v___f_2007_);
lean_inc(v_indName_1904_);
v___x_2134_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2134_) == 0)
{
lean_object* v_a_2135_; lean_object* v___x_2137_; uint8_t v_isShared_2138_; uint8_t v_isSharedCheck_2217_; 
v_a_2135_ = lean_ctor_get(v___x_2134_, 0);
v_isSharedCheck_2217_ = !lean_is_exclusive(v___x_2134_);
if (v_isSharedCheck_2217_ == 0)
{
v___x_2137_ = v___x_2134_;
v_isShared_2138_ = v_isSharedCheck_2217_;
goto v_resetjp_2136_;
}
else
{
lean_inc(v_a_2135_);
lean_dec(v___x_2134_);
v___x_2137_ = lean_box(0);
v_isShared_2138_ = v_isSharedCheck_2217_;
goto v_resetjp_2136_;
}
v_resetjp_2136_:
{
if (lean_obj_tag(v_a_2135_) == 5)
{
lean_object* v_val_2139_; uint8_t v_isRec_2140_; 
v_val_2139_ = lean_ctor_get(v_a_2135_, 0);
lean_inc_ref(v_val_2139_);
lean_dec_ref_known(v_a_2135_, 1);
v_isRec_2140_ = lean_ctor_get_uint8(v_val_2139_, sizeof(void*)*6);
if (v_isRec_2140_ == 0)
{
lean_object* v___x_2141_; lean_object* v___x_2143_; 
lean_dec_ref(v_val_2139_);
lean_dec(v_indName_1904_);
v___x_2141_ = lean_box(0);
if (v_isShared_2138_ == 0)
{
lean_ctor_set(v___x_2137_, 0, v___x_2141_);
v___x_2143_ = v___x_2137_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v___x_2141_);
v___x_2143_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
return v___x_2143_;
}
}
else
{
lean_object* v_toConstantVal_2145_; lean_object* v_numParams_2146_; lean_object* v_all_2147_; lean_object* v_numNested_2148_; lean_object* v_type_2149_; lean_object* v___x_2150_; 
lean_del_object(v___x_2137_);
v_toConstantVal_2145_ = lean_ctor_get(v_val_2139_, 0);
lean_inc_ref(v_toConstantVal_2145_);
v_numParams_2146_ = lean_ctor_get(v_val_2139_, 1);
lean_inc(v_numParams_2146_);
v_all_2147_ = lean_ctor_get(v_val_2139_, 3);
lean_inc(v_all_2147_);
v_numNested_2148_ = lean_ctor_get(v_val_2139_, 5);
lean_inc(v_numNested_2148_);
lean_dec_ref(v_val_2139_);
v_type_2149_ = lean_ctor_get(v_toConstantVal_2145_, 2);
lean_inc_ref(v_type_2149_);
lean_dec_ref(v_toConstantVal_2145_);
v___x_2150_ = l_Lean_Meta_isPropFormerType(v_type_2149_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2150_) == 0)
{
lean_object* v_a_2151_; lean_object* v___x_2153_; uint8_t v_isShared_2154_; uint8_t v_isSharedCheck_2204_; 
v_a_2151_ = lean_ctor_get(v___x_2150_, 0);
v_isSharedCheck_2204_ = !lean_is_exclusive(v___x_2150_);
if (v_isSharedCheck_2204_ == 0)
{
v___x_2153_ = v___x_2150_;
v_isShared_2154_ = v_isSharedCheck_2204_;
goto v_resetjp_2152_;
}
else
{
lean_inc(v_a_2151_);
lean_dec(v___x_2150_);
v___x_2153_ = lean_box(0);
v_isShared_2154_ = v_isSharedCheck_2204_;
goto v_resetjp_2152_;
}
v_resetjp_2152_:
{
uint8_t v___x_2155_; 
v___x_2155_ = lean_unbox(v_a_2151_);
lean_dec(v_a_2151_);
if (v___x_2155_ == 0)
{
lean_object* v___x_2156_; 
lean_del_object(v___x_2153_);
lean_inc(v_indName_1904_);
v___x_2156_ = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2156_) == 0)
{
lean_object* v_a_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2191_; 
v_a_2157_ = lean_ctor_get(v___x_2156_, 0);
v_isSharedCheck_2191_ = !lean_is_exclusive(v___x_2156_);
if (v_isSharedCheck_2191_ == 0)
{
v___x_2159_ = v___x_2156_;
v_isShared_2160_ = v_isSharedCheck_2191_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_a_2157_);
lean_dec(v___x_2156_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2191_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
uint8_t v___x_2161_; 
v___x_2161_ = lean_unbox(v_a_2157_);
lean_dec(v_a_2157_);
if (v___x_2161_ == 0)
{
lean_object* v___x_2162_; lean_object* v___x_2164_; 
lean_dec(v_numNested_2148_);
lean_dec(v_all_2147_);
lean_dec(v_numParams_2146_);
lean_dec(v_indName_1904_);
v___x_2162_ = lean_box(0);
if (v_isShared_2160_ == 0)
{
lean_ctor_set(v___x_2159_, 0, v___x_2162_);
v___x_2164_ = v___x_2159_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v___x_2162_);
v___x_2164_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
return v___x_2164_;
}
}
else
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; 
lean_del_object(v___x_2159_);
lean_inc_n(v_indName_1904_, 2);
v___x_2166_ = l_Lean_mkRecName(v_indName_1904_);
v___x_2167_ = l_Lean_mkBelowName(v_indName_1904_);
lean_inc(v___x_2167_);
lean_inc(v_numParams_2146_);
lean_inc(v___x_2166_);
v___x_2168_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v___x_2166_, v_numParams_2146_, v___x_2167_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2168_) == 0)
{
lean_object* v___x_2170_; uint8_t v_isShared_2171_; uint8_t v_isSharedCheck_2189_; 
v_isSharedCheck_2189_ = !lean_is_exclusive(v___x_2168_);
if (v_isSharedCheck_2189_ == 0)
{
lean_object* v_unused_2190_; 
v_unused_2190_ = lean_ctor_get(v___x_2168_, 0);
lean_dec(v_unused_2190_);
v___x_2170_ = v___x_2168_;
v_isShared_2171_ = v_isSharedCheck_2189_;
goto v_resetjp_2169_;
}
else
{
lean_dec(v___x_2168_);
v___x_2170_ = lean_box(0);
v_isShared_2171_ = v_isSharedCheck_2189_;
goto v_resetjp_2169_;
}
v_resetjp_2169_:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; uint8_t v___x_2174_; 
v___x_2172_ = lean_unsigned_to_nat(0u);
v___x_2173_ = l_List_get_x21Internal___redArg(v___x_1914_, v_all_2147_, v___x_2172_);
lean_dec(v_all_2147_);
v___x_2174_ = lean_name_eq(v___x_2173_, v_indName_1904_);
lean_dec(v_indName_1904_);
lean_dec(v___x_2173_);
if (v___x_2174_ == 0)
{
lean_object* v___x_2175_; lean_object* v___x_2177_; 
lean_dec(v___x_2167_);
lean_dec(v___x_2166_);
lean_dec(v_numNested_2148_);
lean_dec(v_numParams_2146_);
v___x_2175_ = lean_box(0);
if (v_isShared_2171_ == 0)
{
lean_ctor_set(v___x_2170_, 0, v___x_2175_);
v___x_2177_ = v___x_2170_;
goto v_reusejp_2176_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v___x_2175_);
v___x_2177_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2176_;
}
v_reusejp_2176_:
{
return v___x_2177_;
}
}
else
{
lean_object* v___x_2179_; lean_object* v___x_2180_; 
lean_del_object(v___x_2170_);
v___x_2179_ = lean_box(0);
v___x_2180_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_numNested_2148_, v___x_2166_, v___x_2167_, v_numParams_2146_, v___x_2172_, v___x_2179_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
lean_dec(v_numNested_2148_);
if (lean_ptr_tag(v___x_2180_) == 0)
{
lean_object* v___x_2182_; uint8_t v_isShared_2183_; uint8_t v_isSharedCheck_2187_; 
v_isSharedCheck_2187_ = !lean_is_exclusive(v___x_2180_);
if (v_isSharedCheck_2187_ == 0)
{
lean_object* v_unused_2188_; 
v_unused_2188_ = lean_ctor_get(v___x_2180_, 0);
lean_dec(v_unused_2188_);
v___x_2182_ = v___x_2180_;
v_isShared_2183_ = v_isSharedCheck_2187_;
goto v_resetjp_2181_;
}
else
{
lean_dec(v___x_2180_);
v___x_2182_ = lean_box(0);
v_isShared_2183_ = v_isSharedCheck_2187_;
goto v_resetjp_2181_;
}
v_resetjp_2181_:
{
lean_object* v___x_2185_; 
if (v_isShared_2183_ == 0)
{
lean_ctor_set(v___x_2182_, 0, v___x_2179_);
v___x_2185_ = v___x_2182_;
goto v_reusejp_2184_;
}
else
{
lean_object* v_reuseFailAlloc_2186_; 
v_reuseFailAlloc_2186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2186_, 0, v___x_2179_);
v___x_2185_ = v_reuseFailAlloc_2186_;
goto v_reusejp_2184_;
}
v_reusejp_2184_:
{
return v___x_2185_;
}
}
}
else
{
return v___x_2180_;
}
}
}
}
else
{
lean_dec(v___x_2167_);
lean_dec(v___x_2166_);
lean_dec(v_numNested_2148_);
lean_dec(v_all_2147_);
lean_dec(v_numParams_2146_);
lean_dec(v_indName_1904_);
return v___x_2168_;
}
}
}
}
else
{
lean_object* v_a_2192_; lean_object* v___x_2194_; uint8_t v_isShared_2195_; uint8_t v_isSharedCheck_2199_; 
lean_dec(v_numNested_2148_);
lean_dec(v_all_2147_);
lean_dec(v_numParams_2146_);
lean_dec(v_indName_1904_);
v_a_2192_ = lean_ctor_get(v___x_2156_, 0);
v_isSharedCheck_2199_ = !lean_is_exclusive(v___x_2156_);
if (v_isSharedCheck_2199_ == 0)
{
v___x_2194_ = v___x_2156_;
v_isShared_2195_ = v_isSharedCheck_2199_;
goto v_resetjp_2193_;
}
else
{
lean_inc(v_a_2192_);
lean_dec(v___x_2156_);
v___x_2194_ = lean_box(0);
v_isShared_2195_ = v_isSharedCheck_2199_;
goto v_resetjp_2193_;
}
v_resetjp_2193_:
{
lean_object* v___x_2197_; 
if (v_isShared_2195_ == 0)
{
v___x_2197_ = v___x_2194_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v_a_2192_);
v___x_2197_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
return v___x_2197_;
}
}
}
}
else
{
lean_object* v___x_2200_; lean_object* v___x_2202_; 
lean_dec(v_numNested_2148_);
lean_dec(v_all_2147_);
lean_dec(v_numParams_2146_);
lean_dec(v_indName_1904_);
v___x_2200_ = lean_box(0);
if (v_isShared_2154_ == 0)
{
lean_ctor_set(v___x_2153_, 0, v___x_2200_);
v___x_2202_ = v___x_2153_;
goto v_reusejp_2201_;
}
else
{
lean_object* v_reuseFailAlloc_2203_; 
v_reuseFailAlloc_2203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2203_, 0, v___x_2200_);
v___x_2202_ = v_reuseFailAlloc_2203_;
goto v_reusejp_2201_;
}
v_reusejp_2201_:
{
return v___x_2202_;
}
}
}
}
else
{
lean_object* v_a_2205_; lean_object* v___x_2207_; uint8_t v_isShared_2208_; uint8_t v_isSharedCheck_2212_; 
lean_dec(v_numNested_2148_);
lean_dec(v_all_2147_);
lean_dec(v_numParams_2146_);
lean_dec(v_indName_1904_);
v_a_2205_ = lean_ctor_get(v___x_2150_, 0);
v_isSharedCheck_2212_ = !lean_is_exclusive(v___x_2150_);
if (v_isSharedCheck_2212_ == 0)
{
v___x_2207_ = v___x_2150_;
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
else
{
lean_inc(v_a_2205_);
lean_dec(v___x_2150_);
v___x_2207_ = lean_box(0);
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
v_resetjp_2206_:
{
lean_object* v___x_2210_; 
if (v_isShared_2208_ == 0)
{
v___x_2210_ = v___x_2207_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v_a_2205_);
v___x_2210_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
return v___x_2210_;
}
}
}
}
}
else
{
lean_object* v___x_2213_; lean_object* v___x_2215_; 
lean_dec(v_a_2135_);
lean_dec(v_indName_1904_);
v___x_2213_ = lean_box(0);
if (v_isShared_2138_ == 0)
{
lean_ctor_set(v___x_2137_, 0, v___x_2213_);
v___x_2215_ = v___x_2137_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2216_; 
v_reuseFailAlloc_2216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2216_, 0, v___x_2213_);
v___x_2215_ = v_reuseFailAlloc_2216_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
return v___x_2215_;
}
}
}
}
else
{
lean_object* v_a_2218_; lean_object* v___x_2220_; uint8_t v_isShared_2221_; uint8_t v_isSharedCheck_2225_; 
lean_dec(v_indName_1904_);
v_a_2218_ = lean_ctor_get(v___x_2134_, 0);
v_isSharedCheck_2225_ = !lean_is_exclusive(v___x_2134_);
if (v_isSharedCheck_2225_ == 0)
{
v___x_2220_ = v___x_2134_;
v_isShared_2221_ = v_isSharedCheck_2225_;
goto v_resetjp_2219_;
}
else
{
lean_inc(v_a_2218_);
lean_dec(v___x_2134_);
v___x_2220_ = lean_box(0);
v_isShared_2221_ = v_isSharedCheck_2225_;
goto v_resetjp_2219_;
}
v_resetjp_2219_:
{
lean_object* v___x_2223_; 
if (v_isShared_2221_ == 0)
{
v___x_2223_ = v___x_2220_;
goto v_reusejp_2222_;
}
else
{
lean_object* v_reuseFailAlloc_2224_; 
v_reuseFailAlloc_2224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2224_, 0, v_a_2218_);
v___x_2223_ = v_reuseFailAlloc_2224_;
goto v_reusejp_2222_;
}
v_reusejp_2222_:
{
return v___x_2223_;
}
}
}
}
else
{
goto v___jp_2059_;
}
}
else
{
goto v___jp_2059_;
}
v___jp_2012_:
{
lean_object* v___x_2016_; double v___x_2017_; double v___x_2018_; double v___x_2019_; double v___x_2020_; double v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
v___x_2016_ = lean_io_mono_nanos_now();
v___x_2017_ = lean_float_of_nat(v___y_2013_);
lean_dec(v___y_2013_);
v___x_2018_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2019_ = lean_float_div(v___x_2017_, v___x_2018_);
v___x_2020_ = lean_float_of_nat(v___x_2016_);
lean_dec(v___x_2016_);
v___x_2021_ = lean_float_div(v___x_2020_, v___x_2018_);
v___x_2022_ = lean_box_float(v___x_2019_);
v___x_2023_ = lean_box_float(v___x_2021_);
v___x_2024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2024_, 0, v___x_2022_);
lean_ctor_set(v___x_2024_, 1, v___x_2023_);
v___x_2025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2025_, 0, v_a_2015_);
lean_ctor_set(v___x_2025_, 1, v___x_2024_);
v___x_2026_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(v___x_2008_, v_hasTrace_1913_, v___x_2009_, v_options_1911_, v___x_2011_, v___y_2014_, v___f_2007_, v___x_2025_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
return v___x_2026_;
}
v___jp_2027_:
{
lean_object* v___x_2031_; 
v___x_2031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2031_, 0, v_a_2030_);
v___y_2013_ = v___y_2028_;
v___y_2014_ = v___y_2029_;
v_a_2015_ = v___x_2031_;
goto v___jp_2012_;
}
v___jp_2032_:
{
lean_object* v___x_2036_; 
v___x_2036_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2036_, 0, v_a_2035_);
v___y_2013_ = v___y_2033_;
v___y_2014_ = v___y_2034_;
v_a_2015_ = v___x_2036_;
goto v___jp_2012_;
}
v___jp_2037_:
{
lean_object* v___x_2041_; double v___x_2042_; double v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; 
v___x_2041_ = lean_io_get_num_heartbeats();
v___x_2042_ = lean_float_of_nat(v___y_2038_);
lean_dec(v___y_2038_);
v___x_2043_ = lean_float_of_nat(v___x_2041_);
lean_dec(v___x_2041_);
v___x_2044_ = lean_box_float(v___x_2042_);
v___x_2045_ = lean_box_float(v___x_2043_);
v___x_2046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2046_, 0, v___x_2044_);
lean_ctor_set(v___x_2046_, 1, v___x_2045_);
v___x_2047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2047_, 0, v_a_2040_);
lean_ctor_set(v___x_2047_, 1, v___x_2046_);
v___x_2048_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(v___x_2008_, v_hasTrace_1913_, v___x_2009_, v_options_1911_, v___x_2011_, v___y_2039_, v___f_2007_, v___x_2047_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
return v___x_2048_;
}
v___jp_2049_:
{
lean_object* v___x_2053_; 
v___x_2053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2053_, 0, v_a_2052_);
v___y_2038_ = v___y_2050_;
v___y_2039_ = v___y_2051_;
v_a_2040_ = v___x_2053_;
goto v___jp_2037_;
}
v___jp_2054_:
{
lean_object* v___x_2058_; 
v___x_2058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2058_, 0, v_a_2057_);
v___y_2038_ = v___y_2055_;
v___y_2039_ = v___y_2056_;
v_a_2040_ = v___x_2058_;
goto v___jp_2037_;
}
v___jp_2059_:
{
lean_object* v___x_2060_; lean_object* v_a_2061_; lean_object* v___x_2062_; uint8_t v___x_2063_; 
v___x_2060_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(v_a_1908_);
v_a_2061_ = lean_ctor_get(v___x_2060_, 0);
lean_inc(v_a_2061_);
lean_dec_ref(v___x_2060_);
v___x_2062_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2063_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_options_1911_, v___x_2062_);
if (v___x_2063_ == 0)
{
lean_object* v___x_2064_; lean_object* v___x_2065_; 
v___x_2064_ = lean_io_mono_nanos_now();
lean_inc(v_indName_1904_);
v___x_2065_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2065_) == 0)
{
lean_object* v_a_2066_; 
v_a_2066_ = lean_ctor_get(v___x_2065_, 0);
lean_inc(v_a_2066_);
lean_dec_ref_known(v___x_2065_, 1);
if (lean_obj_tag(v_a_2066_) == 5)
{
lean_object* v_val_2067_; uint8_t v_isRec_2068_; 
v_val_2067_ = lean_ctor_get(v_a_2066_, 0);
lean_inc_ref(v_val_2067_);
lean_dec_ref_known(v_a_2066_, 1);
v_isRec_2068_ = lean_ctor_get_uint8(v_val_2067_, sizeof(void*)*6);
if (v_isRec_2068_ == 0)
{
lean_object* v___x_2069_; 
lean_dec_ref(v_val_2067_);
lean_dec(v_indName_1904_);
v___x_2069_ = lean_box(0);
v___y_2028_ = v___x_2064_;
v___y_2029_ = v_a_2061_;
v_a_2030_ = v___x_2069_;
goto v___jp_2027_;
}
else
{
lean_object* v_toConstantVal_2070_; lean_object* v_numParams_2071_; lean_object* v_all_2072_; lean_object* v_numNested_2073_; lean_object* v_type_2074_; lean_object* v___x_2075_; 
v_toConstantVal_2070_ = lean_ctor_get(v_val_2067_, 0);
lean_inc_ref(v_toConstantVal_2070_);
v_numParams_2071_ = lean_ctor_get(v_val_2067_, 1);
lean_inc(v_numParams_2071_);
v_all_2072_ = lean_ctor_get(v_val_2067_, 3);
lean_inc(v_all_2072_);
v_numNested_2073_ = lean_ctor_get(v_val_2067_, 5);
lean_inc(v_numNested_2073_);
lean_dec_ref(v_val_2067_);
v_type_2074_ = lean_ctor_get(v_toConstantVal_2070_, 2);
lean_inc_ref(v_type_2074_);
lean_dec_ref(v_toConstantVal_2070_);
v___x_2075_ = l_Lean_Meta_isPropFormerType(v_type_2074_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2075_) == 0)
{
lean_object* v_a_2076_; uint8_t v___x_2077_; 
v_a_2076_ = lean_ctor_get(v___x_2075_, 0);
lean_inc(v_a_2076_);
lean_dec_ref_known(v___x_2075_, 1);
v___x_2077_ = lean_unbox(v_a_2076_);
lean_dec(v_a_2076_);
if (v___x_2077_ == 0)
{
lean_object* v___x_2078_; 
lean_inc(v_indName_1904_);
v___x_2078_ = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2078_) == 0)
{
lean_object* v_a_2079_; uint8_t v___x_2080_; 
v_a_2079_ = lean_ctor_get(v___x_2078_, 0);
lean_inc(v_a_2079_);
lean_dec_ref_known(v___x_2078_, 1);
v___x_2080_ = lean_unbox(v_a_2079_);
lean_dec(v_a_2079_);
if (v___x_2080_ == 0)
{
lean_object* v___x_2081_; 
lean_dec(v_numNested_2073_);
lean_dec(v_all_2072_);
lean_dec(v_numParams_2071_);
lean_dec(v_indName_1904_);
v___x_2081_ = lean_box(0);
v___y_2028_ = v___x_2064_;
v___y_2029_ = v_a_2061_;
v_a_2030_ = v___x_2081_;
goto v___jp_2027_;
}
else
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; 
lean_inc_n(v_indName_1904_, 2);
v___x_2082_ = l_Lean_mkRecName(v_indName_1904_);
v___x_2083_ = l_Lean_mkBelowName(v_indName_1904_);
lean_inc(v___x_2083_);
lean_inc(v_numParams_2071_);
lean_inc(v___x_2082_);
v___x_2084_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v___x_2082_, v_numParams_2071_, v___x_2083_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2084_) == 0)
{
lean_object* v___x_2085_; lean_object* v___x_2086_; uint8_t v___x_2087_; 
lean_dec_ref_known(v___x_2084_, 1);
v___x_2085_ = lean_unsigned_to_nat(0u);
v___x_2086_ = l_List_get_x21Internal___redArg(v___x_1914_, v_all_2072_, v___x_2085_);
lean_dec(v_all_2072_);
v___x_2087_ = lean_name_eq(v___x_2086_, v_indName_1904_);
lean_dec(v_indName_1904_);
lean_dec(v___x_2086_);
if (v___x_2087_ == 0)
{
lean_object* v___x_2088_; 
lean_dec(v___x_2083_);
lean_dec(v___x_2082_);
lean_dec(v_numNested_2073_);
lean_dec(v_numParams_2071_);
v___x_2088_ = lean_box(0);
v___y_2028_ = v___x_2064_;
v___y_2029_ = v_a_2061_;
v_a_2030_ = v___x_2088_;
goto v___jp_2027_;
}
else
{
lean_object* v___x_2089_; lean_object* v___x_2090_; 
v___x_2089_ = lean_box(0);
v___x_2090_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_numNested_2073_, v___x_2082_, v___x_2083_, v_numParams_2071_, v___x_2085_, v___x_2089_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
lean_dec(v_numNested_2073_);
if (lean_ptr_tag(v___x_2090_) == 0)
{
lean_dec_ref_known(v___x_2090_, 1);
v___y_2028_ = v___x_2064_;
v___y_2029_ = v_a_2061_;
v_a_2030_ = v___x_2089_;
goto v___jp_2027_;
}
else
{
lean_object* v_a_2091_; 
v_a_2091_ = lean_ctor_get(v___x_2090_, 0);
lean_inc(v_a_2091_);
lean_dec_ref_known(v___x_2090_, 1);
v___y_2033_ = v___x_2064_;
v___y_2034_ = v_a_2061_;
v_a_2035_ = v_a_2091_;
goto v___jp_2032_;
}
}
}
else
{
lean_object* v_a_2092_; 
lean_dec(v___x_2083_);
lean_dec(v___x_2082_);
lean_dec(v_numNested_2073_);
lean_dec(v_all_2072_);
lean_dec(v_numParams_2071_);
lean_dec(v_indName_1904_);
v_a_2092_ = lean_ctor_get(v___x_2084_, 0);
lean_inc(v_a_2092_);
lean_dec_ref_known(v___x_2084_, 1);
v___y_2033_ = v___x_2064_;
v___y_2034_ = v_a_2061_;
v_a_2035_ = v_a_2092_;
goto v___jp_2032_;
}
}
}
else
{
lean_object* v_a_2093_; 
lean_dec(v_numNested_2073_);
lean_dec(v_all_2072_);
lean_dec(v_numParams_2071_);
lean_dec(v_indName_1904_);
v_a_2093_ = lean_ctor_get(v___x_2078_, 0);
lean_inc(v_a_2093_);
lean_dec_ref_known(v___x_2078_, 1);
v___y_2033_ = v___x_2064_;
v___y_2034_ = v_a_2061_;
v_a_2035_ = v_a_2093_;
goto v___jp_2032_;
}
}
else
{
lean_object* v___x_2094_; 
lean_dec(v_numNested_2073_);
lean_dec(v_all_2072_);
lean_dec(v_numParams_2071_);
lean_dec(v_indName_1904_);
v___x_2094_ = lean_box(0);
v___y_2028_ = v___x_2064_;
v___y_2029_ = v_a_2061_;
v_a_2030_ = v___x_2094_;
goto v___jp_2027_;
}
}
else
{
lean_object* v_a_2095_; 
lean_dec(v_numNested_2073_);
lean_dec(v_all_2072_);
lean_dec(v_numParams_2071_);
lean_dec(v_indName_1904_);
v_a_2095_ = lean_ctor_get(v___x_2075_, 0);
lean_inc(v_a_2095_);
lean_dec_ref_known(v___x_2075_, 1);
v___y_2033_ = v___x_2064_;
v___y_2034_ = v_a_2061_;
v_a_2035_ = v_a_2095_;
goto v___jp_2032_;
}
}
}
else
{
lean_object* v___x_2096_; 
lean_dec(v_a_2066_);
lean_dec(v_indName_1904_);
v___x_2096_ = lean_box(0);
v___y_2028_ = v___x_2064_;
v___y_2029_ = v_a_2061_;
v_a_2030_ = v___x_2096_;
goto v___jp_2027_;
}
}
else
{
lean_object* v_a_2097_; 
lean_dec(v_indName_1904_);
v_a_2097_ = lean_ctor_get(v___x_2065_, 0);
lean_inc(v_a_2097_);
lean_dec_ref_known(v___x_2065_, 1);
v___y_2033_ = v___x_2064_;
v___y_2034_ = v_a_2061_;
v_a_2035_ = v_a_2097_;
goto v___jp_2032_;
}
}
else
{
lean_object* v___x_2098_; lean_object* v___x_2099_; 
v___x_2098_ = lean_io_get_num_heartbeats();
lean_inc(v_indName_1904_);
v___x_2099_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2099_) == 0)
{
lean_object* v_a_2100_; 
v_a_2100_ = lean_ctor_get(v___x_2099_, 0);
lean_inc(v_a_2100_);
lean_dec_ref_known(v___x_2099_, 1);
if (lean_obj_tag(v_a_2100_) == 5)
{
lean_object* v_val_2101_; uint8_t v_isRec_2102_; 
v_val_2101_ = lean_ctor_get(v_a_2100_, 0);
lean_inc_ref(v_val_2101_);
lean_dec_ref_known(v_a_2100_, 1);
v_isRec_2102_ = lean_ctor_get_uint8(v_val_2101_, sizeof(void*)*6);
if (v_isRec_2102_ == 0)
{
lean_object* v___x_2103_; 
lean_dec_ref(v_val_2101_);
lean_dec(v_indName_1904_);
v___x_2103_ = lean_box(0);
v___y_2050_ = v___x_2098_;
v___y_2051_ = v_a_2061_;
v_a_2052_ = v___x_2103_;
goto v___jp_2049_;
}
else
{
lean_object* v_toConstantVal_2104_; lean_object* v_numParams_2105_; lean_object* v_all_2106_; lean_object* v_numNested_2107_; lean_object* v_type_2108_; lean_object* v___x_2109_; 
v_toConstantVal_2104_ = lean_ctor_get(v_val_2101_, 0);
lean_inc_ref(v_toConstantVal_2104_);
v_numParams_2105_ = lean_ctor_get(v_val_2101_, 1);
lean_inc(v_numParams_2105_);
v_all_2106_ = lean_ctor_get(v_val_2101_, 3);
lean_inc(v_all_2106_);
v_numNested_2107_ = lean_ctor_get(v_val_2101_, 5);
lean_inc(v_numNested_2107_);
lean_dec_ref(v_val_2101_);
v_type_2108_ = lean_ctor_get(v_toConstantVal_2104_, 2);
lean_inc_ref(v_type_2108_);
lean_dec_ref(v_toConstantVal_2104_);
v___x_2109_ = l_Lean_Meta_isPropFormerType(v_type_2108_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2109_) == 0)
{
lean_object* v_a_2110_; uint8_t v___x_2111_; 
v_a_2110_ = lean_ctor_get(v___x_2109_, 0);
lean_inc(v_a_2110_);
lean_dec_ref_known(v___x_2109_, 1);
v___x_2111_ = lean_unbox(v_a_2110_);
lean_dec(v_a_2110_);
if (v___x_2111_ == 0)
{
lean_object* v___x_2112_; 
lean_inc(v_indName_1904_);
v___x_2112_ = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2112_) == 0)
{
lean_object* v_a_2113_; uint8_t v___x_2114_; 
v_a_2113_ = lean_ctor_get(v___x_2112_, 0);
lean_inc(v_a_2113_);
lean_dec_ref_known(v___x_2112_, 1);
v___x_2114_ = lean_unbox(v_a_2113_);
lean_dec(v_a_2113_);
if (v___x_2114_ == 0)
{
lean_object* v___x_2115_; 
lean_dec(v_numNested_2107_);
lean_dec(v_all_2106_);
lean_dec(v_numParams_2105_);
lean_dec(v_indName_1904_);
v___x_2115_ = lean_box(0);
v___y_2050_ = v___x_2098_;
v___y_2051_ = v_a_2061_;
v_a_2052_ = v___x_2115_;
goto v___jp_2049_;
}
else
{
lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; 
lean_inc_n(v_indName_1904_, 2);
v___x_2116_ = l_Lean_mkRecName(v_indName_1904_);
v___x_2117_ = l_Lean_mkBelowName(v_indName_1904_);
lean_inc(v___x_2117_);
lean_inc(v_numParams_2105_);
lean_inc(v___x_2116_);
v___x_2118_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec(v___x_2116_, v_numParams_2105_, v___x_2117_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
if (lean_ptr_tag(v___x_2118_) == 0)
{
lean_object* v___x_2119_; lean_object* v___x_2120_; uint8_t v___x_2121_; 
lean_dec_ref_known(v___x_2118_, 1);
v___x_2119_ = lean_unsigned_to_nat(0u);
v___x_2120_ = l_List_get_x21Internal___redArg(v___x_1914_, v_all_2106_, v___x_2119_);
lean_dec(v_all_2106_);
v___x_2121_ = lean_name_eq(v___x_2120_, v_indName_1904_);
lean_dec(v_indName_1904_);
lean_dec(v___x_2120_);
if (v___x_2121_ == 0)
{
lean_object* v___x_2122_; 
lean_dec(v___x_2117_);
lean_dec(v___x_2116_);
lean_dec(v_numNested_2107_);
lean_dec(v_numParams_2105_);
v___x_2122_ = lean_box(0);
v___y_2050_ = v___x_2098_;
v___y_2051_ = v_a_2061_;
v_a_2052_ = v___x_2122_;
goto v___jp_2049_;
}
else
{
lean_object* v___x_2123_; lean_object* v___x_2124_; 
v___x_2123_ = lean_box(0);
v___x_2124_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_numNested_2107_, v___x_2116_, v___x_2117_, v_numParams_2105_, v___x_2119_, v___x_2123_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_);
lean_dec(v_numNested_2107_);
if (lean_ptr_tag(v___x_2124_) == 0)
{
lean_dec_ref_known(v___x_2124_, 1);
v___y_2050_ = v___x_2098_;
v___y_2051_ = v_a_2061_;
v_a_2052_ = v___x_2123_;
goto v___jp_2049_;
}
else
{
lean_object* v_a_2125_; 
v_a_2125_ = lean_ctor_get(v___x_2124_, 0);
lean_inc(v_a_2125_);
lean_dec_ref_known(v___x_2124_, 1);
v___y_2055_ = v___x_2098_;
v___y_2056_ = v_a_2061_;
v_a_2057_ = v_a_2125_;
goto v___jp_2054_;
}
}
}
else
{
lean_object* v_a_2126_; 
lean_dec(v___x_2117_);
lean_dec(v___x_2116_);
lean_dec(v_numNested_2107_);
lean_dec(v_all_2106_);
lean_dec(v_numParams_2105_);
lean_dec(v_indName_1904_);
v_a_2126_ = lean_ctor_get(v___x_2118_, 0);
lean_inc(v_a_2126_);
lean_dec_ref_known(v___x_2118_, 1);
v___y_2055_ = v___x_2098_;
v___y_2056_ = v_a_2061_;
v_a_2057_ = v_a_2126_;
goto v___jp_2054_;
}
}
}
else
{
lean_object* v_a_2127_; 
lean_dec(v_numNested_2107_);
lean_dec(v_all_2106_);
lean_dec(v_numParams_2105_);
lean_dec(v_indName_1904_);
v_a_2127_ = lean_ctor_get(v___x_2112_, 0);
lean_inc(v_a_2127_);
lean_dec_ref_known(v___x_2112_, 1);
v___y_2055_ = v___x_2098_;
v___y_2056_ = v_a_2061_;
v_a_2057_ = v_a_2127_;
goto v___jp_2054_;
}
}
else
{
lean_object* v___x_2128_; 
lean_dec(v_numNested_2107_);
lean_dec(v_all_2106_);
lean_dec(v_numParams_2105_);
lean_dec(v_indName_1904_);
v___x_2128_ = lean_box(0);
v___y_2050_ = v___x_2098_;
v___y_2051_ = v_a_2061_;
v_a_2052_ = v___x_2128_;
goto v___jp_2049_;
}
}
else
{
lean_object* v_a_2129_; 
lean_dec(v_numNested_2107_);
lean_dec(v_all_2106_);
lean_dec(v_numParams_2105_);
lean_dec(v_indName_1904_);
v_a_2129_ = lean_ctor_get(v___x_2109_, 0);
lean_inc(v_a_2129_);
lean_dec_ref_known(v___x_2109_, 1);
v___y_2055_ = v___x_2098_;
v___y_2056_ = v_a_2061_;
v_a_2057_ = v_a_2129_;
goto v___jp_2054_;
}
}
}
else
{
lean_object* v___x_2130_; 
lean_dec(v_a_2100_);
lean_dec(v_indName_1904_);
v___x_2130_ = lean_box(0);
v___y_2050_ = v___x_2098_;
v___y_2051_ = v_a_2061_;
v_a_2052_ = v___x_2130_;
goto v___jp_2049_;
}
}
else
{
lean_object* v_a_2131_; 
lean_dec(v_indName_1904_);
v_a_2131_ = lean_ctor_get(v___x_2099_, 0);
lean_inc(v_a_2131_);
lean_dec_ref_known(v___x_2099_, 1);
v___y_2055_ = v___x_2098_;
v___y_2056_ = v_a_2061_;
v_a_2057_ = v_a_2131_;
goto v___jp_2054_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkBelow___boxed(lean_object* v_indName_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_){
_start:
{
lean_object* v_res_2232_; 
v_res_2232_ = l_Lean_mkBelow(v_indName_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_);
lean_dec(v_a_2230_);
lean_dec_ref(v_a_2229_);
lean_dec(v_a_2228_);
lean_dec_ref(v_a_2227_);
return v_res_2232_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1(lean_object* v_upperBound_2233_, lean_object* v___x_2234_, lean_object* v___x_2235_, lean_object* v___x_2236_, lean_object* v_inst_2237_, lean_object* v_R_2238_, lean_object* v_a_2239_, lean_object* v_b_2240_, lean_object* v_c_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_){
_start:
{
lean_object* v___x_2247_; 
v___x_2247_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___redArg(v_upperBound_2233_, v___x_2234_, v___x_2235_, v___x_2236_, v_a_2239_, v_b_2240_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_);
return v___x_2247_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1___boxed(lean_object* v_upperBound_2248_, lean_object* v___x_2249_, lean_object* v___x_2250_, lean_object* v___x_2251_, lean_object* v_inst_2252_, lean_object* v_R_2253_, lean_object* v_a_2254_, lean_object* v_b_2255_, lean_object* v_c_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_){
_start:
{
lean_object* v_res_2262_; 
v_res_2262_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBelow_spec__1(v_upperBound_2248_, v___x_2249_, v___x_2250_, v___x_2251_, v_inst_2252_, v_R_2253_, v_a_2254_, v_b_2255_, v_c_2256_, v___y_2257_, v___y_2258_, v___y_2259_, v___y_2260_);
lean_dec(v___y_2260_);
lean_dec_ref(v___y_2259_);
lean_dec(v___y_2258_);
lean_dec_ref(v___y_2257_);
lean_dec(v_upperBound_2248_);
return v_res_2262_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5(lean_object* v_00_u03b1_2263_, lean_object* v_x_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_){
_start:
{
lean_object* v___x_2270_; 
v___x_2270_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___redArg(v_x_2264_);
return v___x_2270_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5___boxed(lean_object* v_00_u03b1_2271_, lean_object* v_x_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_){
_start:
{
lean_object* v_res_2278_; 
v_res_2278_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4_spec__5(v_00_u03b1_2271_, v_x_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_);
lean_dec(v___y_2276_);
lean_dec_ref(v___y_2275_);
lean_dec(v___y_2274_);
lean_dec_ref(v___y_2273_);
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__1(lean_object* v_a_2279_, lean_object* v_a_2280_){
_start:
{
if (!lean_is_scalar(v_a_2279_))
{
lean_object* v_head_2282_; lean_object* v_tail_2283_; lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2292_; 
v_head_2282_ = lean_ctor_get(v_a_2279_, 0);
v_tail_2283_ = lean_ctor_get(v_a_2279_, 1);
v_isSharedCheck_2292_ = !lean_is_exclusive(v_a_2279_);
if (v_isSharedCheck_2292_ == 0)
{
v___x_2285_ = v_a_2279_;
v_isShared_2286_ = v_isSharedCheck_2292_;
goto v_resetjp_2284_;
}
else
{
lean_inc(v_tail_2283_);
lean_inc(v_head_2282_);
lean_dec(v_a_2279_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2292_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
lean_object* v___x_2287_; lean_object* v___x_2289_; 
v___x_2287_ = l_Lean_MessageData_ofExpr(v_head_2282_);
if (v_isShared_2286_ == 0)
{
lean_ctor_set(v___x_2285_, 1, v_a_2280_);
lean_ctor_set(v___x_2285_, 0, v___x_2287_);
v___x_2289_ = v___x_2285_;
goto v_reusejp_2288_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v___x_2287_);
lean_ctor_set(v_reuseFailAlloc_2291_, 1, v_a_2280_);
v___x_2289_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2288_;
}
v_reusejp_2288_:
{
v_a_2279_ = v_tail_2283_;
v_a_2280_ = v___x_2289_;
goto _start;
}
}
}
else
{
lean_object* v___x_2281_; 
v___x_2281_ = l_List_reverse___redArg(v_a_2280_);
return v___x_2281_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0_spec__1(lean_object* v_xs_2293_, lean_object* v_v_2294_, lean_object* v_i_2295_){
_start:
{
lean_object* v___x_2296_; uint8_t v___x_2297_; 
v___x_2296_ = lean_array_get_size(v_xs_2293_);
v___x_2297_ = lean_nat_dec_lt(v_i_2295_, v___x_2296_);
if (v___x_2297_ == 0)
{
lean_object* v___x_2298_; 
lean_dec(v_i_2295_);
v___x_2298_ = lean_box(0);
return v___x_2298_;
}
else
{
lean_object* v___x_2299_; uint8_t v___x_2300_; 
v___x_2299_ = lean_array_fget_borrowed(v_xs_2293_, v_i_2295_);
v___x_2300_ = lean_expr_eqv(v___x_2299_, v_v_2294_);
if (v___x_2300_ == 0)
{
lean_object* v___x_2301_; lean_object* v___x_2302_; 
v___x_2301_ = lean_unsigned_to_nat(1u);
v___x_2302_ = lean_nat_add(v_i_2295_, v___x_2301_);
lean_dec(v_i_2295_);
v_i_2295_ = v___x_2302_;
goto _start;
}
else
{
lean_object* v___x_2304_; 
v___x_2304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2304_, 0, v_i_2295_);
return v___x_2304_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0_spec__1___boxed(lean_object* v_xs_2305_, lean_object* v_v_2306_, lean_object* v_i_2307_){
_start:
{
lean_object* v_res_2308_; 
v_res_2308_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0_spec__1(v_xs_2305_, v_v_2306_, v_i_2307_);
lean_dec_ref(v_v_2306_);
lean_dec_ref(v_xs_2305_);
return v_res_2308_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0(lean_object* v_xs_2309_, lean_object* v_v_2310_){
_start:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2311_ = lean_unsigned_to_nat(0u);
v___x_2312_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0_spec__1(v_xs_2309_, v_v_2310_, v___x_2311_);
return v___x_2312_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0___boxed(lean_object* v_xs_2313_, lean_object* v_v_2314_){
_start:
{
lean_object* v_res_2315_; 
v_res_2315_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0(v_xs_2313_, v_v_2314_);
lean_dec_ref(v_v_2314_);
lean_dec_ref(v_xs_2313_);
return v_res_2315_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0(lean_object* v_xs_2316_, lean_object* v_v_2317_){
_start:
{
lean_object* v___x_2318_; 
v___x_2318_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0_spec__0(v_xs_2316_, v_v_2317_);
if (!lean_is_scalar(v___x_2318_))
{
lean_object* v_val_2320_; lean_object* v___x_2322_; uint8_t v_isShared_2323_; uint8_t v_isSharedCheck_2327_; 
v_val_2320_ = lean_ctor_get(v___x_2318_, 0);
v_isSharedCheck_2327_ = !lean_is_exclusive(v___x_2318_);
if (v_isSharedCheck_2327_ == 0)
{
v___x_2322_ = v___x_2318_;
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
else
{
lean_inc(v_val_2320_);
lean_dec(v___x_2318_);
v___x_2322_ = lean_box(0);
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
v_resetjp_2321_:
{
lean_object* v___x_2325_; 
if (v_isShared_2323_ == 0)
{
v___x_2325_ = v___x_2322_;
goto v_reusejp_2324_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v_val_2320_);
v___x_2325_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2324_;
}
v_reusejp_2324_:
{
return v___x_2325_;
}
}
}
else
{
lean_object* v___x_2319_; 
v___x_2319_ = lean_box(0);
return v___x_2319_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0___boxed(lean_object* v_xs_2328_, lean_object* v_v_2329_){
_start:
{
lean_object* v_res_2330_; 
v_res_2330_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0(v_xs_2328_, v_v_2329_);
lean_dec_ref(v_v_2329_);
lean_dec_ref(v_xs_2328_);
return v_res_2330_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__1(void){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; 
v___x_2332_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__0));
v___x_2333_ = l_Lean_stringToMessageData(v___x_2332_);
return v___x_2333_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__3(void){
_start:
{
lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2335_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__2));
v___x_2336_ = l_Lean_stringToMessageData(v___x_2335_);
return v___x_2336_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__0___boxed(lean_object* v_prods_2337_, lean_object* v_rlvl_2338_, lean_object* v_motives_2339_, lean_object* v_belows_2340_, lean_object* v_fs_2341_, lean_object* v_minor__type_2342_, lean_object* v_tail_2343_, lean_object* v___x_2344_, lean_object* v___x_2345_, lean_object* v___x_2346_, lean_object* v_arg_x27_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_){
_start:
{
uint8_t v___x_1424__boxed_2353_; uint8_t v___x_1425__boxed_2354_; uint8_t v___x_1426__boxed_2355_; lean_object* v_res_2356_; 
v___x_1424__boxed_2353_ = lean_unbox(v___x_2344_);
v___x_1425__boxed_2354_ = lean_unbox(v___x_2345_);
v___x_1426__boxed_2355_ = lean_unbox(v___x_2346_);
v_res_2356_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__0(v_prods_2337_, v_rlvl_2338_, v_motives_2339_, v_belows_2340_, v_fs_2341_, v_minor__type_2342_, v_tail_2343_, v___x_1424__boxed_2353_, v___x_1425__boxed_2354_, v___x_1426__boxed_2355_, v_arg_x27_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
lean_dec(v___y_2351_);
lean_dec_ref(v___y_2350_);
lean_dec(v___y_2349_);
lean_dec_ref(v___y_2348_);
return v_res_2356_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1(lean_object* v_motives_2357_, lean_object* v_head_2358_, lean_object* v___x_2359_, lean_object* v_belows_2360_, lean_object* v_prods_2361_, lean_object* v_rlvl_2362_, lean_object* v_fs_2363_, lean_object* v_minor__type_2364_, lean_object* v_tail_2365_, lean_object* v_arg__args_2366_, lean_object* v_arg__type_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_){
_start:
{
lean_object* v_arg__type__fn_2374_; lean_object* v_arg__type__args_2375_; lean_object* v___x_2412_; uint8_t v___x_2413_; 
v___x_2412_ = l_Lean_Expr_getAppFn(v_arg__type_2367_);
v___x_2413_ = l_Lean_Expr_isApp(v_arg__type_2367_);
if (v___x_2413_ == 0)
{
lean_object* v___x_2414_; 
v___x_2414_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0));
v_arg__type__fn_2374_ = v___x_2412_;
v_arg__type__args_2375_ = v___x_2414_;
goto v___jp_2373_;
}
else
{
lean_object* v___x_2415_; lean_object* v___x_2416_; 
v___x_2415_ = l_Lean_Expr_getAppNumArgs(v_arg__type_2367_);
v___x_2416_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2415_, v_arg__type_2367_);
lean_dec(v___x_2415_);
v_arg__type__fn_2374_ = v___x_2412_;
v_arg__type__args_2375_ = v___x_2416_;
goto v___jp_2373_;
}
v___jp_2373_:
{
lean_object* v___x_2376_; 
v___x_2376_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0(v_motives_2357_, v_arg__type__fn_2374_);
lean_dec_ref(v_arg__type__fn_2374_);
if (lean_obj_tag(v___x_2376_) == 1)
{
lean_object* v_val_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; 
v_val_2377_ = lean_ctor_get(v___x_2376_, 0);
lean_inc(v_val_2377_);
lean_dec_ref_known(v___x_2376_, 1);
v___x_2378_ = l_Lean_Expr_fvarId_x21(v_head_2358_);
lean_dec_ref(v_head_2358_);
v___x_2379_ = l_Lean_FVarId_getUserName___redArg(v___x_2378_, v___y_2368_, v___y_2370_, v___y_2371_);
if (lean_ptr_tag(v___x_2379_) == 0)
{
lean_object* v_a_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; 
v_a_2380_ = lean_ctor_get(v___x_2379_, 0);
lean_inc(v_a_2380_);
lean_dec_ref_known(v___x_2379_, 1);
v___x_2381_ = lean_array_get_borrowed(v___x_2359_, v_belows_2360_, v_val_2377_);
lean_dec(v_val_2377_);
lean_inc(v___x_2381_);
v___x_2382_ = l_Lean_mkAppN(v___x_2381_, v_arg__type__args_2375_);
lean_dec_ref(v_arg__type__args_2375_);
v___x_2383_ = l_Lean_Meta_mkPProd(v_arg__type_2367_, v___x_2382_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
if (lean_ptr_tag(v___x_2383_) == 0)
{
lean_object* v_a_2384_; uint8_t v___x_2385_; uint8_t v___x_2386_; uint8_t v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___f_2391_; lean_object* v___x_2392_; 
v_a_2384_ = lean_ctor_get(v___x_2383_, 0);
lean_inc(v_a_2384_);
lean_dec_ref_known(v___x_2383_, 1);
v___x_2385_ = 0;
v___x_2386_ = 1;
v___x_2387_ = 1;
v___x_2388_ = lean_box(v___x_2385_);
v___x_2389_ = lean_box(v___x_2386_);
v___x_2390_ = lean_box(v___x_2387_);
v___f_2391_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__0___boxed), 16, 10);
lean_closure_set(v___f_2391_, 0, v_prods_2361_);
lean_closure_set(v___f_2391_, 1, v_rlvl_2362_);
lean_closure_set(v___f_2391_, 2, v_motives_2357_);
lean_closure_set(v___f_2391_, 3, v_belows_2360_);
lean_closure_set(v___f_2391_, 4, v_fs_2363_);
lean_closure_set(v___f_2391_, 5, v_minor__type_2364_);
lean_closure_set(v___f_2391_, 6, v_tail_2365_);
lean_closure_set(v___f_2391_, 7, v___x_2388_);
lean_closure_set(v___f_2391_, 8, v___x_2389_);
lean_closure_set(v___f_2391_, 9, v___x_2390_);
v___x_2392_ = l_Lean_Meta_mkForallFVars(v_arg__args_2366_, v_a_2384_, v___x_2385_, v___x_2386_, v___x_2386_, v___x_2387_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
if (lean_ptr_tag(v___x_2392_) == 0)
{
lean_object* v_a_2393_; lean_object* v___x_2394_; 
v_a_2393_ = lean_ctor_get(v___x_2392_, 0);
lean_inc(v_a_2393_);
lean_dec_ref_known(v___x_2392_, 1);
v___x_2394_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(v_a_2380_, v_a_2393_, v___f_2391_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
return v___x_2394_;
}
else
{
lean_dec_ref(v___f_2391_);
lean_dec(v_a_2380_);
return v___x_2392_;
}
}
else
{
lean_dec(v_a_2380_);
lean_dec(v_tail_2365_);
lean_dec_ref(v_minor__type_2364_);
lean_dec_ref(v_fs_2363_);
lean_dec(v_rlvl_2362_);
lean_dec_ref(v_prods_2361_);
lean_dec_ref(v_belows_2360_);
lean_dec_ref(v_motives_2357_);
return v___x_2383_;
}
}
else
{
lean_object* v_a_2395_; lean_object* v___x_2397_; uint8_t v_isShared_2398_; uint8_t v_isSharedCheck_2402_; 
lean_dec(v_val_2377_);
lean_dec_ref(v_arg__type__args_2375_);
lean_dec_ref(v_arg__type_2367_);
lean_dec(v_tail_2365_);
lean_dec_ref(v_minor__type_2364_);
lean_dec_ref(v_fs_2363_);
lean_dec(v_rlvl_2362_);
lean_dec_ref(v_prods_2361_);
lean_dec_ref(v_belows_2360_);
lean_dec_ref(v_motives_2357_);
v_a_2395_ = lean_ctor_get(v___x_2379_, 0);
v_isSharedCheck_2402_ = !lean_is_exclusive(v___x_2379_);
if (v_isSharedCheck_2402_ == 0)
{
v___x_2397_ = v___x_2379_;
v_isShared_2398_ = v_isSharedCheck_2402_;
goto v_resetjp_2396_;
}
else
{
lean_inc(v_a_2395_);
lean_dec(v___x_2379_);
v___x_2397_ = lean_box(0);
v_isShared_2398_ = v_isSharedCheck_2402_;
goto v_resetjp_2396_;
}
v_resetjp_2396_:
{
lean_object* v___x_2400_; 
if (v_isShared_2398_ == 0)
{
v___x_2400_ = v___x_2397_;
goto v_reusejp_2399_;
}
else
{
lean_object* v_reuseFailAlloc_2401_; 
v_reuseFailAlloc_2401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2401_, 0, v_a_2395_);
v___x_2400_ = v_reuseFailAlloc_2401_;
goto v_reusejp_2399_;
}
v_reusejp_2399_:
{
return v___x_2400_;
}
}
}
}
else
{
lean_object* v___x_2403_; 
lean_dec(v___x_2376_);
lean_dec_ref(v_arg__type__args_2375_);
lean_dec_ref(v_arg__type_2367_);
v___x_2403_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(v_rlvl_2362_, v_motives_2357_, v_belows_2360_, v_fs_2363_, v_minor__type_2364_, v_prods_2361_, v_tail_2365_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
if (lean_ptr_tag(v___x_2403_) == 0)
{
lean_object* v_a_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; uint8_t v___x_2408_; uint8_t v___x_2409_; uint8_t v___x_2410_; lean_object* v___x_2411_; 
v_a_2404_ = lean_ctor_get(v___x_2403_, 0);
lean_inc(v_a_2404_);
lean_dec_ref_known(v___x_2403_, 1);
v___x_2405_ = lean_unsigned_to_nat(1u);
v___x_2406_ = lean_mk_empty_array_with_capacity(v___x_2405_);
v___x_2407_ = lean_array_push(v___x_2406_, v_head_2358_);
v___x_2408_ = 0;
v___x_2409_ = 1;
v___x_2410_ = 1;
v___x_2411_ = l_Lean_Meta_mkLambdaFVars(v___x_2407_, v_a_2404_, v___x_2408_, v___x_2409_, v___x_2408_, v___x_2409_, v___x_2410_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
lean_dec_ref(v___x_2407_);
return v___x_2411_;
}
else
{
lean_dec_ref(v_head_2358_);
return v___x_2403_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1___boxed(lean_object* v_motives_2417_, lean_object* v_head_2418_, lean_object* v___x_2419_, lean_object* v_belows_2420_, lean_object* v_prods_2421_, lean_object* v_rlvl_2422_, lean_object* v_fs_2423_, lean_object* v_minor__type_2424_, lean_object* v_tail_2425_, lean_object* v_arg__args_2426_, lean_object* v_arg__type_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_){
_start:
{
lean_object* v_res_2433_; 
v_res_2433_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1(v_motives_2417_, v_head_2418_, v___x_2419_, v_belows_2420_, v_prods_2421_, v_rlvl_2422_, v_fs_2423_, v_minor__type_2424_, v_tail_2425_, v_arg__args_2426_, v_arg__type_2427_, v___y_2428_, v___y_2429_, v___y_2430_, v___y_2431_);
lean_dec(v___y_2431_);
lean_dec_ref(v___y_2430_);
lean_dec(v___y_2429_);
lean_dec_ref(v___y_2428_);
lean_dec_ref(v_arg__args_2426_);
lean_dec_ref(v___x_2419_);
return v_res_2433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(lean_object* v_rlvl_2434_, lean_object* v_motives_2435_, lean_object* v_belows_2436_, lean_object* v_fs_2437_, lean_object* v_minor__type_2438_, lean_object* v_prods_2439_, lean_object* v_a_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_){
_start:
{
lean_object* v___x_2446_; lean_object* v_minor__type__fn_2448_; lean_object* v_minor__type__args_2449_; lean_object* v___y_2450_; lean_object* v___y_2451_; lean_object* v___y_2452_; lean_object* v___y_2453_; 
v___x_2446_ = l_Lean_instInhabitedExpr;
if (!lean_is_scalar(v_a_2440_))
{
lean_object* v_head_2478_; lean_object* v_tail_2479_; lean_object* v___f_2480_; lean_object* v___x_2481_; 
v_head_2478_ = lean_ctor_get(v_a_2440_, 0);
lean_inc_n(v_head_2478_, 2);
v_tail_2479_ = lean_ctor_get(v_a_2440_, 1);
lean_inc(v_tail_2479_);
lean_dec_ref_known(v_a_2440_, 2);
v___f_2480_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__1___boxed), 16, 9);
lean_closure_set(v___f_2480_, 0, v_motives_2435_);
lean_closure_set(v___f_2480_, 1, v_head_2478_);
lean_closure_set(v___f_2480_, 2, v___x_2446_);
lean_closure_set(v___f_2480_, 3, v_belows_2436_);
lean_closure_set(v___f_2480_, 4, v_prods_2439_);
lean_closure_set(v___f_2480_, 5, v_rlvl_2434_);
lean_closure_set(v___f_2480_, 6, v_fs_2437_);
lean_closure_set(v___f_2480_, 7, v_minor__type_2438_);
lean_closure_set(v___f_2480_, 8, v_tail_2479_);
v___x_2481_ = lean_infer_type(v_head_2478_, v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_);
if (lean_ptr_tag(v___x_2481_) == 0)
{
lean_object* v_a_2482_; uint8_t v___x_2483_; lean_object* v___x_2484_; 
v_a_2482_ = lean_ctor_get(v___x_2481_, 0);
lean_inc(v_a_2482_);
lean_dec_ref_known(v___x_2481_, 1);
v___x_2483_ = 0;
v___x_2484_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_2482_, v___f_2480_, v___x_2483_, v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_);
return v___x_2484_;
}
else
{
lean_dec_ref(v___f_2480_);
return v___x_2481_;
}
}
else
{
lean_object* v___x_2473_; uint8_t v___x_2474_; 
lean_dec_ref(v_belows_2436_);
v___x_2473_ = l_Lean_Expr_getAppFn(v_minor__type_2438_);
v___x_2474_ = l_Lean_Expr_isApp(v_minor__type_2438_);
if (v___x_2474_ == 0)
{
lean_object* v___x_2475_; 
v___x_2475_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0));
v_minor__type__fn_2448_ = v___x_2473_;
v_minor__type__args_2449_ = v___x_2475_;
v___y_2450_ = v_a_2441_;
v___y_2451_ = v_a_2442_;
v___y_2452_ = v_a_2443_;
v___y_2453_ = v_a_2444_;
goto v___jp_2447_;
}
else
{
lean_object* v___x_2476_; lean_object* v___x_2477_; 
v___x_2476_ = l_Lean_Expr_getAppNumArgs(v_minor__type_2438_);
v___x_2477_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2476_, v_minor__type_2438_);
lean_dec(v___x_2476_);
v_minor__type__fn_2448_ = v___x_2473_;
v_minor__type__args_2449_ = v___x_2477_;
v___y_2450_ = v_a_2441_;
v___y_2451_ = v_a_2442_;
v___y_2452_ = v_a_2443_;
v___y_2453_ = v_a_2444_;
goto v___jp_2447_;
}
}
v___jp_2447_:
{
lean_object* v___x_2454_; 
v___x_2454_ = l_Lean_Meta_PProdN_mk(v_rlvl_2434_, v_prods_2439_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_);
if (lean_ptr_tag(v___x_2454_) == 0)
{
lean_object* v_a_2455_; lean_object* v___x_2456_; 
v_a_2455_ = lean_ctor_get(v___x_2454_, 0);
lean_inc(v_a_2455_);
lean_dec_ref_known(v___x_2454_, 1);
v___x_2456_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0(v_motives_2435_, v_minor__type__fn_2448_);
lean_dec_ref(v_minor__type__fn_2448_);
if (lean_obj_tag(v___x_2456_) == 1)
{
lean_object* v_val_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; 
lean_dec_ref(v_minor__type_2438_);
lean_dec_ref(v_motives_2435_);
v_val_2457_ = lean_ctor_get(v___x_2456_, 0);
lean_inc(v_val_2457_);
lean_dec_ref_known(v___x_2456_, 1);
v___x_2458_ = lean_array_get(v___x_2446_, v_fs_2437_, v_val_2457_);
lean_dec(v_val_2457_);
lean_dec_ref(v_fs_2437_);
lean_inc(v_a_2455_);
v___x_2459_ = lean_array_push(v_minor__type__args_2449_, v_a_2455_);
v___x_2460_ = l_Lean_mkAppN(v___x_2458_, v___x_2459_);
lean_dec_ref(v___x_2459_);
v___x_2461_ = l_Lean_Meta_mkPProdMk(v___x_2460_, v_a_2455_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_);
return v___x_2461_;
}
else
{
lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; 
lean_dec(v___x_2456_);
lean_dec(v_a_2455_);
lean_dec_ref(v_minor__type__args_2449_);
lean_dec_ref(v_fs_2437_);
v___x_2462_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__1, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__1_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__1);
v___x_2463_ = l_Lean_MessageData_ofExpr(v_minor__type_2438_);
v___x_2464_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2462_);
lean_ctor_set(v___x_2464_, 1, v___x_2463_);
v___x_2465_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__3, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__3_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___closed__3);
v___x_2466_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2466_, 0, v___x_2464_);
lean_ctor_set(v___x_2466_, 1, v___x_2465_);
v___x_2467_ = lean_array_to_list(v_motives_2435_);
v___x_2468_ = lean_box(0);
v___x_2469_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__1(v___x_2467_, v___x_2468_);
v___x_2470_ = l_Lean_MessageData_ofList(v___x_2469_);
v___x_2471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2466_);
lean_ctor_set(v___x_2471_, 1, v___x_2470_);
v___x_2472_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_2471_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_);
return v___x_2472_;
}
}
else
{
lean_dec_ref(v_minor__type__args_2449_);
lean_dec_ref(v_minor__type__fn_2448_);
lean_dec_ref(v_minor__type_2438_);
lean_dec_ref(v_fs_2437_);
lean_dec_ref(v_motives_2435_);
return v___x_2454_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___lam__0(lean_object* v_prods_2485_, lean_object* v_rlvl_2486_, lean_object* v_motives_2487_, lean_object* v_belows_2488_, lean_object* v_fs_2489_, lean_object* v_minor__type_2490_, lean_object* v_tail_2491_, uint8_t v___x_2492_, uint8_t v___x_2493_, uint8_t v___x_2494_, lean_object* v_arg_x27_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_){
_start:
{
lean_object* v___x_2501_; lean_object* v___x_2502_; 
lean_inc_ref(v_arg_x27_2495_);
v___x_2501_ = lean_array_push(v_prods_2485_, v_arg_x27_2495_);
v___x_2502_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(v_rlvl_2486_, v_motives_2487_, v_belows_2488_, v_fs_2489_, v_minor__type_2490_, v___x_2501_, v_tail_2491_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_);
if (lean_ptr_tag(v___x_2502_) == 0)
{
lean_object* v_a_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; 
v_a_2503_ = lean_ctor_get(v___x_2502_, 0);
lean_inc(v_a_2503_);
lean_dec_ref_known(v___x_2502_, 1);
v___x_2504_ = lean_unsigned_to_nat(1u);
v___x_2505_ = lean_mk_empty_array_with_capacity(v___x_2504_);
v___x_2506_ = lean_array_push(v___x_2505_, v_arg_x27_2495_);
v___x_2507_ = l_Lean_Meta_mkLambdaFVars(v___x_2506_, v_a_2503_, v___x_2492_, v___x_2493_, v___x_2492_, v___x_2493_, v___x_2494_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_);
lean_dec_ref(v___x_2506_);
return v___x_2507_;
}
else
{
lean_dec_ref(v_arg_x27_2495_);
return v___x_2502_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go___boxed(lean_object* v_rlvl_2508_, lean_object* v_motives_2509_, lean_object* v_belows_2510_, lean_object* v_fs_2511_, lean_object* v_minor__type_2512_, lean_object* v_prods_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_){
_start:
{
lean_object* v_res_2520_; 
v_res_2520_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(v_rlvl_2508_, v_motives_2509_, v_belows_2510_, v_fs_2511_, v_minor__type_2512_, v_prods_2513_, v_a_2514_, v_a_2515_, v_a_2516_, v_a_2517_, v_a_2518_);
lean_dec(v_a_2518_);
lean_dec_ref(v_a_2517_);
lean_dec(v_a_2516_);
lean_dec_ref(v_a_2515_);
return v_res_2520_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0(lean_object* v_rlvl_2521_, lean_object* v_motives_2522_, lean_object* v_belows_2523_, lean_object* v_fs_2524_, lean_object* v_minor__args_2525_, lean_object* v_minor__type_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_){
_start:
{
lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2532_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0));
v___x_2533_ = lean_array_to_list(v_minor__args_2525_);
v___x_2534_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go(v_rlvl_2521_, v_motives_2522_, v_belows_2523_, v_fs_2524_, v_minor__type_2526_, v___x_2532_, v___x_2533_, v___y_2527_, v___y_2528_, v___y_2529_, v___y_2530_);
return v___x_2534_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0___boxed(lean_object* v_rlvl_2535_, lean_object* v_motives_2536_, lean_object* v_belows_2537_, lean_object* v_fs_2538_, lean_object* v_minor__args_2539_, lean_object* v_minor__type_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_){
_start:
{
lean_object* v_res_2546_; 
v_res_2546_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0(v_rlvl_2535_, v_motives_2536_, v_belows_2537_, v_fs_2538_, v_minor__args_2539_, v_minor__type_2540_, v___y_2541_, v___y_2542_, v___y_2543_, v___y_2544_);
lean_dec(v___y_2544_);
lean_dec_ref(v___y_2543_);
lean_dec(v___y_2542_);
lean_dec_ref(v___y_2541_);
return v_res_2546_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise(lean_object* v_rlvl_2547_, lean_object* v_motives_2548_, lean_object* v_belows_2549_, lean_object* v_fs_2550_, lean_object* v_minorType_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_){
_start:
{
lean_object* v___f_2557_; uint8_t v___x_2558_; lean_object* v___x_2559_; 
v___f_2557_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___lam__0___boxed), 11, 4);
lean_closure_set(v___f_2557_, 0, v_rlvl_2547_);
lean_closure_set(v___f_2557_, 1, v_motives_2548_);
lean_closure_set(v___f_2557_, 2, v_belows_2549_);
lean_closure_set(v___f_2557_, 3, v_fs_2550_);
v___x_2558_ = 0;
v___x_2559_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_minorType_2551_, v___f_2557_, v___x_2558_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_);
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise___boxed(lean_object* v_rlvl_2560_, lean_object* v_motives_2561_, lean_object* v_belows_2562_, lean_object* v_fs_2563_, lean_object* v_minorType_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_){
_start:
{
lean_object* v_res_2570_; 
v_res_2570_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise(v_rlvl_2560_, v_motives_2561_, v_belows_2562_, v_fs_2563_, v_minorType_2564_, v_a_2565_, v_a_2566_, v_a_2567_, v_a_2568_);
lean_dec(v_a_2568_);
lean_dec_ref(v_a_2567_);
lean_dec(v_a_2566_);
lean_dec_ref(v_a_2565_);
return v_res_2570_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0(lean_object* v_msg_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_){
_start:
{
lean_object* v___f_2577_; lean_object* v___x_29309__overap_2578_; lean_object* v___x_2579_; 
v___f_2577_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__2___closed__0));
v___x_29309__overap_2578_ = lean_panic_fn_borrowed(v___f_2577_, v_msg_2571_);
lean_inc(v___y_2575_);
lean_inc_ref(v___y_2574_);
lean_inc(v___y_2573_);
lean_inc_ref(v___y_2572_);
v___x_2579_ = lean_apply_5(v___x_29309__overap_2578_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_, lean_box(0));
return v___x_2579_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0___boxed(lean_object* v_msg_2580_, lean_object* v___y_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_){
_start:
{
lean_object* v_res_2586_; 
v_res_2586_ = l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0(v_msg_2580_, v___y_2581_, v___y_2582_, v___y_2583_, v___y_2584_);
lean_dec(v___y_2584_);
lean_dec_ref(v___y_2583_);
lean_dec(v___y_2582_);
lean_dec_ref(v___y_2581_);
return v_res_2586_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg(lean_object* v_e_2587_, lean_object* v___y_2588_){
_start:
{
uint8_t v___x_2590_; 
v___x_2590_ = l_Lean_Expr_hasMVar(v_e_2587_);
if (v___x_2590_ == 0)
{
lean_object* v___x_2591_; 
v___x_2591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2591_, 0, v_e_2587_);
return v___x_2591_;
}
else
{
lean_object* v___x_2592_; lean_object* v_mctx_2593_; lean_object* v___x_2594_; lean_object* v_fst_2595_; lean_object* v_snd_2596_; lean_object* v___x_2597_; lean_object* v_cache_2598_; lean_object* v_zetaDeltaFVarIds_2599_; lean_object* v_postponed_2600_; lean_object* v_diag_2601_; lean_object* v___x_2603_; uint8_t v_isShared_2604_; uint8_t v_isSharedCheck_2610_; 
v___x_2592_ = lean_st_ref_get(v___y_2588_);
v_mctx_2593_ = lean_ctor_get(v___x_2592_, 0);
lean_inc_ref(v_mctx_2593_);
lean_dec(v___x_2592_);
v___x_2594_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2587_, v_mctx_2593_);
v_fst_2595_ = lean_ctor_get(v___x_2594_, 0);
lean_inc(v_fst_2595_);
v_snd_2596_ = lean_ctor_get(v___x_2594_, 1);
lean_inc(v_snd_2596_);
lean_dec_ref(v___x_2594_);
v___x_2597_ = lean_st_ref_take(v___y_2588_);
v_cache_2598_ = lean_ctor_get(v___x_2597_, 1);
v_zetaDeltaFVarIds_2599_ = lean_ctor_get(v___x_2597_, 2);
v_postponed_2600_ = lean_ctor_get(v___x_2597_, 3);
v_diag_2601_ = lean_ctor_get(v___x_2597_, 4);
v_isSharedCheck_2610_ = !lean_is_exclusive(v___x_2597_);
if (v_isSharedCheck_2610_ == 0)
{
lean_object* v_unused_2611_; 
v_unused_2611_ = lean_ctor_get(v___x_2597_, 0);
lean_dec(v_unused_2611_);
v___x_2603_ = v___x_2597_;
v_isShared_2604_ = v_isSharedCheck_2610_;
goto v_resetjp_2602_;
}
else
{
lean_inc(v_diag_2601_);
lean_inc(v_postponed_2600_);
lean_inc(v_zetaDeltaFVarIds_2599_);
lean_inc(v_cache_2598_);
lean_dec(v___x_2597_);
v___x_2603_ = lean_box(0);
v_isShared_2604_ = v_isSharedCheck_2610_;
goto v_resetjp_2602_;
}
v_resetjp_2602_:
{
lean_object* v___x_2606_; 
if (v_isShared_2604_ == 0)
{
lean_ctor_set(v___x_2603_, 0, v_snd_2596_);
v___x_2606_ = v___x_2603_;
goto v_reusejp_2605_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v_snd_2596_);
lean_ctor_set(v_reuseFailAlloc_2609_, 1, v_cache_2598_);
lean_ctor_set(v_reuseFailAlloc_2609_, 2, v_zetaDeltaFVarIds_2599_);
lean_ctor_set(v_reuseFailAlloc_2609_, 3, v_postponed_2600_);
lean_ctor_set(v_reuseFailAlloc_2609_, 4, v_diag_2601_);
v___x_2606_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2605_;
}
v_reusejp_2605_:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; 
v___x_2607_ = lean_st_ref_put(v___y_2588_, v___x_2606_);
v___x_2608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2608_, 0, v_fst_2595_);
return v___x_2608_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg___boxed(lean_object* v_e_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_){
_start:
{
lean_object* v_res_2615_; 
v_res_2615_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg(v_e_2612_, v___y_2613_);
lean_dec(v___y_2613_);
return v_res_2615_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4(lean_object* v_e_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_){
_start:
{
lean_object* v___x_2622_; 
v___x_2622_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg(v_e_2616_, v___y_2618_);
return v___x_2622_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___boxed(lean_object* v_e_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_){
_start:
{
lean_object* v_res_2629_; 
v_res_2629_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4(v_e_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
lean_dec(v___y_2625_);
lean_dec_ref(v___y_2624_);
return v_res_2629_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg(lean_object* v_thm_2630_, lean_object* v___y_2631_){
_start:
{
lean_object* v___x_2633_; lean_object* v_env_2634_; lean_object* v_toConstantVal_2635_; lean_object* v_value_2636_; lean_object* v_all_2637_; lean_object* v_type_2644_; uint8_t v___x_2645_; 
v___x_2633_ = lean_st_ref_get(v___y_2631_);
v_env_2634_ = lean_ctor_get(v___x_2633_, 0);
lean_inc_ref_n(v_env_2634_, 2);
lean_dec(v___x_2633_);
v_toConstantVal_2635_ = lean_ctor_get(v_thm_2630_, 0);
v_value_2636_ = lean_ctor_get(v_thm_2630_, 1);
v_all_2637_ = lean_ctor_get(v_thm_2630_, 2);
v_type_2644_ = lean_ctor_get(v_toConstantVal_2635_, 2);
v___x_2645_ = l_Lean_Environment_hasUnsafe(v_env_2634_, v_type_2644_);
if (v___x_2645_ == 0)
{
uint8_t v___x_2646_; 
v___x_2646_ = l_Lean_Environment_hasUnsafe(v_env_2634_, v_value_2636_);
if (v___x_2646_ == 0)
{
lean_object* v___x_2647_; lean_object* v___x_2648_; 
v___x_2647_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2647_, 0, v_thm_2630_);
v___x_2648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2648_, 0, v___x_2647_);
return v___x_2648_;
}
else
{
lean_inc(v_all_2637_);
lean_inc_ref(v_value_2636_);
lean_inc_ref(v_toConstantVal_2635_);
lean_dec_ref(v_thm_2630_);
goto v___jp_2638_;
}
}
else
{
lean_inc(v_all_2637_);
lean_inc_ref(v_value_2636_);
lean_inc_ref(v_toConstantVal_2635_);
lean_dec_ref(v_env_2634_);
lean_dec_ref(v_thm_2630_);
goto v___jp_2638_;
}
v___jp_2638_:
{
lean_object* v___x_2639_; uint8_t v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; 
v___x_2639_ = lean_box(0);
v___x_2640_ = 0;
v___x_2641_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2641_, 0, v_toConstantVal_2635_);
lean_ctor_set(v___x_2641_, 1, v_value_2636_);
lean_ctor_set(v___x_2641_, 2, v___x_2639_);
lean_ctor_set(v___x_2641_, 3, v_all_2637_);
lean_ctor_set_uint8(v___x_2641_, sizeof(void*)*4, v___x_2640_);
v___x_2642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2641_);
v___x_2643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2643_, 0, v___x_2642_);
return v___x_2643_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg___boxed(lean_object* v_thm_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_){
_start:
{
lean_object* v_res_2652_; 
v_res_2652_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg(v_thm_2649_, v___y_2650_);
lean_dec(v___y_2650_);
return v_res_2652_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5(lean_object* v_thm_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_){
_start:
{
lean_object* v___x_2659_; 
v___x_2659_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg(v_thm_2653_, v___y_2657_);
return v___x_2659_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___boxed(lean_object* v_thm_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_){
_start:
{
lean_object* v_res_2666_; 
v_res_2666_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5(v_thm_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_);
lean_dec(v___y_2664_);
lean_dec_ref(v___y_2663_);
lean_dec(v___y_2662_);
lean_dec_ref(v___y_2661_);
return v_res_2666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0(lean_object* v___x_2668_, lean_object* v___x_2669_, lean_object* v___x_2670_, lean_object* v_all_2671_, lean_object* v___x_2672_, lean_object* v___x_2673_, lean_object* v___x_2674_, lean_object* v_x_2675_){
_start:
{
lean_object* v___y_2677_; lean_object* v___x_2681_; uint8_t v___x_2682_; 
v___x_2681_ = lean_array_get_size(v_all_2671_);
v___x_2682_ = lean_nat_dec_lt(v_x_2675_, v___x_2681_);
if (v___x_2682_ == 0)
{
lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; 
v___x_2683_ = lean_array_get_borrowed(v___x_2672_, v_all_2671_, v___x_2673_);
v___x_2684_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___closed__0));
v___x_2685_ = lean_nat_sub(v_x_2675_, v___x_2681_);
v___x_2686_ = lean_nat_add(v___x_2685_, v___x_2674_);
lean_dec(v___x_2685_);
v___x_2687_ = l_Nat_reprFast(v___x_2686_);
lean_dec(v___x_2686_);
v___x_2688_ = lean_string_append(v___x_2684_, v___x_2687_);
lean_dec_ref(v___x_2687_);
lean_inc(v___x_2683_);
v___x_2689_ = l_Lean_Name_str___override(v___x_2683_, v___x_2688_);
v___y_2677_ = v___x_2689_;
goto v___jp_2676_;
}
else
{
lean_object* v___x_2690_; lean_object* v___x_2691_; 
v___x_2690_ = lean_array_fget_borrowed(v_all_2671_, v_x_2675_);
lean_inc(v___x_2690_);
v___x_2691_ = l_Lean_mkBelowName(v___x_2690_);
v___y_2677_ = v___x_2691_;
goto v___jp_2676_;
}
v___jp_2676_:
{
lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; 
v___x_2678_ = l_Lean_Expr_const___override(v___y_2677_, v___x_2668_);
v___x_2679_ = l_Array_append___redArg(v___x_2669_, v___x_2670_);
v___x_2680_ = l_Lean_mkAppN(v___x_2678_, v___x_2679_);
lean_dec_ref(v___x_2679_);
return v___x_2680_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___boxed(lean_object* v___x_2692_, lean_object* v___x_2693_, lean_object* v___x_2694_, lean_object* v_all_2695_, lean_object* v___x_2696_, lean_object* v___x_2697_, lean_object* v___x_2698_, lean_object* v_x_2699_){
_start:
{
lean_object* v_res_2700_; 
v_res_2700_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0(v___x_2692_, v___x_2693_, v___x_2694_, v_all_2695_, v___x_2696_, v___x_2697_, v___x_2698_, v_x_2699_);
lean_dec(v_x_2699_);
lean_dec(v___x_2698_);
lean_dec(v___x_2697_);
lean_dec(v___x_2696_);
lean_dec_ref(v_all_2695_);
lean_dec_ref(v___x_2694_);
return v_res_2700_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2(lean_object* v___x_2701_, lean_object* v___x_2702_, lean_object* v___x_2703_, lean_object* v_fs_2704_, lean_object* v_as_2705_, size_t v_sz_2706_, size_t v_i_2707_, lean_object* v_b_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_){
_start:
{
uint8_t v___x_2714_; 
v___x_2714_ = lean_usize_dec_lt(v_i_2707_, v_sz_2706_);
if (v___x_2714_ == 0)
{
lean_object* v___x_2715_; 
lean_dec_ref(v_fs_2704_);
lean_dec_ref(v___x_2703_);
lean_dec_ref(v___x_2702_);
lean_dec(v___x_2701_);
v___x_2715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2715_, 0, v_b_2708_);
return v___x_2715_;
}
else
{
lean_object* v_a_2716_; lean_object* v___x_2717_; 
v_a_2716_ = lean_array_uget_borrowed(v_as_2705_, v_i_2707_);
lean_inc(v_a_2716_);
v___x_2717_ = lean_infer_type(v_a_2716_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_);
if (lean_ptr_tag(v___x_2717_) == 0)
{
lean_object* v_a_2718_; lean_object* v___x_2719_; 
v_a_2718_ = lean_ctor_get(v___x_2717_, 0);
lean_inc(v_a_2718_);
lean_dec_ref_known(v___x_2717_, 1);
lean_inc_ref(v_fs_2704_);
lean_inc_ref(v___x_2703_);
lean_inc_ref(v___x_2702_);
lean_inc(v___x_2701_);
v___x_2719_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise(v___x_2701_, v___x_2702_, v___x_2703_, v_fs_2704_, v_a_2718_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_);
if (lean_ptr_tag(v___x_2719_) == 0)
{
lean_object* v_a_2720_; lean_object* v___x_2721_; size_t v___x_2722_; size_t v___x_2723_; 
v_a_2720_ = lean_ctor_get(v___x_2719_, 0);
lean_inc(v_a_2720_);
lean_dec_ref_known(v___x_2719_, 1);
v___x_2721_ = l_Lean_Expr_app___override(v_b_2708_, v_a_2720_);
v___x_2722_ = ((size_t)1ULL);
v___x_2723_ = lean_usize_add(v_i_2707_, v___x_2722_);
v_i_2707_ = v___x_2723_;
v_b_2708_ = v___x_2721_;
goto _start;
}
else
{
lean_dec_ref(v_b_2708_);
lean_dec_ref(v_fs_2704_);
lean_dec_ref(v___x_2703_);
lean_dec_ref(v___x_2702_);
lean_dec(v___x_2701_);
return v___x_2719_;
}
}
else
{
lean_dec_ref(v_b_2708_);
lean_dec_ref(v_fs_2704_);
lean_dec_ref(v___x_2703_);
lean_dec_ref(v___x_2702_);
lean_dec(v___x_2701_);
return v___x_2717_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2___boxed(lean_object* v___x_2725_, lean_object* v___x_2726_, lean_object* v___x_2727_, lean_object* v_fs_2728_, lean_object* v_as_2729_, lean_object* v_sz_2730_, lean_object* v_i_2731_, lean_object* v_b_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_){
_start:
{
size_t v_sz_boxed_2738_; size_t v_i_boxed_2739_; lean_object* v_res_2740_; 
v_sz_boxed_2738_ = lean_unbox_usize(v_sz_2730_);
lean_dec(v_sz_2730_);
v_i_boxed_2739_ = lean_unbox_usize(v_i_2731_);
lean_dec(v_i_2731_);
v_res_2740_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2(v___x_2725_, v___x_2726_, v___x_2727_, v_fs_2728_, v_as_2729_, v_sz_boxed_2738_, v_i_boxed_2739_, v_b_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
lean_dec(v___y_2736_);
lean_dec_ref(v___y_2735_);
lean_dec(v___y_2734_);
lean_dec_ref(v___y_2733_);
lean_dec_ref(v_as_2729_);
return v_res_2740_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0(lean_object* v_a_2741_, lean_object* v___x_2742_, uint8_t v___x_2743_, lean_object* v_targs_2744_, lean_object* v_x_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_){
_start:
{
lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; 
v___x_2751_ = l_Lean_mkAppN(v_a_2741_, v_targs_2744_);
v___x_2752_ = l_Lean_mkAppN(v___x_2742_, v_targs_2744_);
v___x_2753_ = l_Lean_Meta_mkPProd(v___x_2751_, v___x_2752_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_);
if (lean_ptr_tag(v___x_2753_) == 0)
{
lean_object* v_a_2754_; uint8_t v___x_2755_; uint8_t v___x_2756_; lean_object* v___x_2757_; 
v_a_2754_ = lean_ctor_get(v___x_2753_, 0);
lean_inc(v_a_2754_);
lean_dec_ref_known(v___x_2753_, 1);
v___x_2755_ = 0;
v___x_2756_ = 1;
v___x_2757_ = l_Lean_Meta_mkLambdaFVars(v_targs_2744_, v_a_2754_, v___x_2755_, v___x_2743_, v___x_2755_, v___x_2743_, v___x_2756_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_);
return v___x_2757_;
}
else
{
return v___x_2753_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0___boxed(lean_object* v_a_2758_, lean_object* v___x_2759_, lean_object* v___x_2760_, lean_object* v_targs_2761_, lean_object* v_x_2762_, lean_object* v___y_2763_, lean_object* v___y_2764_, lean_object* v___y_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_){
_start:
{
uint8_t v___x_32006__boxed_2768_; lean_object* v_res_2769_; 
v___x_32006__boxed_2768_ = lean_unbox(v___x_2760_);
v_res_2769_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0(v_a_2758_, v___x_2759_, v___x_32006__boxed_2768_, v_targs_2761_, v_x_2762_, v___y_2763_, v___y_2764_, v___y_2765_, v___y_2766_);
lean_dec(v___y_2766_);
lean_dec_ref(v___y_2765_);
lean_dec(v___y_2764_);
lean_dec_ref(v___y_2763_);
lean_dec_ref(v_x_2762_);
lean_dec_ref(v_targs_2761_);
return v_res_2769_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1(lean_object* v___x_2770_, lean_object* v___x_2771_, lean_object* v_as_2772_, size_t v_sz_2773_, size_t v_i_2774_, lean_object* v_b_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_){
_start:
{
uint8_t v___x_2781_; 
v___x_2781_ = lean_usize_dec_lt(v_i_2774_, v_sz_2773_);
if (v___x_2781_ == 0)
{
lean_object* v___x_2782_; 
v___x_2782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2782_, 0, v_b_2775_);
return v___x_2782_;
}
else
{
lean_object* v_snd_2783_; lean_object* v_fst_2784_; lean_object* v___x_2786_; uint8_t v_isShared_2787_; uint8_t v_isSharedCheck_2841_; 
v_snd_2783_ = lean_ctor_get(v_b_2775_, 1);
v_fst_2784_ = lean_ctor_get(v_b_2775_, 0);
v_isSharedCheck_2841_ = !lean_is_exclusive(v_b_2775_);
if (v_isSharedCheck_2841_ == 0)
{
v___x_2786_ = v_b_2775_;
v_isShared_2787_ = v_isSharedCheck_2841_;
goto v_resetjp_2785_;
}
else
{
lean_inc(v_snd_2783_);
lean_inc(v_fst_2784_);
lean_dec(v_b_2775_);
v___x_2786_ = lean_box(0);
v_isShared_2787_ = v_isSharedCheck_2841_;
goto v_resetjp_2785_;
}
v_resetjp_2785_:
{
lean_object* v_array_2788_; lean_object* v_start_2789_; lean_object* v_stop_2790_; uint8_t v___x_2791_; 
v_array_2788_ = lean_ctor_get(v_snd_2783_, 0);
v_start_2789_ = lean_ctor_get(v_snd_2783_, 1);
v_stop_2790_ = lean_ctor_get(v_snd_2783_, 2);
v___x_2791_ = lean_nat_dec_lt(v_start_2789_, v_stop_2790_);
if (v___x_2791_ == 0)
{
lean_object* v___x_2793_; 
if (v_isShared_2787_ == 0)
{
v___x_2793_ = v___x_2786_;
goto v_reusejp_2792_;
}
else
{
lean_object* v_reuseFailAlloc_2795_; 
v_reuseFailAlloc_2795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2795_, 0, v_fst_2784_);
lean_ctor_set(v_reuseFailAlloc_2795_, 1, v_snd_2783_);
v___x_2793_ = v_reuseFailAlloc_2795_;
goto v_reusejp_2792_;
}
v_reusejp_2792_:
{
lean_object* v___x_2794_; 
v___x_2794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2794_, 0, v___x_2793_);
return v___x_2794_;
}
}
else
{
lean_object* v___x_2797_; uint8_t v_isShared_2798_; uint8_t v_isSharedCheck_2837_; 
lean_inc(v_stop_2790_);
lean_inc(v_start_2789_);
lean_inc_ref(v_array_2788_);
v_isSharedCheck_2837_ = !lean_is_exclusive(v_snd_2783_);
if (v_isSharedCheck_2837_ == 0)
{
lean_object* v_unused_2838_; lean_object* v_unused_2839_; lean_object* v_unused_2840_; 
v_unused_2838_ = lean_ctor_get(v_snd_2783_, 2);
lean_dec(v_unused_2838_);
v_unused_2839_ = lean_ctor_get(v_snd_2783_, 1);
lean_dec(v_unused_2839_);
v_unused_2840_ = lean_ctor_get(v_snd_2783_, 0);
lean_dec(v_unused_2840_);
v___x_2797_ = v_snd_2783_;
v_isShared_2798_ = v_isSharedCheck_2837_;
goto v_resetjp_2796_;
}
else
{
lean_dec(v_snd_2783_);
v___x_2797_ = lean_box(0);
v_isShared_2798_ = v_isSharedCheck_2837_;
goto v_resetjp_2796_;
}
v_resetjp_2796_:
{
uint8_t v___x_2799_; lean_object* v_a_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___f_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2807_; 
v___x_2799_ = lean_nat_dec_lt(v___x_2770_, v___x_2771_);
v_a_2800_ = lean_array_uget_borrowed(v_as_2772_, v_i_2774_);
v___x_2801_ = lean_array_fget_borrowed(v_array_2788_, v_start_2789_);
v___x_2802_ = lean_box(v___x_2799_);
lean_inc(v___x_2801_);
lean_inc(v_a_2800_);
v___f_2803_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___lam__0___boxed), 10, 3);
lean_closure_set(v___f_2803_, 0, v_a_2800_);
lean_closure_set(v___f_2803_, 1, v___x_2801_);
lean_closure_set(v___f_2803_, 2, v___x_2802_);
v___x_2804_ = lean_unsigned_to_nat(1u);
v___x_2805_ = lean_nat_add(v_start_2789_, v___x_2804_);
lean_dec(v_start_2789_);
if (v_isShared_2798_ == 0)
{
lean_ctor_set(v___x_2797_, 1, v___x_2805_);
v___x_2807_ = v___x_2797_;
goto v_reusejp_2806_;
}
else
{
lean_object* v_reuseFailAlloc_2836_; 
v_reuseFailAlloc_2836_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2836_, 0, v_array_2788_);
lean_ctor_set(v_reuseFailAlloc_2836_, 1, v___x_2805_);
lean_ctor_set(v_reuseFailAlloc_2836_, 2, v_stop_2790_);
v___x_2807_ = v_reuseFailAlloc_2836_;
goto v_reusejp_2806_;
}
v_reusejp_2806_:
{
lean_object* v___x_2808_; 
lean_inc(v_a_2800_);
v___x_2808_ = lean_infer_type(v_a_2800_, v___y_2776_, v___y_2777_, v___y_2778_, v___y_2779_);
if (lean_ptr_tag(v___x_2808_) == 0)
{
lean_object* v_a_2809_; uint8_t v___x_2810_; lean_object* v___x_2811_; 
v_a_2809_ = lean_ctor_get(v___x_2808_, 0);
lean_inc(v_a_2809_);
lean_dec_ref_known(v___x_2808_, 1);
v___x_2810_ = 0;
v___x_2811_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_2809_, v___f_2803_, v___x_2810_, v___y_2776_, v___y_2777_, v___y_2778_, v___y_2779_);
if (lean_ptr_tag(v___x_2811_) == 0)
{
lean_object* v_a_2812_; lean_object* v___x_2813_; lean_object* v___x_2815_; 
v_a_2812_ = lean_ctor_get(v___x_2811_, 0);
lean_inc(v_a_2812_);
lean_dec_ref_known(v___x_2811_, 1);
v___x_2813_ = l_Lean_Expr_app___override(v_fst_2784_, v_a_2812_);
if (v_isShared_2787_ == 0)
{
lean_ctor_set(v___x_2786_, 1, v___x_2807_);
lean_ctor_set(v___x_2786_, 0, v___x_2813_);
v___x_2815_ = v___x_2786_;
goto v_reusejp_2814_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v___x_2813_);
lean_ctor_set(v_reuseFailAlloc_2819_, 1, v___x_2807_);
v___x_2815_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2814_;
}
v_reusejp_2814_:
{
size_t v___x_2816_; size_t v___x_2817_; 
v___x_2816_ = ((size_t)1ULL);
v___x_2817_ = lean_usize_add(v_i_2774_, v___x_2816_);
v_i_2774_ = v___x_2817_;
v_b_2775_ = v___x_2815_;
goto _start;
}
}
else
{
lean_object* v_a_2820_; lean_object* v___x_2822_; uint8_t v_isShared_2823_; uint8_t v_isSharedCheck_2827_; 
lean_dec_ref(v___x_2807_);
lean_del_object(v___x_2786_);
lean_dec(v_fst_2784_);
v_a_2820_ = lean_ctor_get(v___x_2811_, 0);
v_isSharedCheck_2827_ = !lean_is_exclusive(v___x_2811_);
if (v_isSharedCheck_2827_ == 0)
{
v___x_2822_ = v___x_2811_;
v_isShared_2823_ = v_isSharedCheck_2827_;
goto v_resetjp_2821_;
}
else
{
lean_inc(v_a_2820_);
lean_dec(v___x_2811_);
v___x_2822_ = lean_box(0);
v_isShared_2823_ = v_isSharedCheck_2827_;
goto v_resetjp_2821_;
}
v_resetjp_2821_:
{
lean_object* v___x_2825_; 
if (v_isShared_2823_ == 0)
{
v___x_2825_ = v___x_2822_;
goto v_reusejp_2824_;
}
else
{
lean_object* v_reuseFailAlloc_2826_; 
v_reuseFailAlloc_2826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2826_, 0, v_a_2820_);
v___x_2825_ = v_reuseFailAlloc_2826_;
goto v_reusejp_2824_;
}
v_reusejp_2824_:
{
return v___x_2825_;
}
}
}
}
else
{
lean_object* v_a_2828_; lean_object* v___x_2830_; uint8_t v_isShared_2831_; uint8_t v_isSharedCheck_2835_; 
lean_dec_ref(v___x_2807_);
lean_dec_ref(v___f_2803_);
lean_del_object(v___x_2786_);
lean_dec(v_fst_2784_);
v_a_2828_ = lean_ctor_get(v___x_2808_, 0);
v_isSharedCheck_2835_ = !lean_is_exclusive(v___x_2808_);
if (v_isSharedCheck_2835_ == 0)
{
v___x_2830_ = v___x_2808_;
v_isShared_2831_ = v_isSharedCheck_2835_;
goto v_resetjp_2829_;
}
else
{
lean_inc(v_a_2828_);
lean_dec(v___x_2808_);
v___x_2830_ = lean_box(0);
v_isShared_2831_ = v_isSharedCheck_2835_;
goto v_resetjp_2829_;
}
v_resetjp_2829_:
{
lean_object* v___x_2833_; 
if (v_isShared_2831_ == 0)
{
v___x_2833_ = v___x_2830_;
goto v_reusejp_2832_;
}
else
{
lean_object* v_reuseFailAlloc_2834_; 
v_reuseFailAlloc_2834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2834_, 0, v_a_2828_);
v___x_2833_ = v_reuseFailAlloc_2834_;
goto v_reusejp_2832_;
}
v_reusejp_2832_:
{
return v___x_2833_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1___boxed(lean_object* v___x_2842_, lean_object* v___x_2843_, lean_object* v_as_2844_, lean_object* v_sz_2845_, lean_object* v_i_2846_, lean_object* v_b_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_, lean_object* v___y_2852_){
_start:
{
size_t v_sz_boxed_2853_; size_t v_i_boxed_2854_; lean_object* v_res_2855_; 
v_sz_boxed_2853_ = lean_unbox_usize(v_sz_2845_);
lean_dec(v_sz_2845_);
v_i_boxed_2854_ = lean_unbox_usize(v_i_2846_);
lean_dec(v_i_2846_);
v_res_2855_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1(v___x_2842_, v___x_2843_, v_as_2844_, v_sz_boxed_2853_, v_i_boxed_2854_, v_b_2847_, v___y_2848_, v___y_2849_, v___y_2850_, v___y_2851_);
lean_dec(v___y_2851_);
lean_dec_ref(v___y_2850_);
lean_dec(v___y_2849_);
lean_dec_ref(v___y_2848_);
lean_dec_ref(v_as_2844_);
lean_dec(v___x_2843_);
lean_dec(v___x_2842_);
return v_res_2855_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3(lean_object* v_as_2856_, size_t v_sz_2857_, size_t v_i_2858_, lean_object* v_b_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_){
_start:
{
uint8_t v___x_2865_; 
v___x_2865_ = lean_usize_dec_lt(v_i_2858_, v_sz_2857_);
if (v___x_2865_ == 0)
{
lean_object* v___x_2866_; 
v___x_2866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2866_, 0, v_b_2859_);
return v___x_2866_;
}
else
{
lean_object* v_a_2867_; lean_object* v_toInductionSubgoal_2868_; lean_object* v_mvarId_2869_; uint8_t v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; 
v_a_2867_ = lean_array_uget_borrowed(v_as_2856_, v_i_2858_);
v_toInductionSubgoal_2868_ = lean_ctor_get(v_a_2867_, 0);
v_mvarId_2869_ = lean_ctor_get(v_toInductionSubgoal_2868_, 0);
v___x_2870_ = 0;
v___x_2871_ = lean_box(0);
lean_inc(v_mvarId_2869_);
v___x_2872_ = l_Lean_MVarId_refl(v_mvarId_2869_, v___x_2870_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2863_);
if (lean_ptr_tag(v___x_2872_) == 0)
{
size_t v___x_2873_; size_t v___x_2874_; 
lean_dec_ref_known(v___x_2872_, 1);
v___x_2873_ = ((size_t)1ULL);
v___x_2874_ = lean_usize_add(v_i_2858_, v___x_2873_);
v_i_2858_ = v___x_2874_;
v_b_2859_ = v___x_2871_;
goto _start;
}
else
{
return v___x_2872_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3___boxed(lean_object* v_as_2876_, lean_object* v_sz_2877_, lean_object* v_i_2878_, lean_object* v_b_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_){
_start:
{
size_t v_sz_boxed_2885_; size_t v_i_boxed_2886_; lean_object* v_res_2887_; 
v_sz_boxed_2885_ = lean_unbox_usize(v_sz_2877_);
lean_dec(v_sz_2877_);
v_i_boxed_2886_ = lean_unbox_usize(v_i_2878_);
lean_dec(v_i_2878_);
v_res_2887_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3(v_as_2876_, v_sz_boxed_2885_, v_i_boxed_2886_, v_b_2879_, v___y_2880_, v___y_2881_, v___y_2882_, v___y_2883_);
lean_dec(v___y_2883_);
lean_dec_ref(v___y_2882_);
lean_dec(v___y_2881_);
lean_dec_ref(v___y_2880_);
lean_dec_ref(v_as_2876_);
return v_res_2887_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1(lean_object* v___x_2888_, lean_object* v_tail_2889_, lean_object* v_recName_2890_, lean_object* v___x_2891_, lean_object* v___x_2892_, lean_object* v___x_2893_, lean_object* v___x_2894_, lean_object* v___x_2895_, lean_object* v___x_2896_, lean_object* v___x_2897_, lean_object* v___x_2898_, lean_object* v___x_2899_, lean_object* v___x_2900_, lean_object* v___x_2901_, lean_object* v_val_2902_, uint8_t v___x_2903_, lean_object* v_brecOnGoName_2904_, lean_object* v_levelParams_2905_, lean_object* v___x_2906_, lean_object* v___x_2907_, lean_object* v_brecOnName_2908_, lean_object* v_brecOnEqName_2909_, lean_object* v_fs_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_){
_start:
{
lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; size_t v_sz_2920_; size_t v___x_2921_; lean_object* v___x_2922_; 
lean_inc(v___x_2888_);
v___x_2916_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2888_);
lean_ctor_set(v___x_2916_, 1, v_tail_2889_);
v___x_2917_ = l_Lean_Expr_const___override(v_recName_2890_, v___x_2916_);
v___x_2918_ = l_Lean_mkAppN(v___x_2917_, v___x_2891_);
v___x_2919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2919_, 0, v___x_2918_);
lean_ctor_set(v___x_2919_, 1, v___x_2892_);
v_sz_2920_ = lean_array_size(v___x_2893_);
v___x_2921_ = ((size_t)0ULL);
v___x_2922_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__1(v___x_2894_, v___x_2895_, v___x_2893_, v_sz_2920_, v___x_2921_, v___x_2919_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_2922_) == 0)
{
lean_object* v_a_2923_; lean_object* v_fst_2924_; lean_object* v___x_2926_; uint8_t v_isShared_2927_; uint8_t v_isSharedCheck_3295_; 
v_a_2923_ = lean_ctor_get(v___x_2922_, 0);
lean_inc(v_a_2923_);
lean_dec_ref_known(v___x_2922_, 1);
v_fst_2924_ = lean_ctor_get(v_a_2923_, 0);
v_isSharedCheck_3295_ = !lean_is_exclusive(v_a_2923_);
if (v_isSharedCheck_3295_ == 0)
{
lean_object* v_unused_3296_; 
v_unused_3296_ = lean_ctor_get(v_a_2923_, 1);
lean_dec(v_unused_3296_);
v___x_2926_ = v_a_2923_;
v_isShared_2927_ = v_isSharedCheck_3295_;
goto v_resetjp_2925_;
}
else
{
lean_inc(v_fst_2924_);
lean_dec(v_a_2923_);
v___x_2926_ = lean_box(0);
v_isShared_2927_ = v_isSharedCheck_3295_;
goto v_resetjp_2925_;
}
v_resetjp_2925_:
{
size_t v_sz_2928_; lean_object* v___x_2929_; 
v_sz_2928_ = lean_array_size(v___x_2896_);
lean_inc_ref(v_fs_2910_);
lean_inc_ref(v___x_2897_);
lean_inc_ref(v___x_2893_);
v___x_2929_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__2(v___x_2888_, v___x_2893_, v___x_2897_, v_fs_2910_, v___x_2896_, v_sz_2928_, v___x_2921_, v_fst_2924_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_2929_) == 0)
{
lean_object* v_a_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; 
v_a_2930_ = lean_ctor_get(v___x_2929_, 0);
lean_inc(v_a_2930_);
lean_dec_ref_known(v___x_2929_, 1);
v___x_2931_ = l_Lean_mkAppN(v_a_2930_, v___x_2898_);
lean_inc_ref_n(v___x_2899_, 3);
v___x_2932_ = l_Lean_Expr_app___override(v___x_2931_, v___x_2899_);
v___x_2933_ = l_Array_append___redArg(v___x_2891_, v___x_2893_);
v___x_2934_ = l_Array_append___redArg(v___x_2933_, v___x_2898_);
v___x_2935_ = lean_mk_empty_array_with_capacity(v___x_2900_);
v___x_2936_ = lean_array_push(v___x_2935_, v___x_2899_);
v___x_2937_ = l_Array_append___redArg(v___x_2934_, v___x_2936_);
lean_dec_ref(v___x_2936_);
v___x_2938_ = l_Array_append___redArg(v___x_2937_, v_fs_2910_);
v___x_2939_ = lean_array_get(v___x_2901_, v___x_2893_, v_val_2902_);
lean_dec_ref(v___x_2893_);
v___x_2940_ = lean_array_push(v___x_2898_, v___x_2899_);
v___x_2941_ = l_Lean_mkAppN(v___x_2939_, v___x_2940_);
v___x_2942_ = lean_array_get(v___x_2901_, v___x_2897_, v_val_2902_);
lean_dec_ref(v___x_2897_);
v___x_2943_ = l_Lean_mkAppN(v___x_2942_, v___x_2940_);
lean_inc_ref(v___x_2941_);
v___x_2944_ = l_Lean_Meta_mkPProd(v___x_2941_, v___x_2943_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_2944_) == 0)
{
lean_object* v_a_2945_; uint8_t v___x_2946_; uint8_t v___x_2947_; lean_object* v___x_2948_; 
v_a_2945_ = lean_ctor_get(v___x_2944_, 0);
lean_inc(v_a_2945_);
lean_dec_ref_known(v___x_2944_, 1);
v___x_2946_ = 0;
v___x_2947_ = 1;
v___x_2948_ = l_Lean_Meta_mkForallFVars(v___x_2938_, v_a_2945_, v___x_2946_, v___x_2903_, v___x_2903_, v___x_2947_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_2948_) == 0)
{
lean_object* v_a_2949_; lean_object* v___x_2950_; 
v_a_2949_ = lean_ctor_get(v___x_2948_, 0);
lean_inc(v_a_2949_);
lean_dec_ref_known(v___x_2948_, 1);
v___x_2950_ = l_Lean_Meta_mkLambdaFVars(v___x_2938_, v___x_2932_, v___x_2946_, v___x_2903_, v___x_2946_, v___x_2903_, v___x_2947_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_2950_) == 0)
{
lean_object* v_a_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v_a_2954_; lean_object* v___x_2956_; uint8_t v_isShared_2957_; uint8_t v_isSharedCheck_3262_; 
v_a_2951_ = lean_ctor_get(v___x_2950_, 0);
lean_inc(v_a_2951_);
lean_dec_ref_known(v___x_2950_, 1);
v___x_2952_ = lean_box(1);
lean_inc(v_levelParams_2905_);
lean_inc(v_brecOnGoName_2904_);
v___x_2953_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(v_brecOnGoName_2904_, v_levelParams_2905_, v_a_2949_, v_a_2951_, v___x_2952_, v___y_2914_);
v_a_2954_ = lean_ctor_get(v___x_2953_, 0);
v_isSharedCheck_3262_ = !lean_is_exclusive(v___x_2953_);
if (v_isSharedCheck_3262_ == 0)
{
v___x_2956_ = v___x_2953_;
v_isShared_2957_ = v_isSharedCheck_3262_;
goto v_resetjp_2955_;
}
else
{
lean_inc(v_a_2954_);
lean_dec(v___x_2953_);
v___x_2956_ = lean_box(0);
v_isShared_2957_ = v_isSharedCheck_3262_;
goto v_resetjp_2955_;
}
v_resetjp_2955_:
{
lean_object* v___x_2959_; 
lean_inc(v_a_2954_);
if (v_isShared_2957_ == 0)
{
lean_ctor_set_tag(v___x_2956_, 1);
v___x_2959_ = v___x_2956_;
goto v_reusejp_2958_;
}
else
{
lean_object* v_reuseFailAlloc_3261_; 
v_reuseFailAlloc_3261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3261_, 0, v_a_2954_);
v___x_2959_ = v_reuseFailAlloc_3261_;
goto v_reusejp_2958_;
}
v_reusejp_2958_:
{
lean_object* v___x_2960_; 
v___x_2960_ = l_Lean_addDecl(v___x_2959_, v___x_2946_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_2960_) == 0)
{
lean_object* v_toConstantVal_2961_; lean_object* v_name_2962_; lean_object* v___x_2964_; uint8_t v_isShared_2965_; uint8_t v_isSharedCheck_3258_; 
lean_dec_ref_known(v___x_2960_, 1);
v_toConstantVal_2961_ = lean_ctor_get(v_a_2954_, 0);
lean_inc_ref(v_toConstantVal_2961_);
lean_dec(v_a_2954_);
v_name_2962_ = lean_ctor_get(v_toConstantVal_2961_, 0);
v_isSharedCheck_3258_ = !lean_is_exclusive(v_toConstantVal_2961_);
if (v_isSharedCheck_3258_ == 0)
{
lean_object* v_unused_3259_; lean_object* v_unused_3260_; 
v_unused_3259_ = lean_ctor_get(v_toConstantVal_2961_, 2);
lean_dec(v_unused_3259_);
v_unused_3260_ = lean_ctor_get(v_toConstantVal_2961_, 1);
lean_dec(v_unused_3260_);
v___x_2964_ = v_toConstantVal_2961_;
v_isShared_2965_ = v_isSharedCheck_3258_;
goto v_resetjp_2963_;
}
else
{
lean_inc(v_name_2962_);
lean_dec(v_toConstantVal_2961_);
v___x_2964_ = lean_box(0);
v_isShared_2965_ = v_isSharedCheck_3258_;
goto v_resetjp_2963_;
}
v_resetjp_2963_:
{
lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v_env_2968_; lean_object* v_nextMacroScope_2969_; lean_object* v_ngen_2970_; lean_object* v_auxDeclNGen_2971_; lean_object* v_traceState_2972_; lean_object* v_recordedDeps_2973_; lean_object* v_messages_2974_; lean_object* v_infoState_2975_; lean_object* v_snapshotTasks_2976_; lean_object* v___x_2978_; uint8_t v_isShared_2979_; uint8_t v_isSharedCheck_3256_; 
lean_inc(v_name_2962_);
v___x_2966_ = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(v_name_2962_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
lean_dec_ref(v___x_2966_);
v___x_2967_ = lean_st_ref_take(v___y_2914_);
v_env_2968_ = lean_ctor_get(v___x_2967_, 0);
v_nextMacroScope_2969_ = lean_ctor_get(v___x_2967_, 1);
v_ngen_2970_ = lean_ctor_get(v___x_2967_, 2);
v_auxDeclNGen_2971_ = lean_ctor_get(v___x_2967_, 3);
v_traceState_2972_ = lean_ctor_get(v___x_2967_, 4);
v_recordedDeps_2973_ = lean_ctor_get(v___x_2967_, 6);
v_messages_2974_ = lean_ctor_get(v___x_2967_, 7);
v_infoState_2975_ = lean_ctor_get(v___x_2967_, 8);
v_snapshotTasks_2976_ = lean_ctor_get(v___x_2967_, 9);
v_isSharedCheck_3256_ = !lean_is_exclusive(v___x_2967_);
if (v_isSharedCheck_3256_ == 0)
{
lean_object* v_unused_3257_; 
v_unused_3257_ = lean_ctor_get(v___x_2967_, 5);
lean_dec(v_unused_3257_);
v___x_2978_ = v___x_2967_;
v_isShared_2979_ = v_isSharedCheck_3256_;
goto v_resetjp_2977_;
}
else
{
lean_inc(v_snapshotTasks_2976_);
lean_inc(v_infoState_2975_);
lean_inc(v_messages_2974_);
lean_inc(v_recordedDeps_2973_);
lean_inc(v_traceState_2972_);
lean_inc(v_auxDeclNGen_2971_);
lean_inc(v_ngen_2970_);
lean_inc(v_nextMacroScope_2969_);
lean_inc(v_env_2968_);
lean_dec(v___x_2967_);
v___x_2978_ = lean_box(0);
v_isShared_2979_ = v_isSharedCheck_3256_;
goto v_resetjp_2977_;
}
v_resetjp_2977_:
{
lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2984_; 
v___x_2980_ = l_Lean_addProtected(v_env_2968_, v_name_2962_);
v___x_2981_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__0);
v___x_2982_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__1);
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 5, v___x_2982_);
lean_ctor_set(v___x_2978_, 0, v___x_2980_);
v___x_2984_ = v___x_2978_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_3255_; 
v_reuseFailAlloc_3255_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3255_, 0, v___x_2980_);
lean_ctor_set(v_reuseFailAlloc_3255_, 1, v_nextMacroScope_2969_);
lean_ctor_set(v_reuseFailAlloc_3255_, 2, v_ngen_2970_);
lean_ctor_set(v_reuseFailAlloc_3255_, 3, v_auxDeclNGen_2971_);
lean_ctor_set(v_reuseFailAlloc_3255_, 4, v_traceState_2972_);
lean_ctor_set(v_reuseFailAlloc_3255_, 5, v___x_2982_);
lean_ctor_set(v_reuseFailAlloc_3255_, 6, v_recordedDeps_2973_);
lean_ctor_set(v_reuseFailAlloc_3255_, 7, v_messages_2974_);
lean_ctor_set(v_reuseFailAlloc_3255_, 8, v_infoState_2975_);
lean_ctor_set(v_reuseFailAlloc_3255_, 9, v_snapshotTasks_2976_);
v___x_2984_ = v_reuseFailAlloc_3255_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v_mctx_2987_; lean_object* v_zetaDeltaFVarIds_2988_; lean_object* v_postponed_2989_; lean_object* v_diag_2990_; lean_object* v___x_2992_; uint8_t v_isShared_2993_; uint8_t v_isSharedCheck_3253_; 
v___x_2985_ = lean_st_ref_put(v___y_2914_, v___x_2984_);
v___x_2986_ = lean_st_ref_take(v___y_2912_);
v_mctx_2987_ = lean_ctor_get(v___x_2986_, 0);
v_zetaDeltaFVarIds_2988_ = lean_ctor_get(v___x_2986_, 2);
v_postponed_2989_ = lean_ctor_get(v___x_2986_, 3);
v_diag_2990_ = lean_ctor_get(v___x_2986_, 4);
v_isSharedCheck_3253_ = !lean_is_exclusive(v___x_2986_);
if (v_isSharedCheck_3253_ == 0)
{
lean_object* v_unused_3254_; 
v_unused_3254_ = lean_ctor_get(v___x_2986_, 1);
lean_dec(v_unused_3254_);
v___x_2992_ = v___x_2986_;
v_isShared_2993_ = v_isSharedCheck_3253_;
goto v_resetjp_2991_;
}
else
{
lean_inc(v_diag_2990_);
lean_inc(v_postponed_2989_);
lean_inc(v_zetaDeltaFVarIds_2988_);
lean_inc(v_mctx_2987_);
lean_dec(v___x_2986_);
v___x_2992_ = lean_box(0);
v_isShared_2993_ = v_isSharedCheck_3253_;
goto v_resetjp_2991_;
}
v_resetjp_2991_:
{
lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2997_; 
v___x_2994_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__2);
v___x_2995_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__3);
lean_inc(v___x_2906_);
if (v_isShared_2965_ == 0)
{
lean_ctor_set(v___x_2964_, 2, v___x_2906_);
lean_ctor_set(v___x_2964_, 1, v___x_2981_);
lean_ctor_set(v___x_2964_, 0, v___x_2981_);
v___x_2997_ = v___x_2964_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_3252_; 
v_reuseFailAlloc_3252_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3252_, 0, v___x_2981_);
lean_ctor_set(v_reuseFailAlloc_3252_, 1, v___x_2981_);
lean_ctor_set(v_reuseFailAlloc_3252_, 2, v___x_2906_);
v___x_2997_ = v_reuseFailAlloc_3252_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3002_; 
v___x_2998_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__9___closed__0);
v___x_2999_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7_spec__9___redArg___closed__5);
v___x_3000_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3000_, 0, v___x_2994_);
lean_ctor_set(v___x_3000_, 1, v___x_2981_);
lean_ctor_set(v___x_3000_, 2, v___x_2995_);
lean_ctor_set(v___x_3000_, 3, v___x_2981_);
lean_ctor_set(v___x_3000_, 4, v___x_2981_);
lean_ctor_set(v___x_3000_, 5, v___x_2981_);
lean_ctor_set(v___x_3000_, 6, v___x_2997_);
lean_ctor_set(v___x_3000_, 7, v___x_2999_);
lean_ctor_set(v___x_3000_, 8, v___x_2998_);
lean_inc_ref(v___x_3000_);
if (v_isShared_2993_ == 0)
{
lean_ctor_set(v___x_2992_, 1, v___x_3000_);
v___x_3002_ = v___x_2992_;
goto v_reusejp_3001_;
}
else
{
lean_object* v_reuseFailAlloc_3251_; 
v_reuseFailAlloc_3251_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3251_, 0, v_mctx_2987_);
lean_ctor_set(v_reuseFailAlloc_3251_, 1, v___x_3000_);
lean_ctor_set(v_reuseFailAlloc_3251_, 2, v_zetaDeltaFVarIds_2988_);
lean_ctor_set(v_reuseFailAlloc_3251_, 3, v_postponed_2989_);
lean_ctor_set(v_reuseFailAlloc_3251_, 4, v_diag_2990_);
v___x_3002_ = v_reuseFailAlloc_3251_;
goto v_reusejp_3001_;
}
v_reusejp_3001_:
{
lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; 
v___x_3003_ = lean_st_ref_put(v___y_2912_, v___x_3002_);
lean_inc(v___x_2907_);
v___x_3004_ = l_Lean_Expr_const___override(v_brecOnGoName_2904_, v___x_2907_);
v___x_3005_ = l_Lean_mkAppN(v___x_3004_, v___x_2938_);
lean_inc_ref(v___x_3005_);
v___x_3006_ = l_Lean_Meta_mkPProdFstM(v___x_3005_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_3006_) == 0)
{
lean_object* v_a_3007_; lean_object* v___x_3008_; 
v_a_3007_ = lean_ctor_get(v___x_3006_, 0);
lean_inc(v_a_3007_);
lean_dec_ref_known(v___x_3006_, 1);
v___x_3008_ = l_Lean_Meta_mkLambdaFVars(v___x_2938_, v_a_3007_, v___x_2946_, v___x_2903_, v___x_2946_, v___x_2903_, v___x_2947_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_3008_) == 0)
{
lean_object* v_a_3009_; lean_object* v___x_3010_; 
v_a_3009_ = lean_ctor_get(v___x_3008_, 0);
lean_inc(v_a_3009_);
lean_dec_ref_known(v___x_3008_, 1);
v___x_3010_ = l_Lean_Meta_mkForallFVars(v___x_2938_, v___x_2941_, v___x_2946_, v___x_2903_, v___x_2903_, v___x_2947_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_3010_) == 0)
{
lean_object* v_a_3011_; lean_object* v___x_3012_; lean_object* v_a_3013_; lean_object* v___x_3015_; uint8_t v_isShared_3016_; uint8_t v_isSharedCheck_3226_; 
v_a_3011_ = lean_ctor_get(v___x_3010_, 0);
lean_inc(v_a_3011_);
lean_dec_ref_known(v___x_3010_, 1);
lean_inc(v_levelParams_2905_);
v___x_3012_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__5___redArg(v_brecOnName_2908_, v_levelParams_2905_, v_a_3011_, v_a_3009_, v___x_2952_, v___y_2914_);
v_a_3013_ = lean_ctor_get(v___x_3012_, 0);
v_isSharedCheck_3226_ = !lean_is_exclusive(v___x_3012_);
if (v_isSharedCheck_3226_ == 0)
{
v___x_3015_ = v___x_3012_;
v_isShared_3016_ = v_isSharedCheck_3226_;
goto v_resetjp_3014_;
}
else
{
lean_inc(v_a_3013_);
lean_dec(v___x_3012_);
v___x_3015_ = lean_box(0);
v_isShared_3016_ = v_isSharedCheck_3226_;
goto v_resetjp_3014_;
}
v_resetjp_3014_:
{
lean_object* v___x_3018_; 
lean_inc(v_a_3013_);
if (v_isShared_3016_ == 0)
{
lean_ctor_set_tag(v___x_3015_, 1);
v___x_3018_ = v___x_3015_;
goto v_reusejp_3017_;
}
else
{
lean_object* v_reuseFailAlloc_3225_; 
v_reuseFailAlloc_3225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3225_, 0, v_a_3013_);
v___x_3018_ = v_reuseFailAlloc_3225_;
goto v_reusejp_3017_;
}
v_reusejp_3017_:
{
lean_object* v___x_3019_; 
v___x_3019_ = l_Lean_addDecl(v___x_3018_, v___x_2946_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_3019_) == 0)
{
lean_object* v_toConstantVal_3020_; lean_object* v_name_3021_; lean_object* v___x_3023_; uint8_t v_isShared_3024_; uint8_t v_isSharedCheck_3222_; 
lean_dec_ref_known(v___x_3019_, 1);
v_toConstantVal_3020_ = lean_ctor_get(v_a_3013_, 0);
lean_inc_ref(v_toConstantVal_3020_);
lean_dec(v_a_3013_);
v_name_3021_ = lean_ctor_get(v_toConstantVal_3020_, 0);
v_isSharedCheck_3222_ = !lean_is_exclusive(v_toConstantVal_3020_);
if (v_isSharedCheck_3222_ == 0)
{
lean_object* v_unused_3223_; lean_object* v_unused_3224_; 
v_unused_3223_ = lean_ctor_get(v_toConstantVal_3020_, 2);
lean_dec(v_unused_3223_);
v_unused_3224_ = lean_ctor_get(v_toConstantVal_3020_, 1);
lean_dec(v_unused_3224_);
v___x_3023_ = v_toConstantVal_3020_;
v_isShared_3024_ = v_isSharedCheck_3222_;
goto v_resetjp_3022_;
}
else
{
lean_inc(v_name_3021_);
lean_dec(v_toConstantVal_3020_);
v___x_3023_ = lean_box(0);
v_isShared_3024_ = v_isSharedCheck_3222_;
goto v_resetjp_3022_;
}
v_resetjp_3022_:
{
lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v_env_3027_; lean_object* v_nextMacroScope_3028_; lean_object* v_ngen_3029_; lean_object* v_auxDeclNGen_3030_; lean_object* v_traceState_3031_; lean_object* v_recordedDeps_3032_; lean_object* v_messages_3033_; lean_object* v_infoState_3034_; lean_object* v_snapshotTasks_3035_; lean_object* v___x_3037_; uint8_t v_isShared_3038_; uint8_t v_isSharedCheck_3220_; 
lean_inc(v_name_3021_);
v___x_3025_ = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__7(v_name_3021_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
lean_dec_ref(v___x_3025_);
v___x_3026_ = lean_st_ref_take(v___y_2914_);
v_env_3027_ = lean_ctor_get(v___x_3026_, 0);
v_nextMacroScope_3028_ = lean_ctor_get(v___x_3026_, 1);
v_ngen_3029_ = lean_ctor_get(v___x_3026_, 2);
v_auxDeclNGen_3030_ = lean_ctor_get(v___x_3026_, 3);
v_traceState_3031_ = lean_ctor_get(v___x_3026_, 4);
v_recordedDeps_3032_ = lean_ctor_get(v___x_3026_, 6);
v_messages_3033_ = lean_ctor_get(v___x_3026_, 7);
v_infoState_3034_ = lean_ctor_get(v___x_3026_, 8);
v_snapshotTasks_3035_ = lean_ctor_get(v___x_3026_, 9);
v_isSharedCheck_3220_ = !lean_is_exclusive(v___x_3026_);
if (v_isSharedCheck_3220_ == 0)
{
lean_object* v_unused_3221_; 
v_unused_3221_ = lean_ctor_get(v___x_3026_, 5);
lean_dec(v_unused_3221_);
v___x_3037_ = v___x_3026_;
v_isShared_3038_ = v_isSharedCheck_3220_;
goto v_resetjp_3036_;
}
else
{
lean_inc(v_snapshotTasks_3035_);
lean_inc(v_infoState_3034_);
lean_inc(v_messages_3033_);
lean_inc(v_recordedDeps_3032_);
lean_inc(v_traceState_3031_);
lean_inc(v_auxDeclNGen_3030_);
lean_inc(v_ngen_3029_);
lean_inc(v_nextMacroScope_3028_);
lean_inc(v_env_3027_);
lean_dec(v___x_3026_);
v___x_3037_ = lean_box(0);
v_isShared_3038_ = v_isSharedCheck_3220_;
goto v_resetjp_3036_;
}
v_resetjp_3036_:
{
lean_object* v___x_3039_; lean_object* v___x_3041_; 
lean_inc(v_name_3021_);
v___x_3039_ = l_Lean_markAuxRecursor(v_env_3027_, v_name_3021_);
if (v_isShared_3038_ == 0)
{
lean_ctor_set(v___x_3037_, 5, v___x_2982_);
lean_ctor_set(v___x_3037_, 0, v___x_3039_);
v___x_3041_ = v___x_3037_;
goto v_reusejp_3040_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v___x_3039_);
lean_ctor_set(v_reuseFailAlloc_3219_, 1, v_nextMacroScope_3028_);
lean_ctor_set(v_reuseFailAlloc_3219_, 2, v_ngen_3029_);
lean_ctor_set(v_reuseFailAlloc_3219_, 3, v_auxDeclNGen_3030_);
lean_ctor_set(v_reuseFailAlloc_3219_, 4, v_traceState_3031_);
lean_ctor_set(v_reuseFailAlloc_3219_, 5, v___x_2982_);
lean_ctor_set(v_reuseFailAlloc_3219_, 6, v_recordedDeps_3032_);
lean_ctor_set(v_reuseFailAlloc_3219_, 7, v_messages_3033_);
lean_ctor_set(v_reuseFailAlloc_3219_, 8, v_infoState_3034_);
lean_ctor_set(v_reuseFailAlloc_3219_, 9, v_snapshotTasks_3035_);
v___x_3041_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3040_;
}
v_reusejp_3040_:
{
lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v_mctx_3044_; lean_object* v_zetaDeltaFVarIds_3045_; lean_object* v_postponed_3046_; lean_object* v_diag_3047_; lean_object* v___x_3049_; uint8_t v_isShared_3050_; uint8_t v_isSharedCheck_3217_; 
v___x_3042_ = lean_st_ref_put(v___y_2914_, v___x_3041_);
v___x_3043_ = lean_st_ref_take(v___y_2912_);
v_mctx_3044_ = lean_ctor_get(v___x_3043_, 0);
v_zetaDeltaFVarIds_3045_ = lean_ctor_get(v___x_3043_, 2);
v_postponed_3046_ = lean_ctor_get(v___x_3043_, 3);
v_diag_3047_ = lean_ctor_get(v___x_3043_, 4);
v_isSharedCheck_3217_ = !lean_is_exclusive(v___x_3043_);
if (v_isSharedCheck_3217_ == 0)
{
lean_object* v_unused_3218_; 
v_unused_3218_ = lean_ctor_get(v___x_3043_, 1);
lean_dec(v_unused_3218_);
v___x_3049_ = v___x_3043_;
v_isShared_3050_ = v_isSharedCheck_3217_;
goto v_resetjp_3048_;
}
else
{
lean_inc(v_diag_3047_);
lean_inc(v_postponed_3046_);
lean_inc(v_zetaDeltaFVarIds_3045_);
lean_inc(v_mctx_3044_);
lean_dec(v___x_3043_);
v___x_3049_ = lean_box(0);
v_isShared_3050_ = v_isSharedCheck_3217_;
goto v_resetjp_3048_;
}
v_resetjp_3048_:
{
lean_object* v___x_3052_; 
lean_inc_ref(v___x_3000_);
if (v_isShared_3050_ == 0)
{
lean_ctor_set(v___x_3049_, 1, v___x_3000_);
v___x_3052_ = v___x_3049_;
goto v_reusejp_3051_;
}
else
{
lean_object* v_reuseFailAlloc_3216_; 
v_reuseFailAlloc_3216_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3216_, 0, v_mctx_3044_);
lean_ctor_set(v_reuseFailAlloc_3216_, 1, v___x_3000_);
lean_ctor_set(v_reuseFailAlloc_3216_, 2, v_zetaDeltaFVarIds_3045_);
lean_ctor_set(v_reuseFailAlloc_3216_, 3, v_postponed_3046_);
lean_ctor_set(v_reuseFailAlloc_3216_, 4, v_diag_3047_);
v___x_3052_ = v_reuseFailAlloc_3216_;
goto v_reusejp_3051_;
}
v_reusejp_3051_:
{
lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v_env_3055_; lean_object* v_nextMacroScope_3056_; lean_object* v_ngen_3057_; lean_object* v_auxDeclNGen_3058_; lean_object* v_traceState_3059_; lean_object* v_recordedDeps_3060_; lean_object* v_messages_3061_; lean_object* v_infoState_3062_; lean_object* v_snapshotTasks_3063_; lean_object* v___x_3065_; uint8_t v_isShared_3066_; uint8_t v_isSharedCheck_3214_; 
v___x_3053_ = lean_st_ref_put(v___y_2912_, v___x_3052_);
v___x_3054_ = lean_st_ref_take(v___y_2914_);
v_env_3055_ = lean_ctor_get(v___x_3054_, 0);
v_nextMacroScope_3056_ = lean_ctor_get(v___x_3054_, 1);
v_ngen_3057_ = lean_ctor_get(v___x_3054_, 2);
v_auxDeclNGen_3058_ = lean_ctor_get(v___x_3054_, 3);
v_traceState_3059_ = lean_ctor_get(v___x_3054_, 4);
v_recordedDeps_3060_ = lean_ctor_get(v___x_3054_, 6);
v_messages_3061_ = lean_ctor_get(v___x_3054_, 7);
v_infoState_3062_ = lean_ctor_get(v___x_3054_, 8);
v_snapshotTasks_3063_ = lean_ctor_get(v___x_3054_, 9);
v_isSharedCheck_3214_ = !lean_is_exclusive(v___x_3054_);
if (v_isSharedCheck_3214_ == 0)
{
lean_object* v_unused_3215_; 
v_unused_3215_ = lean_ctor_get(v___x_3054_, 5);
lean_dec(v_unused_3215_);
v___x_3065_ = v___x_3054_;
v_isShared_3066_ = v_isSharedCheck_3214_;
goto v_resetjp_3064_;
}
else
{
lean_inc(v_snapshotTasks_3063_);
lean_inc(v_infoState_3062_);
lean_inc(v_messages_3061_);
lean_inc(v_recordedDeps_3060_);
lean_inc(v_traceState_3059_);
lean_inc(v_auxDeclNGen_3058_);
lean_inc(v_ngen_3057_);
lean_inc(v_nextMacroScope_3056_);
lean_inc(v_env_3055_);
lean_dec(v___x_3054_);
v___x_3065_ = lean_box(0);
v_isShared_3066_ = v_isSharedCheck_3214_;
goto v_resetjp_3064_;
}
v_resetjp_3064_:
{
lean_object* v___x_3067_; lean_object* v___x_3069_; 
lean_inc(v_name_3021_);
v___x_3067_ = l_Lean_addProtected(v_env_3055_, v_name_3021_);
if (v_isShared_3066_ == 0)
{
lean_ctor_set(v___x_3065_, 5, v___x_2982_);
lean_ctor_set(v___x_3065_, 0, v___x_3067_);
v___x_3069_ = v___x_3065_;
goto v_reusejp_3068_;
}
else
{
lean_object* v_reuseFailAlloc_3213_; 
v_reuseFailAlloc_3213_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3213_, 0, v___x_3067_);
lean_ctor_set(v_reuseFailAlloc_3213_, 1, v_nextMacroScope_3056_);
lean_ctor_set(v_reuseFailAlloc_3213_, 2, v_ngen_3057_);
lean_ctor_set(v_reuseFailAlloc_3213_, 3, v_auxDeclNGen_3058_);
lean_ctor_set(v_reuseFailAlloc_3213_, 4, v_traceState_3059_);
lean_ctor_set(v_reuseFailAlloc_3213_, 5, v___x_2982_);
lean_ctor_set(v_reuseFailAlloc_3213_, 6, v_recordedDeps_3060_);
lean_ctor_set(v_reuseFailAlloc_3213_, 7, v_messages_3061_);
lean_ctor_set(v_reuseFailAlloc_3213_, 8, v_infoState_3062_);
lean_ctor_set(v_reuseFailAlloc_3213_, 9, v_snapshotTasks_3063_);
v___x_3069_ = v_reuseFailAlloc_3213_;
goto v_reusejp_3068_;
}
v_reusejp_3068_:
{
lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v_mctx_3072_; lean_object* v_zetaDeltaFVarIds_3073_; lean_object* v_postponed_3074_; lean_object* v_diag_3075_; lean_object* v___x_3077_; uint8_t v_isShared_3078_; uint8_t v_isSharedCheck_3211_; 
v___x_3070_ = lean_st_ref_put(v___y_2914_, v___x_3069_);
v___x_3071_ = lean_st_ref_take(v___y_2912_);
v_mctx_3072_ = lean_ctor_get(v___x_3071_, 0);
v_zetaDeltaFVarIds_3073_ = lean_ctor_get(v___x_3071_, 2);
v_postponed_3074_ = lean_ctor_get(v___x_3071_, 3);
v_diag_3075_ = lean_ctor_get(v___x_3071_, 4);
v_isSharedCheck_3211_ = !lean_is_exclusive(v___x_3071_);
if (v_isSharedCheck_3211_ == 0)
{
lean_object* v_unused_3212_; 
v_unused_3212_ = lean_ctor_get(v___x_3071_, 1);
lean_dec(v_unused_3212_);
v___x_3077_ = v___x_3071_;
v_isShared_3078_ = v_isSharedCheck_3211_;
goto v_resetjp_3076_;
}
else
{
lean_inc(v_diag_3075_);
lean_inc(v_postponed_3074_);
lean_inc(v_zetaDeltaFVarIds_3073_);
lean_inc(v_mctx_3072_);
lean_dec(v___x_3071_);
v___x_3077_ = lean_box(0);
v_isShared_3078_ = v_isSharedCheck_3211_;
goto v_resetjp_3076_;
}
v_resetjp_3076_:
{
lean_object* v___x_3080_; 
lean_inc_ref(v___x_3000_);
if (v_isShared_3078_ == 0)
{
lean_ctor_set(v___x_3077_, 1, v___x_3000_);
v___x_3080_ = v___x_3077_;
goto v_reusejp_3079_;
}
else
{
lean_object* v_reuseFailAlloc_3210_; 
v_reuseFailAlloc_3210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3210_, 0, v_mctx_3072_);
lean_ctor_set(v_reuseFailAlloc_3210_, 1, v___x_3000_);
lean_ctor_set(v_reuseFailAlloc_3210_, 2, v_zetaDeltaFVarIds_3073_);
lean_ctor_set(v_reuseFailAlloc_3210_, 3, v_postponed_3074_);
lean_ctor_set(v_reuseFailAlloc_3210_, 4, v_diag_3075_);
v___x_3080_ = v_reuseFailAlloc_3210_;
goto v_reusejp_3079_;
}
v_reusejp_3079_:
{
lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; 
v___x_3081_ = lean_st_ref_put(v___y_2912_, v___x_3080_);
v___x_3082_ = l_Lean_Expr_const___override(v_name_3021_, v___x_2907_);
v___x_3083_ = l_Lean_mkAppN(v___x_3082_, v___x_2938_);
v___x_3084_ = lean_array_get(v___x_2901_, v_fs_2910_, v_val_2902_);
lean_dec_ref(v_fs_2910_);
v___x_3085_ = l_Lean_mkAppN(v___x_3084_, v___x_2940_);
lean_dec_ref(v___x_2940_);
v___x_3086_ = l_Lean_Meta_mkPProdSndM(v___x_3005_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_3086_) == 0)
{
lean_object* v_a_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; 
v_a_3087_ = lean_ctor_get(v___x_3086_, 0);
lean_inc(v_a_3087_);
lean_dec_ref_known(v___x_3086_, 1);
v___x_3088_ = l_Lean_Expr_app___override(v___x_3085_, v_a_3087_);
v___x_3089_ = l_Lean_Meta_mkEq(v___x_3083_, v___x_3088_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_3089_) == 0)
{
lean_object* v_a_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; 
v_a_3090_ = lean_ctor_get(v___x_3089_, 0);
lean_inc_n(v_a_3090_, 2);
lean_dec_ref_known(v___x_3089_, 1);
v___x_3091_ = lean_box(0);
v___x_3092_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_3090_, v___x_3091_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_3092_) == 0)
{
lean_object* v_a_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; 
v_a_3093_ = lean_ctor_get(v___x_3092_, 0);
lean_inc(v_a_3093_);
lean_dec_ref_known(v___x_3092_, 1);
v___x_3094_ = l_Lean_Expr_mvarId_x21(v_a_3093_);
v___x_3095_ = l_Lean_Expr_fvarId_x21(v___x_2899_);
lean_dec_ref(v___x_2899_);
v___x_3096_ = lean_mk_empty_array_with_capacity(v___x_2906_);
lean_dec(v___x_2906_);
v___x_3097_ = lean_box(0);
v___x_3098_ = l_Lean_MVarId_cases(v___x_3094_, v___x_3095_, v___x_3096_, v___x_2946_, v___x_3097_, v___x_2946_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_3098_) == 0)
{
lean_object* v_a_3099_; lean_object* v___x_3100_; size_t v_sz_3101_; lean_object* v___x_3102_; 
v_a_3099_ = lean_ctor_get(v___x_3098_, 0);
lean_inc(v_a_3099_);
lean_dec_ref_known(v___x_3098_, 1);
v___x_3100_ = lean_box(0);
v_sz_3101_ = lean_array_size(v_a_3099_);
v___x_3102_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__3(v_a_3099_, v_sz_3101_, v___x_2921_, v___x_3100_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
lean_dec(v_a_3099_);
if (lean_ptr_tag(v___x_3102_) == 0)
{
lean_object* v___x_3103_; lean_object* v_a_3104_; lean_object* v___x_3105_; 
lean_dec_ref_known(v___x_3102_, 1);
v___x_3103_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__4___redArg(v_a_3093_, v___y_2912_);
v_a_3104_ = lean_ctor_get(v___x_3103_, 0);
lean_inc(v_a_3104_);
lean_dec_ref(v___x_3103_);
v___x_3105_ = l_Lean_Meta_mkForallFVars(v___x_2938_, v_a_3090_, v___x_2946_, v___x_2903_, v___x_2903_, v___x_2947_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_3105_) == 0)
{
lean_object* v_a_3106_; lean_object* v___x_3107_; 
v_a_3106_ = lean_ctor_get(v___x_3105_, 0);
lean_inc(v_a_3106_);
lean_dec_ref_known(v___x_3105_, 1);
v___x_3107_ = l_Lean_Meta_mkLambdaFVars(v___x_2938_, v_a_3104_, v___x_2946_, v___x_2903_, v___x_2946_, v___x_2903_, v___x_2947_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_);
lean_dec_ref(v___x_2938_);
if (lean_ptr_tag(v___x_3107_) == 0)
{
lean_object* v_a_3108_; lean_object* v___x_3110_; 
v_a_3108_ = lean_ctor_get(v___x_3107_, 0);
lean_inc(v_a_3108_);
lean_dec_ref_known(v___x_3107_, 1);
lean_inc(v_brecOnEqName_2909_);
if (v_isShared_3024_ == 0)
{
lean_ctor_set(v___x_3023_, 2, v_a_3106_);
lean_ctor_set(v___x_3023_, 1, v_levelParams_2905_);
lean_ctor_set(v___x_3023_, 0, v_brecOnEqName_2909_);
v___x_3110_ = v___x_3023_;
goto v_reusejp_3109_;
}
else
{
lean_object* v_reuseFailAlloc_3161_; 
v_reuseFailAlloc_3161_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3161_, 0, v_brecOnEqName_2909_);
lean_ctor_set(v_reuseFailAlloc_3161_, 1, v_levelParams_2905_);
lean_ctor_set(v_reuseFailAlloc_3161_, 2, v_a_3106_);
v___x_3110_ = v_reuseFailAlloc_3161_;
goto v_reusejp_3109_;
}
v_reusejp_3109_:
{
lean_object* v___x_3111_; lean_object* v___x_3113_; 
v___x_3111_ = lean_box(0);
lean_inc(v_brecOnEqName_2909_);
if (v_isShared_2927_ == 0)
{
lean_ctor_set_tag(v___x_2926_, 1);
lean_ctor_set(v___x_2926_, 1, v___x_3111_);
lean_ctor_set(v___x_2926_, 0, v_brecOnEqName_2909_);
v___x_3113_ = v___x_2926_;
goto v_reusejp_3112_;
}
else
{
lean_object* v_reuseFailAlloc_3160_; 
v_reuseFailAlloc_3160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3160_, 0, v_brecOnEqName_2909_);
lean_ctor_set(v_reuseFailAlloc_3160_, 1, v___x_3111_);
v___x_3113_ = v_reuseFailAlloc_3160_;
goto v_reusejp_3112_;
}
v_reusejp_3112_:
{
lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v_a_3116_; lean_object* v___x_3117_; 
v___x_3114_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3114_, 0, v___x_3110_);
lean_ctor_set(v___x_3114_, 1, v_a_3108_);
lean_ctor_set(v___x_3114_, 2, v___x_3113_);
v___x_3115_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__5___redArg(v___x_3114_, v___y_2914_);
v_a_3116_ = lean_ctor_get(v___x_3115_, 0);
lean_inc(v_a_3116_);
lean_dec_ref(v___x_3115_);
v___x_3117_ = l_Lean_addDecl(v_a_3116_, v___x_2946_, v___y_2913_, v___y_2914_);
if (lean_ptr_tag(v___x_3117_) == 0)
{
lean_object* v___x_3119_; uint8_t v_isShared_3120_; uint8_t v_isSharedCheck_3158_; 
v_isSharedCheck_3158_ = !lean_is_exclusive(v___x_3117_);
if (v_isSharedCheck_3158_ == 0)
{
lean_object* v_unused_3159_; 
v_unused_3159_ = lean_ctor_get(v___x_3117_, 0);
lean_dec(v_unused_3159_);
v___x_3119_ = v___x_3117_;
v_isShared_3120_ = v_isSharedCheck_3158_;
goto v_resetjp_3118_;
}
else
{
lean_dec(v___x_3117_);
v___x_3119_ = lean_box(0);
v_isShared_3120_ = v_isSharedCheck_3158_;
goto v_resetjp_3118_;
}
v_resetjp_3118_:
{
lean_object* v___x_3121_; lean_object* v_env_3122_; lean_object* v_nextMacroScope_3123_; lean_object* v_ngen_3124_; lean_object* v_auxDeclNGen_3125_; lean_object* v_traceState_3126_; lean_object* v_recordedDeps_3127_; lean_object* v_messages_3128_; lean_object* v_infoState_3129_; lean_object* v_snapshotTasks_3130_; lean_object* v___x_3132_; uint8_t v_isShared_3133_; uint8_t v_isSharedCheck_3156_; 
v___x_3121_ = lean_st_ref_take(v___y_2914_);
v_env_3122_ = lean_ctor_get(v___x_3121_, 0);
v_nextMacroScope_3123_ = lean_ctor_get(v___x_3121_, 1);
v_ngen_3124_ = lean_ctor_get(v___x_3121_, 2);
v_auxDeclNGen_3125_ = lean_ctor_get(v___x_3121_, 3);
v_traceState_3126_ = lean_ctor_get(v___x_3121_, 4);
v_recordedDeps_3127_ = lean_ctor_get(v___x_3121_, 6);
v_messages_3128_ = lean_ctor_get(v___x_3121_, 7);
v_infoState_3129_ = lean_ctor_get(v___x_3121_, 8);
v_snapshotTasks_3130_ = lean_ctor_get(v___x_3121_, 9);
v_isSharedCheck_3156_ = !lean_is_exclusive(v___x_3121_);
if (v_isSharedCheck_3156_ == 0)
{
lean_object* v_unused_3157_; 
v_unused_3157_ = lean_ctor_get(v___x_3121_, 5);
lean_dec(v_unused_3157_);
v___x_3132_ = v___x_3121_;
v_isShared_3133_ = v_isSharedCheck_3156_;
goto v_resetjp_3131_;
}
else
{
lean_inc(v_snapshotTasks_3130_);
lean_inc(v_infoState_3129_);
lean_inc(v_messages_3128_);
lean_inc(v_recordedDeps_3127_);
lean_inc(v_traceState_3126_);
lean_inc(v_auxDeclNGen_3125_);
lean_inc(v_ngen_3124_);
lean_inc(v_nextMacroScope_3123_);
lean_inc(v_env_3122_);
lean_dec(v___x_3121_);
v___x_3132_ = lean_box(0);
v_isShared_3133_ = v_isSharedCheck_3156_;
goto v_resetjp_3131_;
}
v_resetjp_3131_:
{
lean_object* v___x_3134_; lean_object* v___x_3136_; 
v___x_3134_ = l_Lean_addProtected(v_env_3122_, v_brecOnEqName_2909_);
if (v_isShared_3133_ == 0)
{
lean_ctor_set(v___x_3132_, 5, v___x_2982_);
lean_ctor_set(v___x_3132_, 0, v___x_3134_);
v___x_3136_ = v___x_3132_;
goto v_reusejp_3135_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v___x_3134_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v_nextMacroScope_3123_);
lean_ctor_set(v_reuseFailAlloc_3155_, 2, v_ngen_3124_);
lean_ctor_set(v_reuseFailAlloc_3155_, 3, v_auxDeclNGen_3125_);
lean_ctor_set(v_reuseFailAlloc_3155_, 4, v_traceState_3126_);
lean_ctor_set(v_reuseFailAlloc_3155_, 5, v___x_2982_);
lean_ctor_set(v_reuseFailAlloc_3155_, 6, v_recordedDeps_3127_);
lean_ctor_set(v_reuseFailAlloc_3155_, 7, v_messages_3128_);
lean_ctor_set(v_reuseFailAlloc_3155_, 8, v_infoState_3129_);
lean_ctor_set(v_reuseFailAlloc_3155_, 9, v_snapshotTasks_3130_);
v___x_3136_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3135_;
}
v_reusejp_3135_:
{
lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v_mctx_3139_; lean_object* v_zetaDeltaFVarIds_3140_; lean_object* v_postponed_3141_; lean_object* v_diag_3142_; lean_object* v___x_3144_; uint8_t v_isShared_3145_; uint8_t v_isSharedCheck_3153_; 
v___x_3137_ = lean_st_ref_put(v___y_2914_, v___x_3136_);
v___x_3138_ = lean_st_ref_take(v___y_2912_);
v_mctx_3139_ = lean_ctor_get(v___x_3138_, 0);
v_zetaDeltaFVarIds_3140_ = lean_ctor_get(v___x_3138_, 2);
v_postponed_3141_ = lean_ctor_get(v___x_3138_, 3);
v_diag_3142_ = lean_ctor_get(v___x_3138_, 4);
v_isSharedCheck_3153_ = !lean_is_exclusive(v___x_3138_);
if (v_isSharedCheck_3153_ == 0)
{
lean_object* v_unused_3154_; 
v_unused_3154_ = lean_ctor_get(v___x_3138_, 1);
lean_dec(v_unused_3154_);
v___x_3144_ = v___x_3138_;
v_isShared_3145_ = v_isSharedCheck_3153_;
goto v_resetjp_3143_;
}
else
{
lean_inc(v_diag_3142_);
lean_inc(v_postponed_3141_);
lean_inc(v_zetaDeltaFVarIds_3140_);
lean_inc(v_mctx_3139_);
lean_dec(v___x_3138_);
v___x_3144_ = lean_box(0);
v_isShared_3145_ = v_isSharedCheck_3153_;
goto v_resetjp_3143_;
}
v_resetjp_3143_:
{
lean_object* v___x_3147_; 
if (v_isShared_3145_ == 0)
{
lean_ctor_set(v___x_3144_, 1, v___x_3000_);
v___x_3147_ = v___x_3144_;
goto v_reusejp_3146_;
}
else
{
lean_object* v_reuseFailAlloc_3152_; 
v_reuseFailAlloc_3152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3152_, 0, v_mctx_3139_);
lean_ctor_set(v_reuseFailAlloc_3152_, 1, v___x_3000_);
lean_ctor_set(v_reuseFailAlloc_3152_, 2, v_zetaDeltaFVarIds_3140_);
lean_ctor_set(v_reuseFailAlloc_3152_, 3, v_postponed_3141_);
lean_ctor_set(v_reuseFailAlloc_3152_, 4, v_diag_3142_);
v___x_3147_ = v_reuseFailAlloc_3152_;
goto v_reusejp_3146_;
}
v_reusejp_3146_:
{
lean_object* v___x_3148_; lean_object* v___x_3150_; 
v___x_3148_ = lean_st_ref_put(v___y_2912_, v___x_3147_);
if (v_isShared_3120_ == 0)
{
lean_ctor_set(v___x_3119_, 0, v___x_3100_);
v___x_3150_ = v___x_3119_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3151_; 
v_reuseFailAlloc_3151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3151_, 0, v___x_3100_);
v___x_3150_ = v_reuseFailAlloc_3151_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
return v___x_3150_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v___x_3000_, 9);
lean_dec(v_brecOnEqName_2909_);
return v___x_3117_;
}
}
}
}
else
{
lean_object* v_a_3162_; lean_object* v___x_3164_; uint8_t v_isShared_3165_; uint8_t v_isSharedCheck_3169_; 
lean_dec(v_a_3106_);
lean_del_object(v___x_3023_);
lean_dec_ref_known(v___x_3000_, 9);
lean_del_object(v___x_2926_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_levelParams_2905_);
v_a_3162_ = lean_ctor_get(v___x_3107_, 0);
v_isSharedCheck_3169_ = !lean_is_exclusive(v___x_3107_);
if (v_isSharedCheck_3169_ == 0)
{
v___x_3164_ = v___x_3107_;
v_isShared_3165_ = v_isSharedCheck_3169_;
goto v_resetjp_3163_;
}
else
{
lean_inc(v_a_3162_);
lean_dec(v___x_3107_);
v___x_3164_ = lean_box(0);
v_isShared_3165_ = v_isSharedCheck_3169_;
goto v_resetjp_3163_;
}
v_resetjp_3163_:
{
lean_object* v___x_3167_; 
if (v_isShared_3165_ == 0)
{
v___x_3167_ = v___x_3164_;
goto v_reusejp_3166_;
}
else
{
lean_object* v_reuseFailAlloc_3168_; 
v_reuseFailAlloc_3168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3168_, 0, v_a_3162_);
v___x_3167_ = v_reuseFailAlloc_3168_;
goto v_reusejp_3166_;
}
v_reusejp_3166_:
{
return v___x_3167_;
}
}
}
}
else
{
lean_object* v_a_3170_; lean_object* v___x_3172_; uint8_t v_isShared_3173_; uint8_t v_isSharedCheck_3177_; 
lean_dec(v_a_3104_);
lean_del_object(v___x_3023_);
lean_dec_ref_known(v___x_3000_, 9);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_levelParams_2905_);
v_a_3170_ = lean_ctor_get(v___x_3105_, 0);
v_isSharedCheck_3177_ = !lean_is_exclusive(v___x_3105_);
if (v_isSharedCheck_3177_ == 0)
{
v___x_3172_ = v___x_3105_;
v_isShared_3173_ = v_isSharedCheck_3177_;
goto v_resetjp_3171_;
}
else
{
lean_inc(v_a_3170_);
lean_dec(v___x_3105_);
v___x_3172_ = lean_box(0);
v_isShared_3173_ = v_isSharedCheck_3177_;
goto v_resetjp_3171_;
}
v_resetjp_3171_:
{
lean_object* v___x_3175_; 
if (v_isShared_3173_ == 0)
{
v___x_3175_ = v___x_3172_;
goto v_reusejp_3174_;
}
else
{
lean_object* v_reuseFailAlloc_3176_; 
v_reuseFailAlloc_3176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3176_, 0, v_a_3170_);
v___x_3175_ = v_reuseFailAlloc_3176_;
goto v_reusejp_3174_;
}
v_reusejp_3174_:
{
return v___x_3175_;
}
}
}
}
else
{
lean_dec(v_a_3093_);
lean_dec(v_a_3090_);
lean_del_object(v___x_3023_);
lean_dec_ref_known(v___x_3000_, 9);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_levelParams_2905_);
return v___x_3102_;
}
}
else
{
lean_object* v_a_3178_; lean_object* v___x_3180_; uint8_t v_isShared_3181_; uint8_t v_isSharedCheck_3185_; 
lean_dec(v_a_3093_);
lean_dec(v_a_3090_);
lean_del_object(v___x_3023_);
lean_dec_ref_known(v___x_3000_, 9);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_levelParams_2905_);
v_a_3178_ = lean_ctor_get(v___x_3098_, 0);
v_isSharedCheck_3185_ = !lean_is_exclusive(v___x_3098_);
if (v_isSharedCheck_3185_ == 0)
{
v___x_3180_ = v___x_3098_;
v_isShared_3181_ = v_isSharedCheck_3185_;
goto v_resetjp_3179_;
}
else
{
lean_inc(v_a_3178_);
lean_dec(v___x_3098_);
v___x_3180_ = lean_box(0);
v_isShared_3181_ = v_isSharedCheck_3185_;
goto v_resetjp_3179_;
}
v_resetjp_3179_:
{
lean_object* v___x_3183_; 
if (v_isShared_3181_ == 0)
{
v___x_3183_ = v___x_3180_;
goto v_reusejp_3182_;
}
else
{
lean_object* v_reuseFailAlloc_3184_; 
v_reuseFailAlloc_3184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3184_, 0, v_a_3178_);
v___x_3183_ = v_reuseFailAlloc_3184_;
goto v_reusejp_3182_;
}
v_reusejp_3182_:
{
return v___x_3183_;
}
}
}
}
else
{
lean_object* v_a_3186_; lean_object* v___x_3188_; uint8_t v_isShared_3189_; uint8_t v_isSharedCheck_3193_; 
lean_dec(v_a_3090_);
lean_del_object(v___x_3023_);
lean_dec_ref_known(v___x_3000_, 9);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec_ref(v___x_2899_);
v_a_3186_ = lean_ctor_get(v___x_3092_, 0);
v_isSharedCheck_3193_ = !lean_is_exclusive(v___x_3092_);
if (v_isSharedCheck_3193_ == 0)
{
v___x_3188_ = v___x_3092_;
v_isShared_3189_ = v_isSharedCheck_3193_;
goto v_resetjp_3187_;
}
else
{
lean_inc(v_a_3186_);
lean_dec(v___x_3092_);
v___x_3188_ = lean_box(0);
v_isShared_3189_ = v_isSharedCheck_3193_;
goto v_resetjp_3187_;
}
v_resetjp_3187_:
{
lean_object* v___x_3191_; 
if (v_isShared_3189_ == 0)
{
v___x_3191_ = v___x_3188_;
goto v_reusejp_3190_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v_a_3186_);
v___x_3191_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3190_;
}
v_reusejp_3190_:
{
return v___x_3191_;
}
}
}
}
else
{
lean_object* v_a_3194_; lean_object* v___x_3196_; uint8_t v_isShared_3197_; uint8_t v_isSharedCheck_3201_; 
lean_del_object(v___x_3023_);
lean_dec_ref_known(v___x_3000_, 9);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec_ref(v___x_2899_);
v_a_3194_ = lean_ctor_get(v___x_3089_, 0);
v_isSharedCheck_3201_ = !lean_is_exclusive(v___x_3089_);
if (v_isSharedCheck_3201_ == 0)
{
v___x_3196_ = v___x_3089_;
v_isShared_3197_ = v_isSharedCheck_3201_;
goto v_resetjp_3195_;
}
else
{
lean_inc(v_a_3194_);
lean_dec(v___x_3089_);
v___x_3196_ = lean_box(0);
v_isShared_3197_ = v_isSharedCheck_3201_;
goto v_resetjp_3195_;
}
v_resetjp_3195_:
{
lean_object* v___x_3199_; 
if (v_isShared_3197_ == 0)
{
v___x_3199_ = v___x_3196_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v_a_3194_);
v___x_3199_ = v_reuseFailAlloc_3200_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
return v___x_3199_;
}
}
}
}
else
{
lean_object* v_a_3202_; lean_object* v___x_3204_; uint8_t v_isShared_3205_; uint8_t v_isSharedCheck_3209_; 
lean_dec_ref(v___x_3085_);
lean_dec_ref(v___x_3083_);
lean_del_object(v___x_3023_);
lean_dec_ref_known(v___x_3000_, 9);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec_ref(v___x_2899_);
v_a_3202_ = lean_ctor_get(v___x_3086_, 0);
v_isSharedCheck_3209_ = !lean_is_exclusive(v___x_3086_);
if (v_isSharedCheck_3209_ == 0)
{
v___x_3204_ = v___x_3086_;
v_isShared_3205_ = v_isSharedCheck_3209_;
goto v_resetjp_3203_;
}
else
{
lean_inc(v_a_3202_);
lean_dec(v___x_3086_);
v___x_3204_ = lean_box(0);
v_isShared_3205_ = v_isSharedCheck_3209_;
goto v_resetjp_3203_;
}
v_resetjp_3203_:
{
lean_object* v___x_3207_; 
if (v_isShared_3205_ == 0)
{
v___x_3207_ = v___x_3204_;
goto v_reusejp_3206_;
}
else
{
lean_object* v_reuseFailAlloc_3208_; 
v_reuseFailAlloc_3208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3208_, 0, v_a_3202_);
v___x_3207_ = v_reuseFailAlloc_3208_;
goto v_reusejp_3206_;
}
v_reusejp_3206_:
{
return v___x_3207_;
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
else
{
lean_dec(v_a_3013_);
lean_dec_ref(v___x_3005_);
lean_dec_ref_known(v___x_3000_, 9);
lean_dec_ref(v___x_2940_);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec_ref(v_fs_2910_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v___x_2907_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec_ref(v___x_2899_);
return v___x_3019_;
}
}
}
}
else
{
lean_object* v_a_3227_; lean_object* v___x_3229_; uint8_t v_isShared_3230_; uint8_t v_isSharedCheck_3234_; 
lean_dec(v_a_3009_);
lean_dec_ref(v___x_3005_);
lean_dec_ref_known(v___x_3000_, 9);
lean_dec_ref(v___x_2940_);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec_ref(v_fs_2910_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_brecOnName_2908_);
lean_dec(v___x_2907_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec_ref(v___x_2899_);
v_a_3227_ = lean_ctor_get(v___x_3010_, 0);
v_isSharedCheck_3234_ = !lean_is_exclusive(v___x_3010_);
if (v_isSharedCheck_3234_ == 0)
{
v___x_3229_ = v___x_3010_;
v_isShared_3230_ = v_isSharedCheck_3234_;
goto v_resetjp_3228_;
}
else
{
lean_inc(v_a_3227_);
lean_dec(v___x_3010_);
v___x_3229_ = lean_box(0);
v_isShared_3230_ = v_isSharedCheck_3234_;
goto v_resetjp_3228_;
}
v_resetjp_3228_:
{
lean_object* v___x_3232_; 
if (v_isShared_3230_ == 0)
{
v___x_3232_ = v___x_3229_;
goto v_reusejp_3231_;
}
else
{
lean_object* v_reuseFailAlloc_3233_; 
v_reuseFailAlloc_3233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3233_, 0, v_a_3227_);
v___x_3232_ = v_reuseFailAlloc_3233_;
goto v_reusejp_3231_;
}
v_reusejp_3231_:
{
return v___x_3232_;
}
}
}
}
else
{
lean_object* v_a_3235_; lean_object* v___x_3237_; uint8_t v_isShared_3238_; uint8_t v_isSharedCheck_3242_; 
lean_dec_ref(v___x_3005_);
lean_dec_ref_known(v___x_3000_, 9);
lean_dec_ref(v___x_2941_);
lean_dec_ref(v___x_2940_);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec_ref(v_fs_2910_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_brecOnName_2908_);
lean_dec(v___x_2907_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec_ref(v___x_2899_);
v_a_3235_ = lean_ctor_get(v___x_3008_, 0);
v_isSharedCheck_3242_ = !lean_is_exclusive(v___x_3008_);
if (v_isSharedCheck_3242_ == 0)
{
v___x_3237_ = v___x_3008_;
v_isShared_3238_ = v_isSharedCheck_3242_;
goto v_resetjp_3236_;
}
else
{
lean_inc(v_a_3235_);
lean_dec(v___x_3008_);
v___x_3237_ = lean_box(0);
v_isShared_3238_ = v_isSharedCheck_3242_;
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
lean_object* v_reuseFailAlloc_3241_; 
v_reuseFailAlloc_3241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3241_, 0, v_a_3235_);
v___x_3240_ = v_reuseFailAlloc_3241_;
goto v_reusejp_3239_;
}
v_reusejp_3239_:
{
return v___x_3240_;
}
}
}
}
else
{
lean_object* v_a_3243_; lean_object* v___x_3245_; uint8_t v_isShared_3246_; uint8_t v_isSharedCheck_3250_; 
lean_dec_ref(v___x_3005_);
lean_dec_ref_known(v___x_3000_, 9);
lean_dec_ref(v___x_2941_);
lean_dec_ref(v___x_2940_);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec_ref(v_fs_2910_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_brecOnName_2908_);
lean_dec(v___x_2907_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec_ref(v___x_2899_);
v_a_3243_ = lean_ctor_get(v___x_3006_, 0);
v_isSharedCheck_3250_ = !lean_is_exclusive(v___x_3006_);
if (v_isSharedCheck_3250_ == 0)
{
v___x_3245_ = v___x_3006_;
v_isShared_3246_ = v_isSharedCheck_3250_;
goto v_resetjp_3244_;
}
else
{
lean_inc(v_a_3243_);
lean_dec(v___x_3006_);
v___x_3245_ = lean_box(0);
v_isShared_3246_ = v_isSharedCheck_3250_;
goto v_resetjp_3244_;
}
v_resetjp_3244_:
{
lean_object* v___x_3248_; 
if (v_isShared_3246_ == 0)
{
v___x_3248_ = v___x_3245_;
goto v_reusejp_3247_;
}
else
{
lean_object* v_reuseFailAlloc_3249_; 
v_reuseFailAlloc_3249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3249_, 0, v_a_3243_);
v___x_3248_ = v_reuseFailAlloc_3249_;
goto v_reusejp_3247_;
}
v_reusejp_3247_:
{
return v___x_3248_;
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
lean_dec(v_a_2954_);
lean_dec_ref(v___x_2941_);
lean_dec_ref(v___x_2940_);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec_ref(v_fs_2910_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_brecOnName_2908_);
lean_dec(v___x_2907_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec(v_brecOnGoName_2904_);
lean_dec_ref(v___x_2899_);
return v___x_2960_;
}
}
}
}
else
{
lean_object* v_a_3263_; lean_object* v___x_3265_; uint8_t v_isShared_3266_; uint8_t v_isSharedCheck_3270_; 
lean_dec(v_a_2949_);
lean_dec_ref(v___x_2941_);
lean_dec_ref(v___x_2940_);
lean_dec_ref(v___x_2938_);
lean_del_object(v___x_2926_);
lean_dec_ref(v_fs_2910_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_brecOnName_2908_);
lean_dec(v___x_2907_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec(v_brecOnGoName_2904_);
lean_dec_ref(v___x_2899_);
v_a_3263_ = lean_ctor_get(v___x_2950_, 0);
v_isSharedCheck_3270_ = !lean_is_exclusive(v___x_2950_);
if (v_isSharedCheck_3270_ == 0)
{
v___x_3265_ = v___x_2950_;
v_isShared_3266_ = v_isSharedCheck_3270_;
goto v_resetjp_3264_;
}
else
{
lean_inc(v_a_3263_);
lean_dec(v___x_2950_);
v___x_3265_ = lean_box(0);
v_isShared_3266_ = v_isSharedCheck_3270_;
goto v_resetjp_3264_;
}
v_resetjp_3264_:
{
lean_object* v___x_3268_; 
if (v_isShared_3266_ == 0)
{
v___x_3268_ = v___x_3265_;
goto v_reusejp_3267_;
}
else
{
lean_object* v_reuseFailAlloc_3269_; 
v_reuseFailAlloc_3269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3269_, 0, v_a_3263_);
v___x_3268_ = v_reuseFailAlloc_3269_;
goto v_reusejp_3267_;
}
v_reusejp_3267_:
{
return v___x_3268_;
}
}
}
}
else
{
lean_object* v_a_3271_; lean_object* v___x_3273_; uint8_t v_isShared_3274_; uint8_t v_isSharedCheck_3278_; 
lean_dec_ref(v___x_2941_);
lean_dec_ref(v___x_2940_);
lean_dec_ref(v___x_2938_);
lean_dec_ref(v___x_2932_);
lean_del_object(v___x_2926_);
lean_dec_ref(v_fs_2910_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_brecOnName_2908_);
lean_dec(v___x_2907_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec(v_brecOnGoName_2904_);
lean_dec_ref(v___x_2899_);
v_a_3271_ = lean_ctor_get(v___x_2948_, 0);
v_isSharedCheck_3278_ = !lean_is_exclusive(v___x_2948_);
if (v_isSharedCheck_3278_ == 0)
{
v___x_3273_ = v___x_2948_;
v_isShared_3274_ = v_isSharedCheck_3278_;
goto v_resetjp_3272_;
}
else
{
lean_inc(v_a_3271_);
lean_dec(v___x_2948_);
v___x_3273_ = lean_box(0);
v_isShared_3274_ = v_isSharedCheck_3278_;
goto v_resetjp_3272_;
}
v_resetjp_3272_:
{
lean_object* v___x_3276_; 
if (v_isShared_3274_ == 0)
{
v___x_3276_ = v___x_3273_;
goto v_reusejp_3275_;
}
else
{
lean_object* v_reuseFailAlloc_3277_; 
v_reuseFailAlloc_3277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3277_, 0, v_a_3271_);
v___x_3276_ = v_reuseFailAlloc_3277_;
goto v_reusejp_3275_;
}
v_reusejp_3275_:
{
return v___x_3276_;
}
}
}
}
else
{
lean_object* v_a_3279_; lean_object* v___x_3281_; uint8_t v_isShared_3282_; uint8_t v_isSharedCheck_3286_; 
lean_dec_ref(v___x_2941_);
lean_dec_ref(v___x_2940_);
lean_dec_ref(v___x_2938_);
lean_dec_ref(v___x_2932_);
lean_del_object(v___x_2926_);
lean_dec_ref(v_fs_2910_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_brecOnName_2908_);
lean_dec(v___x_2907_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec(v_brecOnGoName_2904_);
lean_dec_ref(v___x_2899_);
v_a_3279_ = lean_ctor_get(v___x_2944_, 0);
v_isSharedCheck_3286_ = !lean_is_exclusive(v___x_2944_);
if (v_isSharedCheck_3286_ == 0)
{
v___x_3281_ = v___x_2944_;
v_isShared_3282_ = v_isSharedCheck_3286_;
goto v_resetjp_3280_;
}
else
{
lean_inc(v_a_3279_);
lean_dec(v___x_2944_);
v___x_3281_ = lean_box(0);
v_isShared_3282_ = v_isSharedCheck_3286_;
goto v_resetjp_3280_;
}
v_resetjp_3280_:
{
lean_object* v___x_3284_; 
if (v_isShared_3282_ == 0)
{
v___x_3284_ = v___x_3281_;
goto v_reusejp_3283_;
}
else
{
lean_object* v_reuseFailAlloc_3285_; 
v_reuseFailAlloc_3285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3285_, 0, v_a_3279_);
v___x_3284_ = v_reuseFailAlloc_3285_;
goto v_reusejp_3283_;
}
v_reusejp_3283_:
{
return v___x_3284_;
}
}
}
}
else
{
lean_object* v_a_3287_; lean_object* v___x_3289_; uint8_t v_isShared_3290_; uint8_t v_isSharedCheck_3294_; 
lean_del_object(v___x_2926_);
lean_dec_ref(v_fs_2910_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_brecOnName_2908_);
lean_dec(v___x_2907_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec(v_brecOnGoName_2904_);
lean_dec_ref(v___x_2899_);
lean_dec_ref(v___x_2898_);
lean_dec_ref(v___x_2897_);
lean_dec_ref(v___x_2893_);
lean_dec_ref(v___x_2891_);
v_a_3287_ = lean_ctor_get(v___x_2929_, 0);
v_isSharedCheck_3294_ = !lean_is_exclusive(v___x_2929_);
if (v_isSharedCheck_3294_ == 0)
{
v___x_3289_ = v___x_2929_;
v_isShared_3290_ = v_isSharedCheck_3294_;
goto v_resetjp_3288_;
}
else
{
lean_inc(v_a_3287_);
lean_dec(v___x_2929_);
v___x_3289_ = lean_box(0);
v_isShared_3290_ = v_isSharedCheck_3294_;
goto v_resetjp_3288_;
}
v_resetjp_3288_:
{
lean_object* v___x_3292_; 
if (v_isShared_3290_ == 0)
{
v___x_3292_ = v___x_3289_;
goto v_reusejp_3291_;
}
else
{
lean_object* v_reuseFailAlloc_3293_; 
v_reuseFailAlloc_3293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3293_, 0, v_a_3287_);
v___x_3292_ = v_reuseFailAlloc_3293_;
goto v_reusejp_3291_;
}
v_reusejp_3291_:
{
return v___x_3292_;
}
}
}
}
}
else
{
lean_object* v_a_3297_; lean_object* v___x_3299_; uint8_t v_isShared_3300_; uint8_t v_isSharedCheck_3304_; 
lean_dec_ref(v_fs_2910_);
lean_dec(v_brecOnEqName_2909_);
lean_dec(v_brecOnName_2908_);
lean_dec(v___x_2907_);
lean_dec(v___x_2906_);
lean_dec(v_levelParams_2905_);
lean_dec(v_brecOnGoName_2904_);
lean_dec_ref(v___x_2899_);
lean_dec_ref(v___x_2898_);
lean_dec_ref(v___x_2897_);
lean_dec_ref(v___x_2893_);
lean_dec_ref(v___x_2891_);
lean_dec(v___x_2888_);
v_a_3297_ = lean_ctor_get(v___x_2922_, 0);
v_isSharedCheck_3304_ = !lean_is_exclusive(v___x_2922_);
if (v_isSharedCheck_3304_ == 0)
{
v___x_3299_ = v___x_2922_;
v_isShared_3300_ = v_isSharedCheck_3304_;
goto v_resetjp_3298_;
}
else
{
lean_inc(v_a_3297_);
lean_dec(v___x_2922_);
v___x_3299_ = lean_box(0);
v_isShared_3300_ = v_isSharedCheck_3304_;
goto v_resetjp_3298_;
}
v_resetjp_3298_:
{
lean_object* v___x_3302_; 
if (v_isShared_3300_ == 0)
{
v___x_3302_ = v___x_3299_;
goto v_reusejp_3301_;
}
else
{
lean_object* v_reuseFailAlloc_3303_; 
v_reuseFailAlloc_3303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3303_, 0, v_a_3297_);
v___x_3302_ = v_reuseFailAlloc_3303_;
goto v_reusejp_3301_;
}
v_reusejp_3301_:
{
return v___x_3302_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1___boxed(lean_object** _args){
lean_object* v___x_3305_ = _args[0];
lean_object* v_tail_3306_ = _args[1];
lean_object* v_recName_3307_ = _args[2];
lean_object* v___x_3308_ = _args[3];
lean_object* v___x_3309_ = _args[4];
lean_object* v___x_3310_ = _args[5];
lean_object* v___x_3311_ = _args[6];
lean_object* v___x_3312_ = _args[7];
lean_object* v___x_3313_ = _args[8];
lean_object* v___x_3314_ = _args[9];
lean_object* v___x_3315_ = _args[10];
lean_object* v___x_3316_ = _args[11];
lean_object* v___x_3317_ = _args[12];
lean_object* v___x_3318_ = _args[13];
lean_object* v_val_3319_ = _args[14];
lean_object* v___x_3320_ = _args[15];
lean_object* v_brecOnGoName_3321_ = _args[16];
lean_object* v_levelParams_3322_ = _args[17];
lean_object* v___x_3323_ = _args[18];
lean_object* v___x_3324_ = _args[19];
lean_object* v_brecOnName_3325_ = _args[20];
lean_object* v_brecOnEqName_3326_ = _args[21];
lean_object* v_fs_3327_ = _args[22];
lean_object* v___y_3328_ = _args[23];
lean_object* v___y_3329_ = _args[24];
lean_object* v___y_3330_ = _args[25];
lean_object* v___y_3331_ = _args[26];
lean_object* v___y_3332_ = _args[27];
_start:
{
uint8_t v___x_32236__boxed_3333_; lean_object* v_res_3334_; 
v___x_32236__boxed_3333_ = lean_unbox(v___x_3320_);
v_res_3334_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1(v___x_3305_, v_tail_3306_, v_recName_3307_, v___x_3308_, v___x_3309_, v___x_3310_, v___x_3311_, v___x_3312_, v___x_3313_, v___x_3314_, v___x_3315_, v___x_3316_, v___x_3317_, v___x_3318_, v_val_3319_, v___x_32236__boxed_3333_, v_brecOnGoName_3321_, v_levelParams_3322_, v___x_3323_, v___x_3324_, v_brecOnName_3325_, v_brecOnEqName_3326_, v_fs_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_);
lean_dec(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec_ref(v___y_3328_);
lean_dec(v_val_3319_);
lean_dec_ref(v___x_3318_);
lean_dec(v___x_3317_);
lean_dec_ref(v___x_3313_);
lean_dec(v___x_3312_);
lean_dec(v___x_3311_);
return v_res_3334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0(lean_object* v_targs_3335_, lean_object* v_a_3336_, uint8_t v___x_3337_, lean_object* v_f_3338_, lean_object* v___y_3339_, lean_object* v___y_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_){
_start:
{
lean_object* v___x_3344_; lean_object* v___x_3345_; uint8_t v___x_3346_; uint8_t v___x_3347_; lean_object* v___x_3348_; 
lean_inc_ref(v_targs_3335_);
v___x_3344_ = lean_array_push(v_targs_3335_, v_f_3338_);
v___x_3345_ = l_Lean_mkAppN(v_a_3336_, v_targs_3335_);
lean_dec_ref(v_targs_3335_);
v___x_3346_ = 0;
v___x_3347_ = 1;
v___x_3348_ = l_Lean_Meta_mkForallFVars(v___x_3344_, v___x_3345_, v___x_3346_, v___x_3337_, v___x_3337_, v___x_3347_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_);
lean_dec_ref(v___x_3344_);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0___boxed(lean_object* v_targs_3349_, lean_object* v_a_3350_, lean_object* v___x_3351_, lean_object* v_f_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_){
_start:
{
uint8_t v___x_32961__boxed_3358_; lean_object* v_res_3359_; 
v___x_32961__boxed_3358_ = lean_unbox(v___x_3351_);
v_res_3359_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0(v_targs_3349_, v_a_3350_, v___x_32961__boxed_3358_, v_f_3352_, v___y_3353_, v___y_3354_, v___y_3355_, v___y_3356_);
lean_dec(v___y_3356_);
lean_dec_ref(v___y_3355_);
lean_dec(v___y_3354_);
lean_dec_ref(v___y_3353_);
return v_res_3359_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1(lean_object* v_a_3363_, uint8_t v___x_3364_, lean_object* v___x_3365_, lean_object* v_targs_3366_, lean_object* v_x_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_){
_start:
{
lean_object* v___x_3373_; lean_object* v___f_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___x_3373_ = lean_box(v___x_3364_);
lean_inc_ref(v_targs_3366_);
v___f_3374_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__0___boxed), 9, 3);
lean_closure_set(v___f_3374_, 0, v_targs_3366_);
lean_closure_set(v___f_3374_, 1, v_a_3363_);
lean_closure_set(v___f_3374_, 2, v___x_3373_);
v___x_3375_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___closed__1));
v___x_3376_ = l_Lean_mkAppN(v___x_3365_, v_targs_3366_);
lean_dec_ref(v_targs_3366_);
v___x_3377_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2___redArg(v___x_3375_, v___x_3376_, v___f_3374_, v___y_3368_, v___y_3369_, v___y_3370_, v___y_3371_);
return v___x_3377_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___boxed(lean_object* v_a_3378_, lean_object* v___x_3379_, lean_object* v___x_3380_, lean_object* v_targs_3381_, lean_object* v_x_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_){
_start:
{
uint8_t v___x_32995__boxed_3388_; lean_object* v_res_3389_; 
v___x_32995__boxed_3388_ = lean_unbox(v___x_3379_);
v_res_3389_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1(v_a_3378_, v___x_32995__boxed_3388_, v___x_3380_, v_targs_3381_, v_x_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_);
lean_dec(v___y_3386_);
lean_dec_ref(v___y_3385_);
lean_dec(v___y_3384_);
lean_dec_ref(v___y_3383_);
lean_dec_ref(v_x_3382_);
return v_res_3389_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2(lean_object* v_a_3390_, lean_object* v_x_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_){
_start:
{
lean_object* v___x_3397_; 
v___x_3397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3397_, 0, v_a_3390_);
return v___x_3397_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2___boxed(lean_object* v_a_3398_, lean_object* v_x_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_){
_start:
{
lean_object* v_res_3405_; 
v_res_3405_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2(v_a_3398_, v_x_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_);
lean_dec(v___y_3403_);
lean_dec_ref(v___y_3402_);
lean_dec(v___y_3401_);
lean_dec_ref(v___y_3400_);
lean_dec_ref(v_x_3399_);
return v_res_3405_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6(lean_object* v___x_3407_, lean_object* v___x_3408_, lean_object* v_as_3409_, size_t v_sz_3410_, size_t v_i_3411_, lean_object* v_b_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_){
_start:
{
uint8_t v___x_3418_; 
v___x_3418_ = lean_usize_dec_lt(v_i_3411_, v_sz_3410_);
if (v___x_3418_ == 0)
{
lean_object* v___x_3419_; 
v___x_3419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3419_, 0, v_b_3412_);
return v___x_3419_;
}
else
{
lean_object* v_snd_3420_; lean_object* v_fst_3421_; lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3518_; 
v_snd_3420_ = lean_ctor_get(v_b_3412_, 1);
v_fst_3421_ = lean_ctor_get(v_b_3412_, 0);
v_isSharedCheck_3518_ = !lean_is_exclusive(v_b_3412_);
if (v_isSharedCheck_3518_ == 0)
{
v___x_3423_ = v_b_3412_;
v_isShared_3424_ = v_isSharedCheck_3518_;
goto v_resetjp_3422_;
}
else
{
lean_inc(v_snd_3420_);
lean_inc(v_fst_3421_);
lean_dec(v_b_3412_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3518_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v_fst_3425_; lean_object* v_snd_3426_; lean_object* v___x_3428_; uint8_t v_isShared_3429_; uint8_t v_isSharedCheck_3517_; 
v_fst_3425_ = lean_ctor_get(v_snd_3420_, 0);
v_snd_3426_ = lean_ctor_get(v_snd_3420_, 1);
v_isSharedCheck_3517_ = !lean_is_exclusive(v_snd_3420_);
if (v_isSharedCheck_3517_ == 0)
{
v___x_3428_ = v_snd_3420_;
v_isShared_3429_ = v_isSharedCheck_3517_;
goto v_resetjp_3427_;
}
else
{
lean_inc(v_snd_3426_);
lean_inc(v_fst_3425_);
lean_dec(v_snd_3420_);
v___x_3428_ = lean_box(0);
v_isShared_3429_ = v_isSharedCheck_3517_;
goto v_resetjp_3427_;
}
v_resetjp_3427_:
{
lean_object* v_next_3438_; 
v_next_3438_ = lean_ctor_get(v_snd_3426_, 0);
lean_inc(v_next_3438_);
if (!lean_is_scalar(v_next_3438_))
{
lean_object* v_upperBound_3439_; lean_object* v_val_3440_; lean_object* v___x_3442_; uint8_t v_isShared_3443_; uint8_t v_isSharedCheck_3516_; 
v_upperBound_3439_ = lean_ctor_get(v_snd_3426_, 1);
v_val_3440_ = lean_ctor_get(v_next_3438_, 0);
v_isSharedCheck_3516_ = !lean_is_exclusive(v_next_3438_);
if (v_isSharedCheck_3516_ == 0)
{
v___x_3442_ = v_next_3438_;
v_isShared_3443_ = v_isSharedCheck_3516_;
goto v_resetjp_3441_;
}
else
{
lean_inc(v_val_3440_);
lean_dec(v_next_3438_);
v___x_3442_ = lean_box(0);
v_isShared_3443_ = v_isSharedCheck_3516_;
goto v_resetjp_3441_;
}
v_resetjp_3441_:
{
uint8_t v___x_3444_; 
v___x_3444_ = lean_nat_dec_lt(v_val_3440_, v_upperBound_3439_);
if (v___x_3444_ == 0)
{
lean_del_object(v___x_3442_);
lean_dec(v_val_3440_);
goto v___jp_3430_;
}
else
{
lean_object* v___x_3446_; uint8_t v_isShared_3447_; uint8_t v_isSharedCheck_3513_; 
lean_inc(v_upperBound_3439_);
lean_del_object(v___x_3428_);
lean_del_object(v___x_3423_);
v_isSharedCheck_3513_ = !lean_is_exclusive(v_snd_3426_);
if (v_isSharedCheck_3513_ == 0)
{
lean_object* v_unused_3514_; lean_object* v_unused_3515_; 
v_unused_3514_ = lean_ctor_get(v_snd_3426_, 1);
lean_dec(v_unused_3514_);
v_unused_3515_ = lean_ctor_get(v_snd_3426_, 0);
lean_dec(v_unused_3515_);
v___x_3446_ = v_snd_3426_;
v_isShared_3447_ = v_isSharedCheck_3513_;
goto v_resetjp_3445_;
}
else
{
lean_dec(v_snd_3426_);
v___x_3446_ = lean_box(0);
v_isShared_3447_ = v_isSharedCheck_3513_;
goto v_resetjp_3445_;
}
v_resetjp_3445_:
{
lean_object* v_array_3448_; lean_object* v_start_3449_; lean_object* v_stop_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3454_; 
v_array_3448_ = lean_ctor_get(v_fst_3425_, 0);
v_start_3449_ = lean_ctor_get(v_fst_3425_, 1);
v_stop_3450_ = lean_ctor_get(v_fst_3425_, 2);
v___x_3451_ = lean_unsigned_to_nat(1u);
v___x_3452_ = lean_nat_add(v_val_3440_, v___x_3451_);
lean_dec(v_val_3440_);
lean_inc(v___x_3452_);
if (v_isShared_3443_ == 0)
{
lean_ctor_set(v___x_3442_, 0, v___x_3452_);
v___x_3454_ = v___x_3442_;
goto v_reusejp_3453_;
}
else
{
lean_object* v_reuseFailAlloc_3512_; 
v_reuseFailAlloc_3512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3512_, 0, v___x_3452_);
v___x_3454_ = v_reuseFailAlloc_3512_;
goto v_reusejp_3453_;
}
v_reusejp_3453_:
{
lean_object* v___x_3456_; 
if (v_isShared_3447_ == 0)
{
lean_ctor_set(v___x_3446_, 0, v___x_3454_);
v___x_3456_ = v___x_3446_;
goto v_reusejp_3455_;
}
else
{
lean_object* v_reuseFailAlloc_3511_; 
v_reuseFailAlloc_3511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3511_, 0, v___x_3454_);
lean_ctor_set(v_reuseFailAlloc_3511_, 1, v_upperBound_3439_);
v___x_3456_ = v_reuseFailAlloc_3511_;
goto v_reusejp_3455_;
}
v_reusejp_3455_:
{
uint8_t v___x_3457_; 
v___x_3457_ = lean_nat_dec_lt(v_start_3449_, v_stop_3450_);
if (v___x_3457_ == 0)
{
lean_object* v___x_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; 
lean_dec(v___x_3452_);
v___x_3458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3458_, 0, v_fst_3425_);
lean_ctor_set(v___x_3458_, 1, v___x_3456_);
v___x_3459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3459_, 0, v_fst_3421_);
lean_ctor_set(v___x_3459_, 1, v___x_3458_);
v___x_3460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3460_, 0, v___x_3459_);
return v___x_3460_;
}
else
{
lean_object* v___x_3462_; uint8_t v_isShared_3463_; uint8_t v_isSharedCheck_3507_; 
lean_inc(v_stop_3450_);
lean_inc(v_start_3449_);
lean_inc_ref(v_array_3448_);
v_isSharedCheck_3507_ = !lean_is_exclusive(v_fst_3425_);
if (v_isSharedCheck_3507_ == 0)
{
lean_object* v_unused_3508_; lean_object* v_unused_3509_; lean_object* v_unused_3510_; 
v_unused_3508_ = lean_ctor_get(v_fst_3425_, 2);
lean_dec(v_unused_3508_);
v_unused_3509_ = lean_ctor_get(v_fst_3425_, 1);
lean_dec(v_unused_3509_);
v_unused_3510_ = lean_ctor_get(v_fst_3425_, 0);
lean_dec(v_unused_3510_);
v___x_3462_ = v_fst_3425_;
v_isShared_3463_ = v_isSharedCheck_3507_;
goto v_resetjp_3461_;
}
else
{
lean_dec(v_fst_3425_);
v___x_3462_ = lean_box(0);
v_isShared_3463_ = v_isSharedCheck_3507_;
goto v_resetjp_3461_;
}
v_resetjp_3461_:
{
uint8_t v___x_3464_; lean_object* v_a_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___f_3468_; lean_object* v___x_3469_; lean_object* v___x_3471_; 
v___x_3464_ = lean_nat_dec_lt(v___x_3407_, v___x_3408_);
v_a_3465_ = lean_array_uget_borrowed(v_as_3409_, v_i_3411_);
v___x_3466_ = lean_array_fget_borrowed(v_array_3448_, v_start_3449_);
v___x_3467_ = lean_box(v___x_3464_);
lean_inc(v___x_3466_);
lean_inc(v_a_3465_);
v___f_3468_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__1___boxed), 10, 3);
lean_closure_set(v___f_3468_, 0, v_a_3465_);
lean_closure_set(v___f_3468_, 1, v___x_3467_);
lean_closure_set(v___f_3468_, 2, v___x_3466_);
v___x_3469_ = lean_nat_add(v_start_3449_, v___x_3451_);
lean_dec(v_start_3449_);
if (v_isShared_3463_ == 0)
{
lean_ctor_set(v___x_3462_, 1, v___x_3469_);
v___x_3471_ = v___x_3462_;
goto v_reusejp_3470_;
}
else
{
lean_object* v_reuseFailAlloc_3506_; 
v_reuseFailAlloc_3506_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3506_, 0, v_array_3448_);
lean_ctor_set(v_reuseFailAlloc_3506_, 1, v___x_3469_);
lean_ctor_set(v_reuseFailAlloc_3506_, 2, v_stop_3450_);
v___x_3471_ = v_reuseFailAlloc_3506_;
goto v_reusejp_3470_;
}
v_reusejp_3470_:
{
lean_object* v___x_3472_; 
lean_inc(v_a_3465_);
v___x_3472_ = lean_infer_type(v_a_3465_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_);
if (lean_ptr_tag(v___x_3472_) == 0)
{
lean_object* v_a_3473_; uint8_t v___x_3474_; lean_object* v___x_3475_; 
v_a_3473_ = lean_ctor_get(v___x_3472_, 0);
lean_inc(v_a_3473_);
lean_dec_ref_known(v___x_3472_, 1);
v___x_3474_ = 0;
v___x_3475_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_a_3473_, v___f_3468_, v___x_3474_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_);
if (lean_ptr_tag(v___x_3475_) == 0)
{
lean_object* v_a_3476_; lean_object* v___f_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v___x_3486_; size_t v___x_3487_; size_t v___x_3488_; 
v_a_3476_ = lean_ctor_get(v___x_3475_, 0);
lean_inc(v_a_3476_);
lean_dec_ref_known(v___x_3475_, 1);
v___f_3477_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___lam__2___boxed), 7, 1);
lean_closure_set(v___f_3477_, 0, v_a_3476_);
v___x_3478_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___closed__0));
v___x_3479_ = l_Nat_reprFast(v___x_3452_);
lean_dec(v___x_3452_);
v___x_3480_ = lean_string_append(v___x_3478_, v___x_3479_);
lean_dec_ref(v___x_3479_);
v___x_3481_ = lean_box(0);
v___x_3482_ = l_Lean_Name_str___override(v___x_3481_, v___x_3480_);
v___x_3483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3483_, 0, v___x_3482_);
lean_ctor_set(v___x_3483_, 1, v___f_3477_);
v___x_3484_ = lean_array_push(v_fst_3421_, v___x_3483_);
v___x_3485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3485_, 0, v___x_3471_);
lean_ctor_set(v___x_3485_, 1, v___x_3456_);
v___x_3486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3486_, 0, v___x_3484_);
lean_ctor_set(v___x_3486_, 1, v___x_3485_);
v___x_3487_ = ((size_t)1ULL);
v___x_3488_ = lean_usize_add(v_i_3411_, v___x_3487_);
v_i_3411_ = v___x_3488_;
v_b_3412_ = v___x_3486_;
goto _start;
}
else
{
lean_object* v_a_3490_; lean_object* v___x_3492_; uint8_t v_isShared_3493_; uint8_t v_isSharedCheck_3497_; 
lean_dec_ref(v___x_3471_);
lean_dec_ref(v___x_3456_);
lean_dec(v___x_3452_);
lean_dec(v_fst_3421_);
v_a_3490_ = lean_ctor_get(v___x_3475_, 0);
v_isSharedCheck_3497_ = !lean_is_exclusive(v___x_3475_);
if (v_isSharedCheck_3497_ == 0)
{
v___x_3492_ = v___x_3475_;
v_isShared_3493_ = v_isSharedCheck_3497_;
goto v_resetjp_3491_;
}
else
{
lean_inc(v_a_3490_);
lean_dec(v___x_3475_);
v___x_3492_ = lean_box(0);
v_isShared_3493_ = v_isSharedCheck_3497_;
goto v_resetjp_3491_;
}
v_resetjp_3491_:
{
lean_object* v___x_3495_; 
if (v_isShared_3493_ == 0)
{
v___x_3495_ = v___x_3492_;
goto v_reusejp_3494_;
}
else
{
lean_object* v_reuseFailAlloc_3496_; 
v_reuseFailAlloc_3496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3496_, 0, v_a_3490_);
v___x_3495_ = v_reuseFailAlloc_3496_;
goto v_reusejp_3494_;
}
v_reusejp_3494_:
{
return v___x_3495_;
}
}
}
}
else
{
lean_object* v_a_3498_; lean_object* v___x_3500_; uint8_t v_isShared_3501_; uint8_t v_isSharedCheck_3505_; 
lean_dec_ref(v___x_3471_);
lean_dec_ref(v___f_3468_);
lean_dec_ref(v___x_3456_);
lean_dec(v___x_3452_);
lean_dec(v_fst_3421_);
v_a_3498_ = lean_ctor_get(v___x_3472_, 0);
v_isSharedCheck_3505_ = !lean_is_exclusive(v___x_3472_);
if (v_isSharedCheck_3505_ == 0)
{
v___x_3500_ = v___x_3472_;
v_isShared_3501_ = v_isSharedCheck_3505_;
goto v_resetjp_3499_;
}
else
{
lean_inc(v_a_3498_);
lean_dec(v___x_3472_);
v___x_3500_ = lean_box(0);
v_isShared_3501_ = v_isSharedCheck_3505_;
goto v_resetjp_3499_;
}
v_resetjp_3499_:
{
lean_object* v___x_3503_; 
if (v_isShared_3501_ == 0)
{
v___x_3503_ = v___x_3500_;
goto v_reusejp_3502_;
}
else
{
lean_object* v_reuseFailAlloc_3504_; 
v_reuseFailAlloc_3504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3504_, 0, v_a_3498_);
v___x_3503_ = v_reuseFailAlloc_3504_;
goto v_reusejp_3502_;
}
v_reusejp_3502_:
{
return v___x_3503_;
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
else
{
goto v___jp_3430_;
}
v___jp_3430_:
{
lean_object* v___x_3432_; 
if (v_isShared_3429_ == 0)
{
v___x_3432_ = v___x_3428_;
goto v_reusejp_3431_;
}
else
{
lean_object* v_reuseFailAlloc_3437_; 
v_reuseFailAlloc_3437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3437_, 0, v_fst_3425_);
lean_ctor_set(v_reuseFailAlloc_3437_, 1, v_snd_3426_);
v___x_3432_ = v_reuseFailAlloc_3437_;
goto v_reusejp_3431_;
}
v_reusejp_3431_:
{
lean_object* v___x_3434_; 
if (v_isShared_3424_ == 0)
{
lean_ctor_set(v___x_3423_, 1, v___x_3432_);
v___x_3434_ = v___x_3423_;
goto v_reusejp_3433_;
}
else
{
lean_object* v_reuseFailAlloc_3436_; 
v_reuseFailAlloc_3436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3436_, 0, v_fst_3421_);
lean_ctor_set(v_reuseFailAlloc_3436_, 1, v___x_3432_);
v___x_3434_ = v_reuseFailAlloc_3436_;
goto v_reusejp_3433_;
}
v_reusejp_3433_:
{
lean_object* v___x_3435_; 
v___x_3435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3435_, 0, v___x_3434_);
return v___x_3435_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6___boxed(lean_object* v___x_3519_, lean_object* v___x_3520_, lean_object* v_as_3521_, lean_object* v_sz_3522_, lean_object* v_i_3523_, lean_object* v_b_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_){
_start:
{
size_t v_sz_boxed_3530_; size_t v_i_boxed_3531_; lean_object* v_res_3532_; 
v_sz_boxed_3530_ = lean_unbox_usize(v_sz_3522_);
lean_dec(v_sz_3522_);
v_i_boxed_3531_ = lean_unbox_usize(v_i_3523_);
lean_dec(v_i_3523_);
v_res_3532_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6(v___x_3519_, v___x_3520_, v_as_3521_, v_sz_boxed_3530_, v_i_boxed_3531_, v_b_3524_, v___y_3525_, v___y_3526_, v___y_3527_, v___y_3528_);
lean_dec(v___y_3528_);
lean_dec_ref(v___y_3527_);
lean_dec(v___y_3526_);
lean_dec_ref(v___y_3525_);
lean_dec_ref(v_as_3521_);
lean_dec(v___x_3520_);
lean_dec(v___x_3519_);
return v_res_3532_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__7(size_t v_sz_3533_, size_t v_i_3534_, lean_object* v_bs_3535_){
_start:
{
uint8_t v___x_3536_; 
v___x_3536_ = lean_usize_dec_lt(v_i_3534_, v_sz_3533_);
if (v___x_3536_ == 0)
{
return v_bs_3535_;
}
else
{
lean_object* v_v_3537_; lean_object* v_fst_3538_; lean_object* v_snd_3539_; lean_object* v___x_3541_; uint8_t v_isShared_3542_; uint8_t v_isSharedCheck_3555_; 
v_v_3537_ = lean_array_uget(v_bs_3535_, v_i_3534_);
v_fst_3538_ = lean_ctor_get(v_v_3537_, 0);
v_snd_3539_ = lean_ctor_get(v_v_3537_, 1);
v_isSharedCheck_3555_ = !lean_is_exclusive(v_v_3537_);
if (v_isSharedCheck_3555_ == 0)
{
v___x_3541_ = v_v_3537_;
v_isShared_3542_ = v_isSharedCheck_3555_;
goto v_resetjp_3540_;
}
else
{
lean_inc(v_snd_3539_);
lean_inc(v_fst_3538_);
lean_dec(v_v_3537_);
v___x_3541_ = lean_box(0);
v_isShared_3542_ = v_isSharedCheck_3555_;
goto v_resetjp_3540_;
}
v_resetjp_3540_:
{
lean_object* v___x_3543_; lean_object* v_bs_x27_3544_; uint8_t v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3548_; 
v___x_3543_ = lean_unsigned_to_nat(0u);
v_bs_x27_3544_ = lean_array_uset(v_bs_3535_, v_i_3534_, v___x_3543_);
v___x_3545_ = 0;
v___x_3546_ = lean_box(v___x_3545_);
if (v_isShared_3542_ == 0)
{
lean_ctor_set(v___x_3541_, 0, v___x_3546_);
v___x_3548_ = v___x_3541_;
goto v_reusejp_3547_;
}
else
{
lean_object* v_reuseFailAlloc_3554_; 
v_reuseFailAlloc_3554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3554_, 0, v___x_3546_);
lean_ctor_set(v_reuseFailAlloc_3554_, 1, v_snd_3539_);
v___x_3548_ = v_reuseFailAlloc_3554_;
goto v_reusejp_3547_;
}
v_reusejp_3547_:
{
lean_object* v___x_3549_; size_t v___x_3550_; size_t v___x_3551_; lean_object* v___x_3552_; 
v___x_3549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3549_, 0, v_fst_3538_);
lean_ctor_set(v___x_3549_, 1, v___x_3548_);
v___x_3550_ = ((size_t)1ULL);
v___x_3551_ = lean_usize_add(v_i_3534_, v___x_3550_);
v___x_3552_ = lean_array_uset(v_bs_x27_3544_, v_i_3534_, v___x_3549_);
v_i_3534_ = v___x_3551_;
v_bs_3535_ = v___x_3552_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__7___boxed(lean_object* v_sz_3556_, lean_object* v_i_3557_, lean_object* v_bs_3558_){
_start:
{
size_t v_sz_boxed_3559_; size_t v_i_boxed_3560_; lean_object* v_res_3561_; 
v_sz_boxed_3559_ = lean_unbox_usize(v_sz_3556_);
lean_dec(v_sz_3556_);
v_i_boxed_3560_ = lean_unbox_usize(v_i_3557_);
lean_dec(v_i_3557_);
v_res_3561_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__7(v_sz_boxed_3559_, v_i_boxed_3560_, v_bs_3558_);
return v_res_3561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___lam__0(lean_object* v___x_3562_, lean_object* v___x_3563_, lean_object* v_a_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_){
_start:
{
lean_object* v___x_31780__overap_3570_; lean_object* v___x_3571_; 
v___x_31780__overap_3570_ = l_instInhabitedOfMonad___redArg(v___x_3562_, v___x_3563_);
lean_inc(v___y_3568_);
lean_inc_ref(v___y_3567_);
lean_inc(v___y_3566_);
lean_inc_ref(v___y_3565_);
v___x_3571_ = lean_apply_5(v___x_31780__overap_3570_, v___y_3565_, v___y_3566_, v___y_3567_, v___y_3568_, lean_box(0));
return v___x_3571_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___lam__0___boxed(lean_object* v___x_3572_, lean_object* v___x_3573_, lean_object* v_a_3574_, lean_object* v___y_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_){
_start:
{
lean_object* v_res_3580_; 
v_res_3580_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___lam__0(v___x_3572_, v___x_3573_, v_a_3574_, v___y_3575_, v___y_3576_, v___y_3577_, v___y_3578_);
lean_dec(v___y_3578_);
lean_dec_ref(v___y_3577_);
lean_dec(v___y_3576_);
lean_dec_ref(v___y_3575_);
lean_dec_ref(v_a_3574_);
return v_res_3580_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__0(void){
_start:
{
lean_object* v___x_3581_; 
v___x_3581_ = l_instMonadEIO___redArg();
return v___x_3581_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__1(void){
_start:
{
lean_object* v___x_3582_; lean_object* v___x_3583_; 
v___x_3582_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__0, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__0_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__0);
v___x_3583_ = l_StateRefT_x27_instMonad___redArg(v___x_3582_);
return v___x_3583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___lam__0___boxed(lean_object* v_acc_3588_, lean_object* v_declInfos_3589_, lean_object* v_k_3590_, lean_object* v_kind_3591_, lean_object* v_b_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_, lean_object* v___y_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_){
_start:
{
uint8_t v_kind_boxed_3598_; lean_object* v_res_3599_; 
v_kind_boxed_3598_ = lean_unbox(v_kind_3591_);
v_res_3599_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___lam__0(v_acc_3588_, v_declInfos_3589_, v_k_3590_, v_kind_boxed_3598_, v_b_3592_, v___y_3593_, v___y_3594_, v___y_3595_, v___y_3596_);
lean_dec(v___y_3596_);
lean_dec_ref(v___y_3595_);
lean_dec(v___y_3594_);
lean_dec_ref(v___y_3593_);
return v_res_3599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11(lean_object* v_acc_3600_, lean_object* v_declInfos_3601_, lean_object* v_k_3602_, uint8_t v_kind_3603_, lean_object* v_name_3604_, uint8_t v_bi_3605_, lean_object* v_type_3606_, uint8_t v_kind_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_){
_start:
{
lean_object* v___x_3613_; lean_object* v___f_3614_; lean_object* v___x_3615_; 
v___x_3613_ = lean_box(v_kind_3603_);
v___f_3614_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___lam__0___boxed), 10, 4);
lean_closure_set(v___f_3614_, 0, v_acc_3600_);
lean_closure_set(v___f_3614_, 1, v_declInfos_3601_);
lean_closure_set(v___f_3614_, 2, v_k_3602_);
lean_closure_set(v___f_3614_, 3, v___x_3613_);
v___x_3615_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3604_, v_bi_3605_, v_type_3606_, v___f_3614_, v_kind_3607_, v___y_3608_, v___y_3609_, v___y_3610_, v___y_3611_);
if (lean_ptr_tag(v___x_3615_) == 0)
{
lean_object* v_a_3616_; lean_object* v___x_3618_; uint8_t v_isShared_3619_; uint8_t v_isSharedCheck_3623_; 
v_a_3616_ = lean_ctor_get(v___x_3615_, 0);
v_isSharedCheck_3623_ = !lean_is_exclusive(v___x_3615_);
if (v_isSharedCheck_3623_ == 0)
{
v___x_3618_ = v___x_3615_;
v_isShared_3619_ = v_isSharedCheck_3623_;
goto v_resetjp_3617_;
}
else
{
lean_inc(v_a_3616_);
lean_dec(v___x_3615_);
v___x_3618_ = lean_box(0);
v_isShared_3619_ = v_isSharedCheck_3623_;
goto v_resetjp_3617_;
}
v_resetjp_3617_:
{
lean_object* v___x_3621_; 
if (v_isShared_3619_ == 0)
{
v___x_3621_ = v___x_3618_;
goto v_reusejp_3620_;
}
else
{
lean_object* v_reuseFailAlloc_3622_; 
v_reuseFailAlloc_3622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3622_, 0, v_a_3616_);
v___x_3621_ = v_reuseFailAlloc_3622_;
goto v_reusejp_3620_;
}
v_reusejp_3620_:
{
return v___x_3621_;
}
}
}
else
{
lean_object* v_a_3624_; lean_object* v___x_3626_; uint8_t v_isShared_3627_; uint8_t v_isSharedCheck_3631_; 
v_a_3624_ = lean_ctor_get(v___x_3615_, 0);
v_isSharedCheck_3631_ = !lean_is_exclusive(v___x_3615_);
if (v_isSharedCheck_3631_ == 0)
{
v___x_3626_ = v___x_3615_;
v_isShared_3627_ = v_isSharedCheck_3631_;
goto v_resetjp_3625_;
}
else
{
lean_inc(v_a_3624_);
lean_dec(v___x_3615_);
v___x_3626_ = lean_box(0);
v_isShared_3627_ = v_isSharedCheck_3631_;
goto v_resetjp_3625_;
}
v_resetjp_3625_:
{
lean_object* v___x_3629_; 
if (v_isShared_3627_ == 0)
{
v___x_3629_ = v___x_3626_;
goto v_reusejp_3628_;
}
else
{
lean_object* v_reuseFailAlloc_3630_; 
v_reuseFailAlloc_3630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3630_, 0, v_a_3624_);
v___x_3629_ = v_reuseFailAlloc_3630_;
goto v_reusejp_3628_;
}
v_reusejp_3628_:
{
return v___x_3629_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9(lean_object* v_declInfos_3632_, lean_object* v_k_3633_, uint8_t v_kind_3634_, lean_object* v_acc_3635_, lean_object* v___y_3636_, lean_object* v___y_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_){
_start:
{
lean_object* v___x_3641_; lean_object* v_toApplicative_3642_; lean_object* v_toFunctor_3643_; lean_object* v_toSeq_3644_; lean_object* v_toSeqLeft_3645_; lean_object* v_toSeqRight_3646_; lean_object* v___f_3647_; lean_object* v___f_3648_; lean_object* v___f_3649_; lean_object* v___f_3650_; lean_object* v___x_3651_; lean_object* v___f_3652_; lean_object* v___f_3653_; lean_object* v___f_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v_toApplicative_3658_; lean_object* v___x_3660_; uint8_t v_isShared_3661_; uint8_t v_isSharedCheck_3714_; 
v___x_3641_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__1, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__1_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__1);
v_toApplicative_3642_ = lean_ctor_get(v___x_3641_, 0);
v_toFunctor_3643_ = lean_ctor_get(v_toApplicative_3642_, 0);
v_toSeq_3644_ = lean_ctor_get(v_toApplicative_3642_, 2);
v_toSeqLeft_3645_ = lean_ctor_get(v_toApplicative_3642_, 3);
v_toSeqRight_3646_ = lean_ctor_get(v_toApplicative_3642_, 4);
v___f_3647_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__2));
v___f_3648_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__3));
lean_inc_ref_n(v_toFunctor_3643_, 2);
v___f_3649_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3649_, 0, v_toFunctor_3643_);
v___f_3650_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3650_, 0, v_toFunctor_3643_);
v___x_3651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3651_, 0, v___f_3649_);
lean_ctor_set(v___x_3651_, 1, v___f_3650_);
lean_inc(v_toSeqRight_3646_);
v___f_3652_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3652_, 0, v_toSeqRight_3646_);
lean_inc(v_toSeqLeft_3645_);
v___f_3653_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3653_, 0, v_toSeqLeft_3645_);
lean_inc(v_toSeq_3644_);
v___f_3654_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3654_, 0, v_toSeq_3644_);
v___x_3655_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3655_, 0, v___x_3651_);
lean_ctor_set(v___x_3655_, 1, v___f_3647_);
lean_ctor_set(v___x_3655_, 2, v___f_3654_);
lean_ctor_set(v___x_3655_, 3, v___f_3653_);
lean_ctor_set(v___x_3655_, 4, v___f_3652_);
v___x_3656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3656_, 0, v___x_3655_);
lean_ctor_set(v___x_3656_, 1, v___f_3648_);
v___x_3657_ = l_StateRefT_x27_instMonad___redArg(v___x_3656_);
v_toApplicative_3658_ = lean_ctor_get(v___x_3657_, 0);
v_isSharedCheck_3714_ = !lean_is_exclusive(v___x_3657_);
if (v_isSharedCheck_3714_ == 0)
{
lean_object* v_unused_3715_; 
v_unused_3715_ = lean_ctor_get(v___x_3657_, 1);
lean_dec(v_unused_3715_);
v___x_3660_ = v___x_3657_;
v_isShared_3661_ = v_isSharedCheck_3714_;
goto v_resetjp_3659_;
}
else
{
lean_inc(v_toApplicative_3658_);
lean_dec(v___x_3657_);
v___x_3660_ = lean_box(0);
v_isShared_3661_ = v_isSharedCheck_3714_;
goto v_resetjp_3659_;
}
v_resetjp_3659_:
{
lean_object* v_toFunctor_3662_; lean_object* v_toSeq_3663_; lean_object* v_toSeqLeft_3664_; lean_object* v_toSeqRight_3665_; lean_object* v___x_3667_; uint8_t v_isShared_3668_; uint8_t v_isSharedCheck_3712_; 
v_toFunctor_3662_ = lean_ctor_get(v_toApplicative_3658_, 0);
v_toSeq_3663_ = lean_ctor_get(v_toApplicative_3658_, 2);
v_toSeqLeft_3664_ = lean_ctor_get(v_toApplicative_3658_, 3);
v_toSeqRight_3665_ = lean_ctor_get(v_toApplicative_3658_, 4);
v_isSharedCheck_3712_ = !lean_is_exclusive(v_toApplicative_3658_);
if (v_isSharedCheck_3712_ == 0)
{
lean_object* v_unused_3713_; 
v_unused_3713_ = lean_ctor_get(v_toApplicative_3658_, 1);
lean_dec(v_unused_3713_);
v___x_3667_ = v_toApplicative_3658_;
v_isShared_3668_ = v_isSharedCheck_3712_;
goto v_resetjp_3666_;
}
else
{
lean_inc(v_toSeqRight_3665_);
lean_inc(v_toSeqLeft_3664_);
lean_inc(v_toSeq_3663_);
lean_inc(v_toFunctor_3662_);
lean_dec(v_toApplicative_3658_);
v___x_3667_ = lean_box(0);
v_isShared_3668_ = v_isSharedCheck_3712_;
goto v_resetjp_3666_;
}
v_resetjp_3666_:
{
lean_object* v___f_3669_; lean_object* v___f_3670_; lean_object* v___f_3671_; lean_object* v___f_3672_; lean_object* v___x_3673_; lean_object* v___f_3674_; lean_object* v___f_3675_; lean_object* v___f_3676_; lean_object* v___x_3678_; 
v___f_3669_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__4));
v___f_3670_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___closed__5));
lean_inc_ref(v_toFunctor_3662_);
v___f_3671_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3671_, 0, v_toFunctor_3662_);
v___f_3672_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3672_, 0, v_toFunctor_3662_);
v___x_3673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3673_, 0, v___f_3671_);
lean_ctor_set(v___x_3673_, 1, v___f_3672_);
v___f_3674_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3674_, 0, v_toSeqRight_3665_);
v___f_3675_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3675_, 0, v_toSeqLeft_3664_);
v___f_3676_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3676_, 0, v_toSeq_3663_);
if (v_isShared_3668_ == 0)
{
lean_ctor_set(v___x_3667_, 4, v___f_3674_);
lean_ctor_set(v___x_3667_, 3, v___f_3675_);
lean_ctor_set(v___x_3667_, 2, v___f_3676_);
lean_ctor_set(v___x_3667_, 1, v___f_3669_);
lean_ctor_set(v___x_3667_, 0, v___x_3673_);
v___x_3678_ = v___x_3667_;
goto v_reusejp_3677_;
}
else
{
lean_object* v_reuseFailAlloc_3711_; 
v_reuseFailAlloc_3711_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3711_, 0, v___x_3673_);
lean_ctor_set(v_reuseFailAlloc_3711_, 1, v___f_3669_);
lean_ctor_set(v_reuseFailAlloc_3711_, 2, v___f_3676_);
lean_ctor_set(v_reuseFailAlloc_3711_, 3, v___f_3675_);
lean_ctor_set(v_reuseFailAlloc_3711_, 4, v___f_3674_);
v___x_3678_ = v_reuseFailAlloc_3711_;
goto v_reusejp_3677_;
}
v_reusejp_3677_:
{
lean_object* v___x_3680_; 
if (v_isShared_3661_ == 0)
{
lean_ctor_set(v___x_3660_, 1, v___f_3670_);
lean_ctor_set(v___x_3660_, 0, v___x_3678_);
v___x_3680_ = v___x_3660_;
goto v_reusejp_3679_;
}
else
{
lean_object* v_reuseFailAlloc_3710_; 
v_reuseFailAlloc_3710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3710_, 0, v___x_3678_);
lean_ctor_set(v_reuseFailAlloc_3710_, 1, v___f_3670_);
v___x_3680_ = v_reuseFailAlloc_3710_;
goto v_reusejp_3679_;
}
v_reusejp_3679_:
{
lean_object* v___x_3681_; lean_object* v___x_3682_; uint8_t v___x_3683_; 
v___x_3681_ = lean_array_get_size(v_acc_3635_);
v___x_3682_ = lean_array_get_size(v_declInfos_3632_);
v___x_3683_ = lean_nat_dec_lt(v___x_3681_, v___x_3682_);
if (v___x_3683_ == 0)
{
lean_object* v___x_3684_; 
lean_dec_ref(v___x_3680_);
lean_dec_ref(v_declInfos_3632_);
lean_inc(v___y_3639_);
lean_inc_ref(v___y_3638_);
lean_inc(v___y_3637_);
lean_inc_ref(v___y_3636_);
v___x_3684_ = lean_apply_6(v_k_3633_, v_acc_3635_, v___y_3636_, v___y_3637_, v___y_3638_, v___y_3639_, lean_box(0));
return v___x_3684_;
}
else
{
lean_object* v___x_3685_; uint8_t v___x_3686_; lean_object* v___x_3687_; lean_object* v___f_3688_; lean_object* v___f_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v_snd_3694_; lean_object* v_fst_3695_; lean_object* v_fst_3696_; lean_object* v_snd_3697_; lean_object* v___x_3698_; 
v___x_3685_ = lean_box(0);
v___x_3686_ = 0;
v___x_3687_ = l_Lean_instInhabitedExpr;
v___f_3688_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3688_, 0, v___x_3680_);
lean_closure_set(v___f_3688_, 1, v___x_3687_);
v___f_3689_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3689_, 0, v___f_3688_);
v___x_3690_ = lean_box(v___x_3686_);
v___x_3691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3691_, 0, v___x_3690_);
lean_ctor_set(v___x_3691_, 1, v___f_3689_);
v___x_3692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3692_, 0, v___x_3685_);
lean_ctor_set(v___x_3692_, 1, v___x_3691_);
v___x_3693_ = lean_array_get(v___x_3692_, v_declInfos_3632_, v___x_3681_);
lean_dec_ref_known(v___x_3692_, 2);
v_snd_3694_ = lean_ctor_get(v___x_3693_, 1);
lean_inc(v_snd_3694_);
v_fst_3695_ = lean_ctor_get(v___x_3693_, 0);
lean_inc(v_fst_3695_);
lean_dec(v___x_3693_);
v_fst_3696_ = lean_ctor_get(v_snd_3694_, 0);
lean_inc(v_fst_3696_);
v_snd_3697_ = lean_ctor_get(v_snd_3694_, 1);
lean_inc(v_snd_3697_);
lean_dec(v_snd_3694_);
lean_inc(v___y_3639_);
lean_inc_ref(v___y_3638_);
lean_inc(v___y_3637_);
lean_inc_ref(v___y_3636_);
lean_inc_ref(v_acc_3635_);
v___x_3698_ = lean_apply_6(v_snd_3697_, v_acc_3635_, v___y_3636_, v___y_3637_, v___y_3638_, v___y_3639_, lean_box(0));
if (lean_ptr_tag(v___x_3698_) == 0)
{
lean_object* v_a_3699_; uint8_t v___x_3700_; lean_object* v___x_3701_; 
v_a_3699_ = lean_ctor_get(v___x_3698_, 0);
lean_inc(v_a_3699_);
lean_dec_ref_known(v___x_3698_, 1);
v___x_3700_ = lean_unbox(v_fst_3696_);
lean_dec(v_fst_3696_);
v___x_3701_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11(v_acc_3635_, v_declInfos_3632_, v_k_3633_, v_kind_3634_, v_fst_3695_, v___x_3700_, v_a_3699_, v_kind_3634_, v___y_3636_, v___y_3637_, v___y_3638_, v___y_3639_);
return v___x_3701_;
}
else
{
lean_object* v_a_3702_; lean_object* v___x_3704_; uint8_t v_isShared_3705_; uint8_t v_isSharedCheck_3709_; 
lean_dec(v_fst_3696_);
lean_dec(v_fst_3695_);
lean_dec_ref(v_acc_3635_);
lean_dec_ref(v_k_3633_);
lean_dec_ref(v_declInfos_3632_);
v_a_3702_ = lean_ctor_get(v___x_3698_, 0);
v_isSharedCheck_3709_ = !lean_is_exclusive(v___x_3698_);
if (v_isSharedCheck_3709_ == 0)
{
v___x_3704_ = v___x_3698_;
v_isShared_3705_ = v_isSharedCheck_3709_;
goto v_resetjp_3703_;
}
else
{
lean_inc(v_a_3702_);
lean_dec(v___x_3698_);
v___x_3704_ = lean_box(0);
v_isShared_3705_ = v_isSharedCheck_3709_;
goto v_resetjp_3703_;
}
v_resetjp_3703_:
{
lean_object* v___x_3707_; 
if (v_isShared_3705_ == 0)
{
v___x_3707_ = v___x_3704_;
goto v_reusejp_3706_;
}
else
{
lean_object* v_reuseFailAlloc_3708_; 
v_reuseFailAlloc_3708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3708_, 0, v_a_3702_);
v___x_3707_ = v_reuseFailAlloc_3708_;
goto v_reusejp_3706_;
}
v_reusejp_3706_:
{
return v___x_3707_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___lam__0(lean_object* v_acc_3716_, lean_object* v_declInfos_3717_, lean_object* v_k_3718_, uint8_t v_kind_3719_, lean_object* v_b_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_){
_start:
{
lean_object* v___x_3726_; lean_object* v___x_3727_; 
v___x_3726_ = lean_array_push(v_acc_3716_, v_b_3720_);
v___x_3727_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9(v_declInfos_3717_, v_k_3718_, v_kind_3719_, v___x_3726_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_);
return v___x_3727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11___boxed(lean_object* v_acc_3728_, lean_object* v_declInfos_3729_, lean_object* v_k_3730_, lean_object* v_kind_3731_, lean_object* v_name_3732_, lean_object* v_bi_3733_, lean_object* v_type_3734_, lean_object* v_kind_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_){
_start:
{
uint8_t v_kind_boxed_3741_; uint8_t v_bi_boxed_3742_; uint8_t v_kind_boxed_3743_; lean_object* v_res_3744_; 
v_kind_boxed_3741_ = lean_unbox(v_kind_3731_);
v_bi_boxed_3742_ = lean_unbox(v_bi_3733_);
v_kind_boxed_3743_ = lean_unbox(v_kind_3735_);
v_res_3744_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__2_spec__3___at___00__private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9_spec__11(v_acc_3728_, v_declInfos_3729_, v_k_3730_, v_kind_boxed_3741_, v_name_3732_, v_bi_boxed_3742_, v_type_3734_, v_kind_boxed_3743_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_);
lean_dec(v___y_3739_);
lean_dec_ref(v___y_3738_);
lean_dec(v___y_3737_);
lean_dec_ref(v___y_3736_);
return v_res_3744_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9___boxed(lean_object* v_declInfos_3745_, lean_object* v_k_3746_, lean_object* v_kind_3747_, lean_object* v_acc_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_){
_start:
{
uint8_t v_kind_boxed_3754_; lean_object* v_res_3755_; 
v_kind_boxed_3754_ = lean_unbox(v_kind_3747_);
v_res_3755_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9(v_declInfos_3745_, v_k_3746_, v_kind_boxed_3754_, v_acc_3748_, v___y_3749_, v___y_3750_, v___y_3751_, v___y_3752_);
lean_dec(v___y_3752_);
lean_dec_ref(v___y_3751_);
lean_dec(v___y_3750_);
lean_dec_ref(v___y_3749_);
return v_res_3755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8(lean_object* v_declInfos_3756_, lean_object* v_k_3757_, uint8_t v_kind_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_){
_start:
{
lean_object* v___x_3764_; lean_object* v___x_3765_; 
v___x_3764_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise___lam__0___closed__0));
v___x_3765_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8_spec__9(v_declInfos_3756_, v_k_3757_, v_kind_3758_, v___x_3764_, v___y_3759_, v___y_3760_, v___y_3761_, v___y_3762_);
return v___x_3765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8___boxed(lean_object* v_declInfos_3766_, lean_object* v_k_3767_, lean_object* v_kind_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_, lean_object* v___y_3773_){
_start:
{
uint8_t v_kind_boxed_3774_; lean_object* v_res_3775_; 
v_kind_boxed_3774_ = lean_unbox(v_kind_3768_);
v_res_3775_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8(v_declInfos_3766_, v_k_3767_, v_kind_boxed_3774_, v___y_3769_, v___y_3770_, v___y_3771_, v___y_3772_);
lean_dec(v___y_3772_);
lean_dec_ref(v___y_3771_);
lean_dec(v___y_3770_);
lean_dec_ref(v___y_3769_);
return v_res_3775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7(lean_object* v_declInfos_3776_, lean_object* v_k_3777_, uint8_t v_kind_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_){
_start:
{
size_t v_sz_3784_; size_t v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; 
v_sz_3784_ = lean_array_size(v_declInfos_3776_);
v___x_3785_ = ((size_t)0ULL);
v___x_3786_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__7(v_sz_3784_, v___x_3785_, v_declInfos_3776_);
v___x_3787_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7_spec__8(v___x_3786_, v_k_3777_, v_kind_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_);
return v___x_3787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7___boxed(lean_object* v_declInfos_3788_, lean_object* v_k_3789_, lean_object* v_kind_3790_, lean_object* v___y_3791_, lean_object* v___y_3792_, lean_object* v___y_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_){
_start:
{
uint8_t v_kind_boxed_3796_; lean_object* v_res_3797_; 
v_kind_boxed_3796_ = lean_unbox(v_kind_3790_);
v_res_3797_ = l_Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7(v_declInfos_3788_, v_k_3789_, v_kind_boxed_3796_, v___y_3791_, v___y_3792_, v___y_3793_, v___y_3794_);
lean_dec(v___y_3794_);
lean_dec_ref(v___y_3793_);
lean_dec(v___y_3792_);
lean_dec_ref(v___y_3791_);
return v_res_3797_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__1(void){
_start:
{
lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; 
v___x_3799_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__2));
v___x_3800_ = lean_unsigned_to_nat(4u);
v___x_3801_ = lean_unsigned_to_nat(203u);
v___x_3802_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__0));
v___x_3803_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__0));
v___x_3804_ = l_mkPanicMessageWithDecl(v___x_3803_, v___x_3802_, v___x_3801_, v___x_3800_, v___x_3799_);
return v___x_3804_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__5(void){
_start:
{
lean_object* v___x_3810_; lean_object* v___x_3811_; 
v___x_3810_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__4));
v___x_3811_ = l_Lean_stringToMessageData(v___x_3810_);
return v___x_3811_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__7(void){
_start:
{
lean_object* v___x_3813_; lean_object* v___x_3814_; 
v___x_3813_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__6));
v___x_3814_ = l_Lean_stringToMessageData(v___x_3813_);
return v___x_3814_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2(lean_object* v_nParams_3815_, lean_object* v_numMotives_3816_, lean_object* v_numMinors_3817_, lean_object* v___x_3818_, lean_object* v_all_3819_, lean_object* v___x_3820_, lean_object* v___x_3821_, lean_object* v_head_3822_, lean_object* v_tail_3823_, lean_object* v_recName_3824_, lean_object* v_brecOnGoName_3825_, lean_object* v_levelParams_3826_, lean_object* v_brecOnName_3827_, lean_object* v_brecOnEqName_3828_, lean_object* v_type_3829_, lean_object* v_refArgs_3830_, lean_object* v_refBody_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_){
_start:
{
lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; uint8_t v___x_3840_; 
v___x_3837_ = lean_nat_add(v_nParams_3815_, v_numMotives_3816_);
v___x_3838_ = lean_nat_add(v___x_3837_, v_numMinors_3817_);
v___x_3839_ = lean_array_get_size(v_refArgs_3830_);
v___x_3840_ = lean_nat_dec_lt(v___x_3838_, v___x_3839_);
if (v___x_3840_ == 0)
{
lean_object* v___x_3841_; lean_object* v___x_3842_; 
lean_dec(v___x_3838_);
lean_dec(v___x_3837_);
lean_dec_ref(v_refArgs_3830_);
lean_dec_ref(v_type_3829_);
lean_dec(v_brecOnEqName_3828_);
lean_dec(v_brecOnName_3827_);
lean_dec(v_levelParams_3826_);
lean_dec(v_brecOnGoName_3825_);
lean_dec(v_recName_3824_);
lean_dec(v_tail_3823_);
lean_dec(v_head_3822_);
lean_dec_ref(v___x_3821_);
lean_dec(v___x_3820_);
lean_dec_ref(v_all_3819_);
lean_dec(v___x_3818_);
lean_dec(v_nParams_3815_);
v___x_3841_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__1, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__1_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__1);
v___x_3842_ = l_panic___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__0(v___x_3841_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
return v___x_3842_;
}
else
{
lean_object* v___x_3843_; lean_object* v___x_3844_; lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; 
v___x_3843_ = lean_unsigned_to_nat(0u);
lean_inc(v_nParams_3815_);
lean_inc_ref_n(v_refArgs_3830_, 2);
v___x_3844_ = l_Array_toSubarray___redArg(v_refArgs_3830_, v___x_3843_, v_nParams_3815_);
lean_inc(v___x_3837_);
v___x_3845_ = l_Array_toSubarray___redArg(v_refArgs_3830_, v_nParams_3815_, v___x_3837_);
v___x_3846_ = l_Subarray_copy___redArg(v___x_3845_);
v___x_3847_ = l_Lean_Expr_getAppFn(v_refBody_3831_);
v___x_3848_ = l_Array_idxOf_x3f___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__0(v___x_3846_, v___x_3847_);
lean_dec_ref(v___x_3847_);
if (lean_obj_tag(v___x_3848_) == 1)
{
lean_object* v_val_3849_; lean_object* v___x_3850_; lean_object* v___x_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; lean_object* v___f_3854_; lean_object* v___x_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; 
lean_dec_ref(v_type_3829_);
v_val_3849_ = lean_ctor_get(v___x_3848_, 0);
lean_inc(v_val_3849_);
lean_dec_ref_known(v___x_3848_, 1);
lean_inc_n(v___x_3838_, 2);
lean_inc_ref_n(v_refArgs_3830_, 2);
v___x_3850_ = l_Array_toSubarray___redArg(v_refArgs_3830_, v___x_3837_, v___x_3838_);
v___x_3851_ = l_Subarray_copy___redArg(v___x_3844_);
v___x_3852_ = l_Subarray_copy___redArg(v___x_3850_);
v___x_3853_ = lean_unsigned_to_nat(1u);
lean_inc_ref(v___x_3846_);
lean_inc_ref(v___x_3851_);
lean_inc(v___x_3818_);
v___f_3854_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__0___boxed), 8, 7);
lean_closure_set(v___f_3854_, 0, v___x_3818_);
lean_closure_set(v___f_3854_, 1, v___x_3851_);
lean_closure_set(v___f_3854_, 2, v___x_3846_);
lean_closure_set(v___f_3854_, 3, v_all_3819_);
lean_closure_set(v___f_3854_, 4, v___x_3820_);
lean_closure_set(v___f_3854_, 5, v___x_3843_);
lean_closure_set(v___f_3854_, 6, v___x_3853_);
v___x_3855_ = lean_nat_sub(v___x_3839_, v___x_3853_);
lean_inc(v___x_3855_);
v___x_3856_ = l_Array_toSubarray___redArg(v_refArgs_3830_, v___x_3838_, v___x_3855_);
v___x_3857_ = l_Subarray_copy___redArg(v___x_3856_);
v___x_3858_ = lean_array_get(v___x_3821_, v_refArgs_3830_, v___x_3855_);
lean_dec(v___x_3855_);
lean_dec_ref(v_refArgs_3830_);
lean_inc(v___x_3858_);
v___x_3859_ = lean_infer_type(v___x_3858_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
if (lean_ptr_tag(v___x_3859_) == 0)
{
lean_object* v_a_3860_; lean_object* v___x_3861_; 
v_a_3860_ = lean_ctor_get(v___x_3859_, 0);
lean_inc(v_a_3860_);
lean_dec_ref_known(v___x_3859_, 1);
v___x_3861_ = lean_infer_type(v_a_3860_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
if (lean_ptr_tag(v___x_3861_) == 0)
{
lean_object* v_a_3862_; lean_object* v___x_3863_; 
v_a_3862_ = lean_ctor_get(v___x_3861_, 0);
lean_inc(v_a_3862_);
lean_dec_ref_known(v___x_3861_, 1);
v___x_3863_ = l_Lean_Meta_typeFormerTypeLevel(v_a_3862_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
if (lean_ptr_tag(v___x_3863_) == 0)
{
lean_object* v_a_3864_; 
v_a_3864_ = lean_ctor_get(v___x_3863_, 0);
lean_inc(v_a_3864_);
lean_dec_ref_known(v___x_3863_, 1);
if (lean_obj_tag(v_a_3864_) == 1)
{
lean_object* v_val_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___f_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; size_t v_sz_3878_; size_t v___x_3879_; lean_object* v___x_3880_; 
v_val_3865_ = lean_ctor_get(v_a_3864_, 0);
lean_inc(v_val_3865_);
lean_dec_ref_known(v_a_3864_, 1);
v___x_3866_ = l_Lean_mkLevelMax(v_val_3865_, v_head_3822_);
v___x_3867_ = lean_array_get_size(v___x_3846_);
v___x_3868_ = l_Array_ofFn___redArg(v___x_3867_, v___f_3854_);
v___x_3869_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__2));
v___x_3870_ = lean_array_get_size(v___x_3868_);
lean_inc_ref(v___x_3868_);
v___x_3871_ = l_Array_toSubarray___redArg(v___x_3868_, v___x_3843_, v___x_3870_);
v___x_3872_ = lean_box(v___x_3840_);
lean_inc(v___x_3838_);
lean_inc_ref(v___x_3846_);
lean_inc_ref(v___x_3871_);
v___f_3873_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__1___boxed), 28, 22);
lean_closure_set(v___f_3873_, 0, v___x_3866_);
lean_closure_set(v___f_3873_, 1, v_tail_3823_);
lean_closure_set(v___f_3873_, 2, v_recName_3824_);
lean_closure_set(v___f_3873_, 3, v___x_3851_);
lean_closure_set(v___f_3873_, 4, v___x_3871_);
lean_closure_set(v___f_3873_, 5, v___x_3846_);
lean_closure_set(v___f_3873_, 6, v___x_3838_);
lean_closure_set(v___f_3873_, 7, v___x_3839_);
lean_closure_set(v___f_3873_, 8, v___x_3852_);
lean_closure_set(v___f_3873_, 9, v___x_3868_);
lean_closure_set(v___f_3873_, 10, v___x_3857_);
lean_closure_set(v___f_3873_, 11, v___x_3858_);
lean_closure_set(v___f_3873_, 12, v___x_3853_);
lean_closure_set(v___f_3873_, 13, v___x_3821_);
lean_closure_set(v___f_3873_, 14, v_val_3849_);
lean_closure_set(v___f_3873_, 15, v___x_3872_);
lean_closure_set(v___f_3873_, 16, v_brecOnGoName_3825_);
lean_closure_set(v___f_3873_, 17, v_levelParams_3826_);
lean_closure_set(v___f_3873_, 18, v___x_3843_);
lean_closure_set(v___f_3873_, 19, v___x_3818_);
lean_closure_set(v___f_3873_, 20, v_brecOnName_3827_);
lean_closure_set(v___f_3873_, 21, v_brecOnEqName_3828_);
v___x_3874_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__3));
v___x_3875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3875_, 0, v___x_3874_);
lean_ctor_set(v___x_3875_, 1, v___x_3867_);
v___x_3876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3876_, 0, v___x_3871_);
lean_ctor_set(v___x_3876_, 1, v___x_3875_);
v___x_3877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3877_, 0, v___x_3869_);
lean_ctor_set(v___x_3877_, 1, v___x_3876_);
v_sz_3878_ = lean_array_size(v___x_3846_);
v___x_3879_ = ((size_t)0ULL);
v___x_3880_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__6(v___x_3838_, v___x_3839_, v___x_3846_, v_sz_3878_, v___x_3879_, v___x_3877_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
lean_dec_ref(v___x_3846_);
lean_dec(v___x_3838_);
if (lean_ptr_tag(v___x_3880_) == 0)
{
lean_object* v_a_3881_; lean_object* v_fst_3882_; uint8_t v___x_3883_; lean_object* v___x_3884_; 
v_a_3881_ = lean_ctor_get(v___x_3880_, 0);
lean_inc(v_a_3881_);
lean_dec_ref_known(v___x_3880_, 1);
v_fst_3882_ = lean_ctor_get(v_a_3881_, 0);
lean_inc(v_fst_3882_);
lean_dec(v_a_3881_);
v___x_3883_ = 0;
v___x_3884_ = l_Lean_Meta_withLocalDeclsD___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec_spec__7(v_fst_3882_, v___f_3873_, v___x_3883_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
return v___x_3884_;
}
else
{
lean_object* v_a_3885_; lean_object* v___x_3887_; uint8_t v_isShared_3888_; uint8_t v_isSharedCheck_3892_; 
lean_dec_ref(v___f_3873_);
v_a_3885_ = lean_ctor_get(v___x_3880_, 0);
v_isSharedCheck_3892_ = !lean_is_exclusive(v___x_3880_);
if (v_isSharedCheck_3892_ == 0)
{
v___x_3887_ = v___x_3880_;
v_isShared_3888_ = v_isSharedCheck_3892_;
goto v_resetjp_3886_;
}
else
{
lean_inc(v_a_3885_);
lean_dec(v___x_3880_);
v___x_3887_ = lean_box(0);
v_isShared_3888_ = v_isSharedCheck_3892_;
goto v_resetjp_3886_;
}
v_resetjp_3886_:
{
lean_object* v___x_3890_; 
if (v_isShared_3888_ == 0)
{
v___x_3890_ = v___x_3887_;
goto v_reusejp_3889_;
}
else
{
lean_object* v_reuseFailAlloc_3891_; 
v_reuseFailAlloc_3891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3891_, 0, v_a_3885_);
v___x_3890_ = v_reuseFailAlloc_3891_;
goto v_reusejp_3889_;
}
v_reusejp_3889_:
{
return v___x_3890_;
}
}
}
}
else
{
lean_object* v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; 
lean_dec(v_a_3864_);
lean_dec_ref(v___x_3857_);
lean_dec_ref(v___f_3854_);
lean_dec_ref(v___x_3852_);
lean_dec_ref(v___x_3851_);
lean_dec(v_val_3849_);
lean_dec_ref(v___x_3846_);
lean_dec(v___x_3838_);
lean_dec(v_brecOnEqName_3828_);
lean_dec(v_brecOnName_3827_);
lean_dec(v_levelParams_3826_);
lean_dec(v_brecOnGoName_3825_);
lean_dec(v_recName_3824_);
lean_dec(v_tail_3823_);
lean_dec(v_head_3822_);
lean_dec_ref(v___x_3821_);
lean_dec(v___x_3818_);
v___x_3893_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__5);
v___x_3894_ = l_Lean_MessageData_ofExpr(v___x_3858_);
v___x_3895_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3895_, 0, v___x_3893_);
lean_ctor_set(v___x_3895_, 1, v___x_3894_);
v___x_3896_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___lam__0___closed__7);
v___x_3897_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3897_, 0, v___x_3895_);
lean_ctor_set(v___x_3897_, 1, v___x_3896_);
v___x_3898_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_3897_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
return v___x_3898_;
}
}
else
{
lean_object* v_a_3899_; lean_object* v___x_3901_; uint8_t v_isShared_3902_; uint8_t v_isSharedCheck_3906_; 
lean_dec(v___x_3858_);
lean_dec_ref(v___x_3857_);
lean_dec_ref(v___f_3854_);
lean_dec_ref(v___x_3852_);
lean_dec_ref(v___x_3851_);
lean_dec(v_val_3849_);
lean_dec_ref(v___x_3846_);
lean_dec(v___x_3838_);
lean_dec(v_brecOnEqName_3828_);
lean_dec(v_brecOnName_3827_);
lean_dec(v_levelParams_3826_);
lean_dec(v_brecOnGoName_3825_);
lean_dec(v_recName_3824_);
lean_dec(v_tail_3823_);
lean_dec(v_head_3822_);
lean_dec_ref(v___x_3821_);
lean_dec(v___x_3818_);
v_a_3899_ = lean_ctor_get(v___x_3863_, 0);
v_isSharedCheck_3906_ = !lean_is_exclusive(v___x_3863_);
if (v_isSharedCheck_3906_ == 0)
{
v___x_3901_ = v___x_3863_;
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
else
{
lean_inc(v_a_3899_);
lean_dec(v___x_3863_);
v___x_3901_ = lean_box(0);
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
v_resetjp_3900_:
{
lean_object* v___x_3904_; 
if (v_isShared_3902_ == 0)
{
v___x_3904_ = v___x_3901_;
goto v_reusejp_3903_;
}
else
{
lean_object* v_reuseFailAlloc_3905_; 
v_reuseFailAlloc_3905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3905_, 0, v_a_3899_);
v___x_3904_ = v_reuseFailAlloc_3905_;
goto v_reusejp_3903_;
}
v_reusejp_3903_:
{
return v___x_3904_;
}
}
}
}
else
{
lean_object* v_a_3907_; lean_object* v___x_3909_; uint8_t v_isShared_3910_; uint8_t v_isSharedCheck_3914_; 
lean_dec(v___x_3858_);
lean_dec_ref(v___x_3857_);
lean_dec_ref(v___f_3854_);
lean_dec_ref(v___x_3852_);
lean_dec_ref(v___x_3851_);
lean_dec(v_val_3849_);
lean_dec_ref(v___x_3846_);
lean_dec(v___x_3838_);
lean_dec(v_brecOnEqName_3828_);
lean_dec(v_brecOnName_3827_);
lean_dec(v_levelParams_3826_);
lean_dec(v_brecOnGoName_3825_);
lean_dec(v_recName_3824_);
lean_dec(v_tail_3823_);
lean_dec(v_head_3822_);
lean_dec_ref(v___x_3821_);
lean_dec(v___x_3818_);
v_a_3907_ = lean_ctor_get(v___x_3861_, 0);
v_isSharedCheck_3914_ = !lean_is_exclusive(v___x_3861_);
if (v_isSharedCheck_3914_ == 0)
{
v___x_3909_ = v___x_3861_;
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
else
{
lean_inc(v_a_3907_);
lean_dec(v___x_3861_);
v___x_3909_ = lean_box(0);
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
v_resetjp_3908_:
{
lean_object* v___x_3912_; 
if (v_isShared_3910_ == 0)
{
v___x_3912_ = v___x_3909_;
goto v_reusejp_3911_;
}
else
{
lean_object* v_reuseFailAlloc_3913_; 
v_reuseFailAlloc_3913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3913_, 0, v_a_3907_);
v___x_3912_ = v_reuseFailAlloc_3913_;
goto v_reusejp_3911_;
}
v_reusejp_3911_:
{
return v___x_3912_;
}
}
}
}
else
{
lean_object* v_a_3915_; lean_object* v___x_3917_; uint8_t v_isShared_3918_; uint8_t v_isSharedCheck_3922_; 
lean_dec(v___x_3858_);
lean_dec_ref(v___x_3857_);
lean_dec_ref(v___f_3854_);
lean_dec_ref(v___x_3852_);
lean_dec_ref(v___x_3851_);
lean_dec(v_val_3849_);
lean_dec_ref(v___x_3846_);
lean_dec(v___x_3838_);
lean_dec(v_brecOnEqName_3828_);
lean_dec(v_brecOnName_3827_);
lean_dec(v_levelParams_3826_);
lean_dec(v_brecOnGoName_3825_);
lean_dec(v_recName_3824_);
lean_dec(v_tail_3823_);
lean_dec(v_head_3822_);
lean_dec_ref(v___x_3821_);
lean_dec(v___x_3818_);
v_a_3915_ = lean_ctor_get(v___x_3859_, 0);
v_isSharedCheck_3922_ = !lean_is_exclusive(v___x_3859_);
if (v_isSharedCheck_3922_ == 0)
{
v___x_3917_ = v___x_3859_;
v_isShared_3918_ = v_isSharedCheck_3922_;
goto v_resetjp_3916_;
}
else
{
lean_inc(v_a_3915_);
lean_dec(v___x_3859_);
v___x_3917_ = lean_box(0);
v_isShared_3918_ = v_isSharedCheck_3922_;
goto v_resetjp_3916_;
}
v_resetjp_3916_:
{
lean_object* v___x_3920_; 
if (v_isShared_3918_ == 0)
{
v___x_3920_ = v___x_3917_;
goto v_reusejp_3919_;
}
else
{
lean_object* v_reuseFailAlloc_3921_; 
v_reuseFailAlloc_3921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3921_, 0, v_a_3915_);
v___x_3920_ = v_reuseFailAlloc_3921_;
goto v_reusejp_3919_;
}
v_reusejp_3919_:
{
return v___x_3920_;
}
}
}
}
else
{
lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; 
lean_dec(v___x_3848_);
lean_dec_ref(v___x_3844_);
lean_dec(v___x_3838_);
lean_dec(v___x_3837_);
lean_dec_ref(v_refArgs_3830_);
lean_dec(v_brecOnEqName_3828_);
lean_dec(v_brecOnName_3827_);
lean_dec(v_levelParams_3826_);
lean_dec(v_brecOnGoName_3825_);
lean_dec(v_recName_3824_);
lean_dec(v_tail_3823_);
lean_dec(v_head_3822_);
lean_dec_ref(v___x_3821_);
lean_dec(v___x_3820_);
lean_dec_ref(v_all_3819_);
lean_dec(v___x_3818_);
v___x_3923_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__5, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__5_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__5);
v___x_3924_ = l_Lean_MessageData_ofExpr(v_type_3829_);
v___x_3925_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3925_, 0, v___x_3923_);
lean_ctor_set(v___x_3925_, 1, v___x_3924_);
v___x_3926_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__7, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__7_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___closed__7);
v___x_3927_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3927_, 0, v___x_3925_);
lean_ctor_set(v___x_3927_, 1, v___x_3926_);
v___x_3928_ = lean_array_to_list(v___x_3846_);
v___x_3929_ = lean_box(0);
v___x_3930_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBRecOnMinorPremise_go_spec__1(v___x_3928_, v___x_3929_);
v___x_3931_ = l_Lean_MessageData_ofList(v___x_3930_);
v___x_3932_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3932_, 0, v___x_3927_);
lean_ctor_set(v___x_3932_, 1, v___x_3931_);
v___x_3933_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_3932_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
return v___x_3933_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___boxed(lean_object** _args){
lean_object* v_nParams_3934_ = _args[0];
lean_object* v_numMotives_3935_ = _args[1];
lean_object* v_numMinors_3936_ = _args[2];
lean_object* v___x_3937_ = _args[3];
lean_object* v_all_3938_ = _args[4];
lean_object* v___x_3939_ = _args[5];
lean_object* v___x_3940_ = _args[6];
lean_object* v_head_3941_ = _args[7];
lean_object* v_tail_3942_ = _args[8];
lean_object* v_recName_3943_ = _args[9];
lean_object* v_brecOnGoName_3944_ = _args[10];
lean_object* v_levelParams_3945_ = _args[11];
lean_object* v_brecOnName_3946_ = _args[12];
lean_object* v_brecOnEqName_3947_ = _args[13];
lean_object* v_type_3948_ = _args[14];
lean_object* v_refArgs_3949_ = _args[15];
lean_object* v_refBody_3950_ = _args[16];
lean_object* v___y_3951_ = _args[17];
lean_object* v___y_3952_ = _args[18];
lean_object* v___y_3953_ = _args[19];
lean_object* v___y_3954_ = _args[20];
lean_object* v___y_3955_ = _args[21];
_start:
{
lean_object* v_res_3956_; 
v_res_3956_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2(v_nParams_3934_, v_numMotives_3935_, v_numMinors_3936_, v___x_3937_, v_all_3938_, v___x_3939_, v___x_3940_, v_head_3941_, v_tail_3942_, v_recName_3943_, v_brecOnGoName_3944_, v_levelParams_3945_, v_brecOnName_3946_, v_brecOnEqName_3947_, v_type_3948_, v_refArgs_3949_, v_refBody_3950_, v___y_3951_, v___y_3952_, v___y_3953_, v___y_3954_);
lean_dec(v___y_3954_);
lean_dec_ref(v___y_3953_);
lean_dec(v___y_3952_);
lean_dec_ref(v___y_3951_);
lean_dec_ref(v_refBody_3950_);
lean_dec(v_numMinors_3936_);
lean_dec(v_numMotives_3935_);
return v_res_3956_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(lean_object* v_recName_3959_, lean_object* v_nParams_3960_, lean_object* v_all_3961_, lean_object* v_brecOnName_3962_, lean_object* v_a_3963_, lean_object* v_a_3964_, lean_object* v_a_3965_, lean_object* v_a_3966_){
_start:
{
lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v_brecOnGoName_3971_; lean_object* v___x_3972_; lean_object* v_brecOnEqName_3973_; lean_object* v___x_3974_; 
v___x_3968_ = l_Lean_instInhabitedExpr;
v___x_3969_ = lean_box(0);
v___x_3970_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__0));
lean_inc_n(v_brecOnName_3962_, 2);
v_brecOnGoName_3971_ = l_Lean_Name_str___override(v_brecOnName_3962_, v___x_3970_);
v___x_3972_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___closed__1));
v_brecOnEqName_3973_ = l_Lean_Name_str___override(v_brecOnName_3962_, v___x_3972_);
lean_inc(v_recName_3959_);
v___x_3974_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_recName_3959_, v_a_3963_, v_a_3964_, v_a_3965_, v_a_3966_);
if (lean_ptr_tag(v___x_3974_) == 0)
{
lean_object* v_a_3975_; lean_object* v___x_3977_; uint8_t v_isShared_3978_; uint8_t v_isSharedCheck_4002_; 
v_a_3975_ = lean_ctor_get(v___x_3974_, 0);
v_isSharedCheck_4002_ = !lean_is_exclusive(v___x_3974_);
if (v_isSharedCheck_4002_ == 0)
{
v___x_3977_ = v___x_3974_;
v_isShared_3978_ = v_isSharedCheck_4002_;
goto v_resetjp_3976_;
}
else
{
lean_inc(v_a_3975_);
lean_dec(v___x_3974_);
v___x_3977_ = lean_box(0);
v_isShared_3978_ = v_isSharedCheck_4002_;
goto v_resetjp_3976_;
}
v_resetjp_3976_:
{
if (lean_obj_tag(v_a_3975_) == 7)
{
lean_object* v_val_3979_; lean_object* v_toConstantVal_3980_; lean_object* v_numMotives_3981_; lean_object* v_numMinors_3982_; lean_object* v_levelParams_3983_; lean_object* v_type_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; 
lean_del_object(v___x_3977_);
v_val_3979_ = lean_ctor_get(v_a_3975_, 0);
lean_inc_ref(v_val_3979_);
lean_dec_ref_known(v_a_3975_, 1);
v_toConstantVal_3980_ = lean_ctor_get(v_val_3979_, 0);
lean_inc_ref(v_toConstantVal_3980_);
v_numMotives_3981_ = lean_ctor_get(v_val_3979_, 4);
lean_inc(v_numMotives_3981_);
v_numMinors_3982_ = lean_ctor_get(v_val_3979_, 5);
lean_inc(v_numMinors_3982_);
lean_dec_ref(v_val_3979_);
v_levelParams_3983_ = lean_ctor_get(v_toConstantVal_3980_, 1);
lean_inc_n(v_levelParams_3983_, 2);
v_type_3984_ = lean_ctor_get(v_toConstantVal_3980_, 2);
lean_inc_ref(v_type_3984_);
lean_dec_ref(v_toConstantVal_3980_);
v___x_3985_ = lean_box(0);
v___x_3986_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__1(v_levelParams_3983_, v___x_3985_);
if (lean_obj_tag(v___x_3986_) == 1)
{
lean_object* v_head_3987_; lean_object* v_tail_3988_; lean_object* v___f_3989_; uint8_t v___x_3990_; lean_object* v___x_3991_; 
v_head_3987_ = lean_ctor_get(v___x_3986_, 0);
lean_inc(v_head_3987_);
v_tail_3988_ = lean_ctor_get(v___x_3986_, 1);
lean_inc(v_tail_3988_);
lean_inc_ref(v_type_3984_);
v___f_3989_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___lam__2___boxed), 22, 15);
lean_closure_set(v___f_3989_, 0, v_nParams_3960_);
lean_closure_set(v___f_3989_, 1, v_numMotives_3981_);
lean_closure_set(v___f_3989_, 2, v_numMinors_3982_);
lean_closure_set(v___f_3989_, 3, v___x_3986_);
lean_closure_set(v___f_3989_, 4, v_all_3961_);
lean_closure_set(v___f_3989_, 5, v___x_3969_);
lean_closure_set(v___f_3989_, 6, v___x_3968_);
lean_closure_set(v___f_3989_, 7, v_head_3987_);
lean_closure_set(v___f_3989_, 8, v_tail_3988_);
lean_closure_set(v___f_3989_, 9, v_recName_3959_);
lean_closure_set(v___f_3989_, 10, v_brecOnGoName_3971_);
lean_closure_set(v___f_3989_, 11, v_levelParams_3983_);
lean_closure_set(v___f_3989_, 12, v_brecOnName_3962_);
lean_closure_set(v___f_3989_, 13, v_brecOnEqName_3973_);
lean_closure_set(v___f_3989_, 14, v_type_3984_);
v___x_3990_ = 0;
v___x_3991_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_buildBelowMinorPremise_go_spec__1___redArg(v_type_3984_, v___f_3989_, v___x_3990_, v_a_3963_, v_a_3964_, v_a_3965_, v_a_3966_);
return v___x_3991_;
}
else
{
lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; 
lean_dec(v___x_3986_);
lean_dec_ref(v_type_3984_);
lean_dec(v_levelParams_3983_);
lean_dec(v_numMinors_3982_);
lean_dec(v_numMotives_3981_);
lean_dec(v_brecOnEqName_3973_);
lean_dec(v_brecOnGoName_3971_);
lean_dec(v_brecOnName_3962_);
lean_dec_ref(v_all_3961_);
lean_dec(v_nParams_3960_);
v___x_3992_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__1);
v___x_3993_ = l_Lean_MessageData_ofName(v_recName_3959_);
v___x_3994_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3994_, 0, v___x_3992_);
lean_ctor_set(v___x_3994_, 1, v___x_3993_);
v___x_3995_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3_once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec___closed__3);
v___x_3996_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3996_, 0, v___x_3994_);
lean_ctor_set(v___x_3996_, 1, v___x_3995_);
v___x_3997_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__6___redArg(v___x_3996_, v_a_3963_, v_a_3964_, v_a_3965_, v_a_3966_);
return v___x_3997_;
}
}
else
{
lean_object* v___x_3998_; lean_object* v___x_4000_; 
lean_dec(v_a_3975_);
lean_dec(v_brecOnEqName_3973_);
lean_dec(v_brecOnGoName_3971_);
lean_dec(v_brecOnName_3962_);
lean_dec_ref(v_all_3961_);
lean_dec(v_nParams_3960_);
lean_dec(v_recName_3959_);
v___x_3998_ = lean_box(0);
if (v_isShared_3978_ == 0)
{
lean_ctor_set(v___x_3977_, 0, v___x_3998_);
v___x_4000_ = v___x_3977_;
goto v_reusejp_3999_;
}
else
{
lean_object* v_reuseFailAlloc_4001_; 
v_reuseFailAlloc_4001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4001_, 0, v___x_3998_);
v___x_4000_ = v_reuseFailAlloc_4001_;
goto v_reusejp_3999_;
}
v_reusejp_3999_:
{
return v___x_4000_;
}
}
}
}
else
{
lean_object* v_a_4003_; lean_object* v___x_4005_; uint8_t v_isShared_4006_; uint8_t v_isSharedCheck_4010_; 
lean_dec(v_brecOnEqName_3973_);
lean_dec(v_brecOnGoName_3971_);
lean_dec(v_brecOnName_3962_);
lean_dec_ref(v_all_3961_);
lean_dec(v_nParams_3960_);
lean_dec(v_recName_3959_);
v_a_4003_ = lean_ctor_get(v___x_3974_, 0);
v_isSharedCheck_4010_ = !lean_is_exclusive(v___x_3974_);
if (v_isSharedCheck_4010_ == 0)
{
v___x_4005_ = v___x_3974_;
v_isShared_4006_ = v_isSharedCheck_4010_;
goto v_resetjp_4004_;
}
else
{
lean_inc(v_a_4003_);
lean_dec(v___x_3974_);
v___x_4005_ = lean_box(0);
v_isShared_4006_ = v_isSharedCheck_4010_;
goto v_resetjp_4004_;
}
v_resetjp_4004_:
{
lean_object* v___x_4008_; 
if (v_isShared_4006_ == 0)
{
v___x_4008_ = v___x_4005_;
goto v_reusejp_4007_;
}
else
{
lean_object* v_reuseFailAlloc_4009_; 
v_reuseFailAlloc_4009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4009_, 0, v_a_4003_);
v___x_4008_ = v_reuseFailAlloc_4009_;
goto v_reusejp_4007_;
}
v_reusejp_4007_:
{
return v___x_4008_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec___boxed(lean_object* v_recName_4011_, lean_object* v_nParams_4012_, lean_object* v_all_4013_, lean_object* v_brecOnName_4014_, lean_object* v_a_4015_, lean_object* v_a_4016_, lean_object* v_a_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_){
_start:
{
lean_object* v_res_4020_; 
v_res_4020_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v_recName_4011_, v_nParams_4012_, v_all_4013_, v_brecOnName_4014_, v_a_4015_, v_a_4016_, v_a_4017_, v_a_4018_);
lean_dec(v_a_4018_);
lean_dec_ref(v_a_4017_);
lean_dec(v_a_4016_);
lean_dec_ref(v_a_4015_);
return v_res_4020_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(lean_object* v_upperBound_4021_, lean_object* v___x_4022_, lean_object* v___x_4023_, lean_object* v___x_4024_, lean_object* v___x_4025_, lean_object* v_a_4026_, lean_object* v_b_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_){
_start:
{
uint8_t v___x_4033_; 
v___x_4033_ = lean_nat_dec_lt(v_a_4026_, v_upperBound_4021_);
if (v___x_4033_ == 0)
{
lean_object* v___x_4034_; 
lean_dec(v_a_4026_);
lean_dec_ref(v___x_4025_);
lean_dec(v___x_4024_);
lean_dec(v___x_4023_);
lean_dec(v___x_4022_);
v___x_4034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4034_, 0, v_b_4027_);
return v___x_4034_;
}
else
{
lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; 
v___x_4035_ = lean_box(0);
v___x_4036_ = lean_unsigned_to_nat(1u);
v___x_4037_ = lean_nat_add(v_a_4026_, v___x_4036_);
lean_dec(v_a_4026_);
lean_inc_n(v___x_4037_, 2);
lean_inc(v___x_4022_);
v___x_4038_ = lean_name_append_index_after(v___x_4022_, v___x_4037_);
lean_inc(v___x_4023_);
v___x_4039_ = lean_name_append_index_after(v___x_4023_, v___x_4037_);
lean_inc_ref(v___x_4025_);
lean_inc(v___x_4024_);
v___x_4040_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v___x_4038_, v___x_4024_, v___x_4025_, v___x_4039_, v___y_4028_, v___y_4029_, v___y_4030_, v___y_4031_);
if (lean_ptr_tag(v___x_4040_) == 0)
{
lean_dec_ref_known(v___x_4040_, 1);
v_a_4026_ = v___x_4037_;
v_b_4027_ = v___x_4035_;
goto _start;
}
else
{
lean_dec(v___x_4037_);
lean_dec_ref(v___x_4025_);
lean_dec(v___x_4024_);
lean_dec(v___x_4023_);
lean_dec(v___x_4022_);
return v___x_4040_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg___boxed(lean_object* v_upperBound_4042_, lean_object* v___x_4043_, lean_object* v___x_4044_, lean_object* v___x_4045_, lean_object* v___x_4046_, lean_object* v_a_4047_, lean_object* v_b_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_){
_start:
{
lean_object* v_res_4054_; 
v_res_4054_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_upperBound_4042_, v___x_4043_, v___x_4044_, v___x_4045_, v___x_4046_, v_a_4047_, v_b_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_);
lean_dec(v___y_4052_);
lean_dec_ref(v___y_4051_);
lean_dec(v___y_4050_);
lean_dec_ref(v___y_4049_);
lean_dec(v_upperBound_4042_);
return v_res_4054_;
}
}
static lean_object* _init_l_Lean_mkBRecOn___closed__2(void){
_start:
{
lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; 
v___x_4059_ = ((lean_object*)(l_Lean_mkBRecOn___closed__1));
v___x_4060_ = ((lean_object*)(l_Lean_mkBelow___closed__5));
v___x_4061_ = l_Lean_Name_append(v___x_4060_, v___x_4059_);
return v___x_4061_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkBRecOn(lean_object* v_indName_4062_, lean_object* v_a_4063_, lean_object* v_a_4064_, lean_object* v_a_4065_, lean_object* v_a_4066_){
_start:
{
lean_object* v_toCold_4068_; lean_object* v_options_4069_; lean_object* v_inheritedTraceOptions_4070_; uint8_t v_hasTrace_4071_; lean_object* v___x_4072_; 
v_toCold_4068_ = lean_ctor_get(v_a_4065_, 0);
v_options_4069_ = lean_ctor_get(v_toCold_4068_, 2);
v_inheritedTraceOptions_4070_ = lean_ctor_get(v_toCold_4068_, 11);
v_hasTrace_4071_ = lean_ctor_get_uint8(v_options_4069_, sizeof(void*)*1);
v___x_4072_ = lean_box(0);
if (v_hasTrace_4071_ == 0)
{
lean_object* v___x_4073_; 
lean_inc(v_indName_4062_);
v___x_4073_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4073_) == 0)
{
lean_object* v_a_4074_; lean_object* v___x_4076_; uint8_t v_isShared_4077_; uint8_t v_isSharedCheck_4157_; 
v_a_4074_ = lean_ctor_get(v___x_4073_, 0);
v_isSharedCheck_4157_ = !lean_is_exclusive(v___x_4073_);
if (v_isSharedCheck_4157_ == 0)
{
v___x_4076_ = v___x_4073_;
v_isShared_4077_ = v_isSharedCheck_4157_;
goto v_resetjp_4075_;
}
else
{
lean_inc(v_a_4074_);
lean_dec(v___x_4073_);
v___x_4076_ = lean_box(0);
v_isShared_4077_ = v_isSharedCheck_4157_;
goto v_resetjp_4075_;
}
v_resetjp_4075_:
{
if (lean_obj_tag(v_a_4074_) == 5)
{
lean_object* v_val_4078_; uint8_t v_isRec_4079_; 
v_val_4078_ = lean_ctor_get(v_a_4074_, 0);
lean_inc_ref(v_val_4078_);
lean_dec_ref_known(v_a_4074_, 1);
v_isRec_4079_ = lean_ctor_get_uint8(v_val_4078_, sizeof(void*)*6);
if (v_isRec_4079_ == 0)
{
lean_object* v___x_4080_; lean_object* v___x_4082_; 
lean_dec_ref(v_val_4078_);
lean_dec(v_indName_4062_);
v___x_4080_ = lean_box(0);
if (v_isShared_4077_ == 0)
{
lean_ctor_set(v___x_4076_, 0, v___x_4080_);
v___x_4082_ = v___x_4076_;
goto v_reusejp_4081_;
}
else
{
lean_object* v_reuseFailAlloc_4083_; 
v_reuseFailAlloc_4083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4083_, 0, v___x_4080_);
v___x_4082_ = v_reuseFailAlloc_4083_;
goto v_reusejp_4081_;
}
v_reusejp_4081_:
{
return v___x_4082_;
}
}
else
{
lean_object* v_toConstantVal_4084_; lean_object* v_numParams_4085_; lean_object* v_all_4086_; lean_object* v_numNested_4087_; lean_object* v_type_4088_; lean_object* v___x_4089_; 
lean_del_object(v___x_4076_);
v_toConstantVal_4084_ = lean_ctor_get(v_val_4078_, 0);
lean_inc_ref(v_toConstantVal_4084_);
v_numParams_4085_ = lean_ctor_get(v_val_4078_, 1);
lean_inc(v_numParams_4085_);
v_all_4086_ = lean_ctor_get(v_val_4078_, 3);
lean_inc(v_all_4086_);
v_numNested_4087_ = lean_ctor_get(v_val_4078_, 5);
lean_inc(v_numNested_4087_);
lean_dec_ref(v_val_4078_);
v_type_4088_ = lean_ctor_get(v_toConstantVal_4084_, 2);
lean_inc_ref(v_type_4088_);
lean_dec_ref(v_toConstantVal_4084_);
v___x_4089_ = l_Lean_Meta_isPropFormerType(v_type_4088_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4089_) == 0)
{
lean_object* v_a_4090_; lean_object* v___x_4092_; uint8_t v_isShared_4093_; uint8_t v_isSharedCheck_4144_; 
v_a_4090_ = lean_ctor_get(v___x_4089_, 0);
v_isSharedCheck_4144_ = !lean_is_exclusive(v___x_4089_);
if (v_isSharedCheck_4144_ == 0)
{
v___x_4092_ = v___x_4089_;
v_isShared_4093_ = v_isSharedCheck_4144_;
goto v_resetjp_4091_;
}
else
{
lean_inc(v_a_4090_);
lean_dec(v___x_4089_);
v___x_4092_ = lean_box(0);
v_isShared_4093_ = v_isSharedCheck_4144_;
goto v_resetjp_4091_;
}
v_resetjp_4091_:
{
uint8_t v___x_4094_; 
v___x_4094_ = lean_unbox(v_a_4090_);
lean_dec(v_a_4090_);
if (v___x_4094_ == 0)
{
lean_object* v___x_4095_; 
lean_del_object(v___x_4092_);
lean_inc(v_indName_4062_);
v___x_4095_ = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4095_) == 0)
{
lean_object* v_a_4096_; lean_object* v___x_4098_; uint8_t v_isShared_4099_; uint8_t v_isSharedCheck_4131_; 
v_a_4096_ = lean_ctor_get(v___x_4095_, 0);
v_isSharedCheck_4131_ = !lean_is_exclusive(v___x_4095_);
if (v_isSharedCheck_4131_ == 0)
{
v___x_4098_ = v___x_4095_;
v_isShared_4099_ = v_isSharedCheck_4131_;
goto v_resetjp_4097_;
}
else
{
lean_inc(v_a_4096_);
lean_dec(v___x_4095_);
v___x_4098_ = lean_box(0);
v_isShared_4099_ = v_isSharedCheck_4131_;
goto v_resetjp_4097_;
}
v_resetjp_4097_:
{
uint8_t v___x_4100_; 
v___x_4100_ = lean_unbox(v_a_4096_);
lean_dec(v_a_4096_);
if (v___x_4100_ == 0)
{
lean_object* v___x_4101_; lean_object* v___x_4103_; 
lean_dec(v_numNested_4087_);
lean_dec(v_all_4086_);
lean_dec(v_numParams_4085_);
lean_dec(v_indName_4062_);
v___x_4101_ = lean_box(0);
if (v_isShared_4099_ == 0)
{
lean_ctor_set(v___x_4098_, 0, v___x_4101_);
v___x_4103_ = v___x_4098_;
goto v_reusejp_4102_;
}
else
{
lean_object* v_reuseFailAlloc_4104_; 
v_reuseFailAlloc_4104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4104_, 0, v___x_4101_);
v___x_4103_ = v_reuseFailAlloc_4104_;
goto v_reusejp_4102_;
}
v_reusejp_4102_:
{
return v___x_4103_;
}
}
else
{
lean_object* v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4107_; lean_object* v___x_4108_; 
lean_del_object(v___x_4098_);
lean_inc_n(v_indName_4062_, 2);
v___x_4105_ = l_Lean_mkRecName(v_indName_4062_);
v___x_4106_ = l_Lean_mkBRecOnName(v_indName_4062_);
lean_inc(v_all_4086_);
v___x_4107_ = lean_array_mk(v_all_4086_);
lean_inc(v___x_4106_);
lean_inc_ref(v___x_4107_);
lean_inc(v_numParams_4085_);
lean_inc(v___x_4105_);
v___x_4108_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v___x_4105_, v_numParams_4085_, v___x_4107_, v___x_4106_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4108_) == 0)
{
lean_object* v___x_4110_; uint8_t v_isShared_4111_; uint8_t v_isSharedCheck_4129_; 
v_isSharedCheck_4129_ = !lean_is_exclusive(v___x_4108_);
if (v_isSharedCheck_4129_ == 0)
{
lean_object* v_unused_4130_; 
v_unused_4130_ = lean_ctor_get(v___x_4108_, 0);
lean_dec(v_unused_4130_);
v___x_4110_ = v___x_4108_;
v_isShared_4111_ = v_isSharedCheck_4129_;
goto v_resetjp_4109_;
}
else
{
lean_dec(v___x_4108_);
v___x_4110_ = lean_box(0);
v_isShared_4111_ = v_isSharedCheck_4129_;
goto v_resetjp_4109_;
}
v_resetjp_4109_:
{
lean_object* v___x_4112_; lean_object* v___x_4113_; uint8_t v___x_4114_; 
v___x_4112_ = lean_unsigned_to_nat(0u);
v___x_4113_ = l_List_get_x21Internal___redArg(v___x_4072_, v_all_4086_, v___x_4112_);
lean_dec(v_all_4086_);
v___x_4114_ = lean_name_eq(v___x_4113_, v_indName_4062_);
lean_dec(v_indName_4062_);
lean_dec(v___x_4113_);
if (v___x_4114_ == 0)
{
lean_object* v___x_4115_; lean_object* v___x_4117_; 
lean_dec_ref(v___x_4107_);
lean_dec(v___x_4106_);
lean_dec(v___x_4105_);
lean_dec(v_numNested_4087_);
lean_dec(v_numParams_4085_);
v___x_4115_ = lean_box(0);
if (v_isShared_4111_ == 0)
{
lean_ctor_set(v___x_4110_, 0, v___x_4115_);
v___x_4117_ = v___x_4110_;
goto v_reusejp_4116_;
}
else
{
lean_object* v_reuseFailAlloc_4118_; 
v_reuseFailAlloc_4118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4118_, 0, v___x_4115_);
v___x_4117_ = v_reuseFailAlloc_4118_;
goto v_reusejp_4116_;
}
v_reusejp_4116_:
{
return v___x_4117_;
}
}
else
{
lean_object* v___x_4119_; lean_object* v___x_4120_; 
lean_del_object(v___x_4110_);
v___x_4119_ = lean_box(0);
v___x_4120_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_numNested_4087_, v___x_4105_, v___x_4106_, v_numParams_4085_, v___x_4107_, v___x_4112_, v___x_4119_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
lean_dec(v_numNested_4087_);
if (lean_ptr_tag(v___x_4120_) == 0)
{
lean_object* v___x_4122_; uint8_t v_isShared_4123_; uint8_t v_isSharedCheck_4127_; 
v_isSharedCheck_4127_ = !lean_is_exclusive(v___x_4120_);
if (v_isSharedCheck_4127_ == 0)
{
lean_object* v_unused_4128_; 
v_unused_4128_ = lean_ctor_get(v___x_4120_, 0);
lean_dec(v_unused_4128_);
v___x_4122_ = v___x_4120_;
v_isShared_4123_ = v_isSharedCheck_4127_;
goto v_resetjp_4121_;
}
else
{
lean_dec(v___x_4120_);
v___x_4122_ = lean_box(0);
v_isShared_4123_ = v_isSharedCheck_4127_;
goto v_resetjp_4121_;
}
v_resetjp_4121_:
{
lean_object* v___x_4125_; 
if (v_isShared_4123_ == 0)
{
lean_ctor_set(v___x_4122_, 0, v___x_4119_);
v___x_4125_ = v___x_4122_;
goto v_reusejp_4124_;
}
else
{
lean_object* v_reuseFailAlloc_4126_; 
v_reuseFailAlloc_4126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4126_, 0, v___x_4119_);
v___x_4125_ = v_reuseFailAlloc_4126_;
goto v_reusejp_4124_;
}
v_reusejp_4124_:
{
return v___x_4125_;
}
}
}
else
{
return v___x_4120_;
}
}
}
}
else
{
lean_dec_ref(v___x_4107_);
lean_dec(v___x_4106_);
lean_dec(v___x_4105_);
lean_dec(v_numNested_4087_);
lean_dec(v_all_4086_);
lean_dec(v_numParams_4085_);
lean_dec(v_indName_4062_);
return v___x_4108_;
}
}
}
}
else
{
lean_object* v_a_4132_; lean_object* v___x_4134_; uint8_t v_isShared_4135_; uint8_t v_isSharedCheck_4139_; 
lean_dec(v_numNested_4087_);
lean_dec(v_all_4086_);
lean_dec(v_numParams_4085_);
lean_dec(v_indName_4062_);
v_a_4132_ = lean_ctor_get(v___x_4095_, 0);
v_isSharedCheck_4139_ = !lean_is_exclusive(v___x_4095_);
if (v_isSharedCheck_4139_ == 0)
{
v___x_4134_ = v___x_4095_;
v_isShared_4135_ = v_isSharedCheck_4139_;
goto v_resetjp_4133_;
}
else
{
lean_inc(v_a_4132_);
lean_dec(v___x_4095_);
v___x_4134_ = lean_box(0);
v_isShared_4135_ = v_isSharedCheck_4139_;
goto v_resetjp_4133_;
}
v_resetjp_4133_:
{
lean_object* v___x_4137_; 
if (v_isShared_4135_ == 0)
{
v___x_4137_ = v___x_4134_;
goto v_reusejp_4136_;
}
else
{
lean_object* v_reuseFailAlloc_4138_; 
v_reuseFailAlloc_4138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4138_, 0, v_a_4132_);
v___x_4137_ = v_reuseFailAlloc_4138_;
goto v_reusejp_4136_;
}
v_reusejp_4136_:
{
return v___x_4137_;
}
}
}
}
else
{
lean_object* v___x_4140_; lean_object* v___x_4142_; 
lean_dec(v_numNested_4087_);
lean_dec(v_all_4086_);
lean_dec(v_numParams_4085_);
lean_dec(v_indName_4062_);
v___x_4140_ = lean_box(0);
if (v_isShared_4093_ == 0)
{
lean_ctor_set(v___x_4092_, 0, v___x_4140_);
v___x_4142_ = v___x_4092_;
goto v_reusejp_4141_;
}
else
{
lean_object* v_reuseFailAlloc_4143_; 
v_reuseFailAlloc_4143_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4143_, 0, v___x_4140_);
v___x_4142_ = v_reuseFailAlloc_4143_;
goto v_reusejp_4141_;
}
v_reusejp_4141_:
{
return v___x_4142_;
}
}
}
}
else
{
lean_object* v_a_4145_; lean_object* v___x_4147_; uint8_t v_isShared_4148_; uint8_t v_isSharedCheck_4152_; 
lean_dec(v_numNested_4087_);
lean_dec(v_all_4086_);
lean_dec(v_numParams_4085_);
lean_dec(v_indName_4062_);
v_a_4145_ = lean_ctor_get(v___x_4089_, 0);
v_isSharedCheck_4152_ = !lean_is_exclusive(v___x_4089_);
if (v_isSharedCheck_4152_ == 0)
{
v___x_4147_ = v___x_4089_;
v_isShared_4148_ = v_isSharedCheck_4152_;
goto v_resetjp_4146_;
}
else
{
lean_inc(v_a_4145_);
lean_dec(v___x_4089_);
v___x_4147_ = lean_box(0);
v_isShared_4148_ = v_isSharedCheck_4152_;
goto v_resetjp_4146_;
}
v_resetjp_4146_:
{
lean_object* v___x_4150_; 
if (v_isShared_4148_ == 0)
{
v___x_4150_ = v___x_4147_;
goto v_reusejp_4149_;
}
else
{
lean_object* v_reuseFailAlloc_4151_; 
v_reuseFailAlloc_4151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4151_, 0, v_a_4145_);
v___x_4150_ = v_reuseFailAlloc_4151_;
goto v_reusejp_4149_;
}
v_reusejp_4149_:
{
return v___x_4150_;
}
}
}
}
}
else
{
lean_object* v___x_4153_; lean_object* v___x_4155_; 
lean_dec(v_a_4074_);
lean_dec(v_indName_4062_);
v___x_4153_ = lean_box(0);
if (v_isShared_4077_ == 0)
{
lean_ctor_set(v___x_4076_, 0, v___x_4153_);
v___x_4155_ = v___x_4076_;
goto v_reusejp_4154_;
}
else
{
lean_object* v_reuseFailAlloc_4156_; 
v_reuseFailAlloc_4156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4156_, 0, v___x_4153_);
v___x_4155_ = v_reuseFailAlloc_4156_;
goto v_reusejp_4154_;
}
v_reusejp_4154_:
{
return v___x_4155_;
}
}
}
}
else
{
lean_object* v_a_4158_; lean_object* v___x_4160_; uint8_t v_isShared_4161_; uint8_t v_isSharedCheck_4165_; 
lean_dec(v_indName_4062_);
v_a_4158_ = lean_ctor_get(v___x_4073_, 0);
v_isSharedCheck_4165_ = !lean_is_exclusive(v___x_4073_);
if (v_isSharedCheck_4165_ == 0)
{
v___x_4160_ = v___x_4073_;
v_isShared_4161_ = v_isSharedCheck_4165_;
goto v_resetjp_4159_;
}
else
{
lean_inc(v_a_4158_);
lean_dec(v___x_4073_);
v___x_4160_ = lean_box(0);
v_isShared_4161_ = v_isSharedCheck_4165_;
goto v_resetjp_4159_;
}
v_resetjp_4159_:
{
lean_object* v___x_4163_; 
if (v_isShared_4161_ == 0)
{
v___x_4163_ = v___x_4160_;
goto v_reusejp_4162_;
}
else
{
lean_object* v_reuseFailAlloc_4164_; 
v_reuseFailAlloc_4164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4164_, 0, v_a_4158_);
v___x_4163_ = v_reuseFailAlloc_4164_;
goto v_reusejp_4162_;
}
v_reusejp_4162_:
{
return v___x_4163_;
}
}
}
}
else
{
lean_object* v___f_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; uint8_t v___x_4170_; lean_object* v___y_4172_; lean_object* v___y_4173_; lean_object* v_a_4174_; lean_object* v___y_4187_; lean_object* v___y_4188_; lean_object* v_a_4189_; lean_object* v___y_4192_; lean_object* v___y_4193_; lean_object* v_a_4194_; lean_object* v___y_4197_; lean_object* v___y_4198_; lean_object* v_a_4199_; lean_object* v___y_4209_; lean_object* v___y_4210_; lean_object* v_a_4211_; lean_object* v___y_4214_; lean_object* v___y_4215_; lean_object* v_a_4216_; 
lean_inc(v_indName_4062_);
v___f_4166_ = lean_alloc_closure((void*)(l_Lean_mkBelow___lam__0___boxed), 7, 1);
lean_closure_set(v___f_4166_, 0, v_indName_4062_);
v___x_4167_ = ((lean_object*)(l_Lean_mkBRecOn___closed__1));
v___x_4168_ = ((lean_object*)(l_Lean_mkBelow___closed__3));
v___x_4169_ = lean_obj_once(&l_Lean_mkBRecOn___closed__2, &l_Lean_mkBRecOn___closed__2_once, _init_l_Lean_mkBRecOn___closed__2);
v___x_4170_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4070_, v_options_4069_, v___x_4169_);
if (v___x_4170_ == 0)
{
lean_object* v___x_4293_; uint8_t v___x_4294_; 
v___x_4293_ = l_Lean_trace_profiler;
v___x_4294_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_options_4069_, v___x_4293_);
if (v___x_4294_ == 0)
{
lean_object* v___x_4295_; 
lean_dec_ref(v___f_4166_);
lean_inc(v_indName_4062_);
v___x_4295_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4295_) == 0)
{
lean_object* v_a_4296_; lean_object* v___x_4298_; uint8_t v_isShared_4299_; uint8_t v_isSharedCheck_4379_; 
v_a_4296_ = lean_ctor_get(v___x_4295_, 0);
v_isSharedCheck_4379_ = !lean_is_exclusive(v___x_4295_);
if (v_isSharedCheck_4379_ == 0)
{
v___x_4298_ = v___x_4295_;
v_isShared_4299_ = v_isSharedCheck_4379_;
goto v_resetjp_4297_;
}
else
{
lean_inc(v_a_4296_);
lean_dec(v___x_4295_);
v___x_4298_ = lean_box(0);
v_isShared_4299_ = v_isSharedCheck_4379_;
goto v_resetjp_4297_;
}
v_resetjp_4297_:
{
if (lean_obj_tag(v_a_4296_) == 5)
{
lean_object* v_val_4300_; uint8_t v_isRec_4301_; 
v_val_4300_ = lean_ctor_get(v_a_4296_, 0);
lean_inc_ref(v_val_4300_);
lean_dec_ref_known(v_a_4296_, 1);
v_isRec_4301_ = lean_ctor_get_uint8(v_val_4300_, sizeof(void*)*6);
if (v_isRec_4301_ == 0)
{
lean_object* v___x_4302_; lean_object* v___x_4304_; 
lean_dec_ref(v_val_4300_);
lean_dec(v_indName_4062_);
v___x_4302_ = lean_box(0);
if (v_isShared_4299_ == 0)
{
lean_ctor_set(v___x_4298_, 0, v___x_4302_);
v___x_4304_ = v___x_4298_;
goto v_reusejp_4303_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v___x_4302_);
v___x_4304_ = v_reuseFailAlloc_4305_;
goto v_reusejp_4303_;
}
v_reusejp_4303_:
{
return v___x_4304_;
}
}
else
{
lean_object* v_toConstantVal_4306_; lean_object* v_numParams_4307_; lean_object* v_all_4308_; lean_object* v_numNested_4309_; lean_object* v_type_4310_; lean_object* v___x_4311_; 
lean_del_object(v___x_4298_);
v_toConstantVal_4306_ = lean_ctor_get(v_val_4300_, 0);
lean_inc_ref(v_toConstantVal_4306_);
v_numParams_4307_ = lean_ctor_get(v_val_4300_, 1);
lean_inc(v_numParams_4307_);
v_all_4308_ = lean_ctor_get(v_val_4300_, 3);
lean_inc(v_all_4308_);
v_numNested_4309_ = lean_ctor_get(v_val_4300_, 5);
lean_inc(v_numNested_4309_);
lean_dec_ref(v_val_4300_);
v_type_4310_ = lean_ctor_get(v_toConstantVal_4306_, 2);
lean_inc_ref(v_type_4310_);
lean_dec_ref(v_toConstantVal_4306_);
v___x_4311_ = l_Lean_Meta_isPropFormerType(v_type_4310_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4311_) == 0)
{
lean_object* v_a_4312_; lean_object* v___x_4314_; uint8_t v_isShared_4315_; uint8_t v_isSharedCheck_4366_; 
v_a_4312_ = lean_ctor_get(v___x_4311_, 0);
v_isSharedCheck_4366_ = !lean_is_exclusive(v___x_4311_);
if (v_isSharedCheck_4366_ == 0)
{
v___x_4314_ = v___x_4311_;
v_isShared_4315_ = v_isSharedCheck_4366_;
goto v_resetjp_4313_;
}
else
{
lean_inc(v_a_4312_);
lean_dec(v___x_4311_);
v___x_4314_ = lean_box(0);
v_isShared_4315_ = v_isSharedCheck_4366_;
goto v_resetjp_4313_;
}
v_resetjp_4313_:
{
uint8_t v___x_4316_; 
v___x_4316_ = lean_unbox(v_a_4312_);
lean_dec(v_a_4312_);
if (v___x_4316_ == 0)
{
lean_object* v___x_4317_; 
lean_del_object(v___x_4314_);
lean_inc(v_indName_4062_);
v___x_4317_ = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4317_) == 0)
{
lean_object* v_a_4318_; lean_object* v___x_4320_; uint8_t v_isShared_4321_; uint8_t v_isSharedCheck_4353_; 
v_a_4318_ = lean_ctor_get(v___x_4317_, 0);
v_isSharedCheck_4353_ = !lean_is_exclusive(v___x_4317_);
if (v_isSharedCheck_4353_ == 0)
{
v___x_4320_ = v___x_4317_;
v_isShared_4321_ = v_isSharedCheck_4353_;
goto v_resetjp_4319_;
}
else
{
lean_inc(v_a_4318_);
lean_dec(v___x_4317_);
v___x_4320_ = lean_box(0);
v_isShared_4321_ = v_isSharedCheck_4353_;
goto v_resetjp_4319_;
}
v_resetjp_4319_:
{
uint8_t v___x_4322_; 
v___x_4322_ = lean_unbox(v_a_4318_);
lean_dec(v_a_4318_);
if (v___x_4322_ == 0)
{
lean_object* v___x_4323_; lean_object* v___x_4325_; 
lean_dec(v_numNested_4309_);
lean_dec(v_all_4308_);
lean_dec(v_numParams_4307_);
lean_dec(v_indName_4062_);
v___x_4323_ = lean_box(0);
if (v_isShared_4321_ == 0)
{
lean_ctor_set(v___x_4320_, 0, v___x_4323_);
v___x_4325_ = v___x_4320_;
goto v_reusejp_4324_;
}
else
{
lean_object* v_reuseFailAlloc_4326_; 
v_reuseFailAlloc_4326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4326_, 0, v___x_4323_);
v___x_4325_ = v_reuseFailAlloc_4326_;
goto v_reusejp_4324_;
}
v_reusejp_4324_:
{
return v___x_4325_;
}
}
else
{
lean_object* v___x_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; 
lean_del_object(v___x_4320_);
lean_inc_n(v_indName_4062_, 2);
v___x_4327_ = l_Lean_mkRecName(v_indName_4062_);
v___x_4328_ = l_Lean_mkBRecOnName(v_indName_4062_);
lean_inc(v_all_4308_);
v___x_4329_ = lean_array_mk(v_all_4308_);
lean_inc(v___x_4328_);
lean_inc_ref(v___x_4329_);
lean_inc(v_numParams_4307_);
lean_inc(v___x_4327_);
v___x_4330_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v___x_4327_, v_numParams_4307_, v___x_4329_, v___x_4328_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4330_) == 0)
{
lean_object* v___x_4332_; uint8_t v_isShared_4333_; uint8_t v_isSharedCheck_4351_; 
v_isSharedCheck_4351_ = !lean_is_exclusive(v___x_4330_);
if (v_isSharedCheck_4351_ == 0)
{
lean_object* v_unused_4352_; 
v_unused_4352_ = lean_ctor_get(v___x_4330_, 0);
lean_dec(v_unused_4352_);
v___x_4332_ = v___x_4330_;
v_isShared_4333_ = v_isSharedCheck_4351_;
goto v_resetjp_4331_;
}
else
{
lean_dec(v___x_4330_);
v___x_4332_ = lean_box(0);
v_isShared_4333_ = v_isSharedCheck_4351_;
goto v_resetjp_4331_;
}
v_resetjp_4331_:
{
lean_object* v___x_4334_; lean_object* v___x_4335_; uint8_t v___x_4336_; 
v___x_4334_ = lean_unsigned_to_nat(0u);
v___x_4335_ = l_List_get_x21Internal___redArg(v___x_4072_, v_all_4308_, v___x_4334_);
lean_dec(v_all_4308_);
v___x_4336_ = lean_name_eq(v___x_4335_, v_indName_4062_);
lean_dec(v_indName_4062_);
lean_dec(v___x_4335_);
if (v___x_4336_ == 0)
{
lean_object* v___x_4337_; lean_object* v___x_4339_; 
lean_dec_ref(v___x_4329_);
lean_dec(v___x_4328_);
lean_dec(v___x_4327_);
lean_dec(v_numNested_4309_);
lean_dec(v_numParams_4307_);
v___x_4337_ = lean_box(0);
if (v_isShared_4333_ == 0)
{
lean_ctor_set(v___x_4332_, 0, v___x_4337_);
v___x_4339_ = v___x_4332_;
goto v_reusejp_4338_;
}
else
{
lean_object* v_reuseFailAlloc_4340_; 
v_reuseFailAlloc_4340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4340_, 0, v___x_4337_);
v___x_4339_ = v_reuseFailAlloc_4340_;
goto v_reusejp_4338_;
}
v_reusejp_4338_:
{
return v___x_4339_;
}
}
else
{
lean_object* v___x_4341_; lean_object* v___x_4342_; 
lean_del_object(v___x_4332_);
v___x_4341_ = lean_box(0);
v___x_4342_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_numNested_4309_, v___x_4327_, v___x_4328_, v_numParams_4307_, v___x_4329_, v___x_4334_, v___x_4341_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
lean_dec(v_numNested_4309_);
if (lean_ptr_tag(v___x_4342_) == 0)
{
lean_object* v___x_4344_; uint8_t v_isShared_4345_; uint8_t v_isSharedCheck_4349_; 
v_isSharedCheck_4349_ = !lean_is_exclusive(v___x_4342_);
if (v_isSharedCheck_4349_ == 0)
{
lean_object* v_unused_4350_; 
v_unused_4350_ = lean_ctor_get(v___x_4342_, 0);
lean_dec(v_unused_4350_);
v___x_4344_ = v___x_4342_;
v_isShared_4345_ = v_isSharedCheck_4349_;
goto v_resetjp_4343_;
}
else
{
lean_dec(v___x_4342_);
v___x_4344_ = lean_box(0);
v_isShared_4345_ = v_isSharedCheck_4349_;
goto v_resetjp_4343_;
}
v_resetjp_4343_:
{
lean_object* v___x_4347_; 
if (v_isShared_4345_ == 0)
{
lean_ctor_set(v___x_4344_, 0, v___x_4341_);
v___x_4347_ = v___x_4344_;
goto v_reusejp_4346_;
}
else
{
lean_object* v_reuseFailAlloc_4348_; 
v_reuseFailAlloc_4348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4348_, 0, v___x_4341_);
v___x_4347_ = v_reuseFailAlloc_4348_;
goto v_reusejp_4346_;
}
v_reusejp_4346_:
{
return v___x_4347_;
}
}
}
else
{
return v___x_4342_;
}
}
}
}
else
{
lean_dec_ref(v___x_4329_);
lean_dec(v___x_4328_);
lean_dec(v___x_4327_);
lean_dec(v_numNested_4309_);
lean_dec(v_all_4308_);
lean_dec(v_numParams_4307_);
lean_dec(v_indName_4062_);
return v___x_4330_;
}
}
}
}
else
{
lean_object* v_a_4354_; lean_object* v___x_4356_; uint8_t v_isShared_4357_; uint8_t v_isSharedCheck_4361_; 
lean_dec(v_numNested_4309_);
lean_dec(v_all_4308_);
lean_dec(v_numParams_4307_);
lean_dec(v_indName_4062_);
v_a_4354_ = lean_ctor_get(v___x_4317_, 0);
v_isSharedCheck_4361_ = !lean_is_exclusive(v___x_4317_);
if (v_isSharedCheck_4361_ == 0)
{
v___x_4356_ = v___x_4317_;
v_isShared_4357_ = v_isSharedCheck_4361_;
goto v_resetjp_4355_;
}
else
{
lean_inc(v_a_4354_);
lean_dec(v___x_4317_);
v___x_4356_ = lean_box(0);
v_isShared_4357_ = v_isSharedCheck_4361_;
goto v_resetjp_4355_;
}
v_resetjp_4355_:
{
lean_object* v___x_4359_; 
if (v_isShared_4357_ == 0)
{
v___x_4359_ = v___x_4356_;
goto v_reusejp_4358_;
}
else
{
lean_object* v_reuseFailAlloc_4360_; 
v_reuseFailAlloc_4360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4360_, 0, v_a_4354_);
v___x_4359_ = v_reuseFailAlloc_4360_;
goto v_reusejp_4358_;
}
v_reusejp_4358_:
{
return v___x_4359_;
}
}
}
}
else
{
lean_object* v___x_4362_; lean_object* v___x_4364_; 
lean_dec(v_numNested_4309_);
lean_dec(v_all_4308_);
lean_dec(v_numParams_4307_);
lean_dec(v_indName_4062_);
v___x_4362_ = lean_box(0);
if (v_isShared_4315_ == 0)
{
lean_ctor_set(v___x_4314_, 0, v___x_4362_);
v___x_4364_ = v___x_4314_;
goto v_reusejp_4363_;
}
else
{
lean_object* v_reuseFailAlloc_4365_; 
v_reuseFailAlloc_4365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4365_, 0, v___x_4362_);
v___x_4364_ = v_reuseFailAlloc_4365_;
goto v_reusejp_4363_;
}
v_reusejp_4363_:
{
return v___x_4364_;
}
}
}
}
else
{
lean_object* v_a_4367_; lean_object* v___x_4369_; uint8_t v_isShared_4370_; uint8_t v_isSharedCheck_4374_; 
lean_dec(v_numNested_4309_);
lean_dec(v_all_4308_);
lean_dec(v_numParams_4307_);
lean_dec(v_indName_4062_);
v_a_4367_ = lean_ctor_get(v___x_4311_, 0);
v_isSharedCheck_4374_ = !lean_is_exclusive(v___x_4311_);
if (v_isSharedCheck_4374_ == 0)
{
v___x_4369_ = v___x_4311_;
v_isShared_4370_ = v_isSharedCheck_4374_;
goto v_resetjp_4368_;
}
else
{
lean_inc(v_a_4367_);
lean_dec(v___x_4311_);
v___x_4369_ = lean_box(0);
v_isShared_4370_ = v_isSharedCheck_4374_;
goto v_resetjp_4368_;
}
v_resetjp_4368_:
{
lean_object* v___x_4372_; 
if (v_isShared_4370_ == 0)
{
v___x_4372_ = v___x_4369_;
goto v_reusejp_4371_;
}
else
{
lean_object* v_reuseFailAlloc_4373_; 
v_reuseFailAlloc_4373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4373_, 0, v_a_4367_);
v___x_4372_ = v_reuseFailAlloc_4373_;
goto v_reusejp_4371_;
}
v_reusejp_4371_:
{
return v___x_4372_;
}
}
}
}
}
else
{
lean_object* v___x_4375_; lean_object* v___x_4377_; 
lean_dec(v_a_4296_);
lean_dec(v_indName_4062_);
v___x_4375_ = lean_box(0);
if (v_isShared_4299_ == 0)
{
lean_ctor_set(v___x_4298_, 0, v___x_4375_);
v___x_4377_ = v___x_4298_;
goto v_reusejp_4376_;
}
else
{
lean_object* v_reuseFailAlloc_4378_; 
v_reuseFailAlloc_4378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4378_, 0, v___x_4375_);
v___x_4377_ = v_reuseFailAlloc_4378_;
goto v_reusejp_4376_;
}
v_reusejp_4376_:
{
return v___x_4377_;
}
}
}
}
else
{
lean_object* v_a_4380_; lean_object* v___x_4382_; uint8_t v_isShared_4383_; uint8_t v_isSharedCheck_4387_; 
lean_dec(v_indName_4062_);
v_a_4380_ = lean_ctor_get(v___x_4295_, 0);
v_isSharedCheck_4387_ = !lean_is_exclusive(v___x_4295_);
if (v_isSharedCheck_4387_ == 0)
{
v___x_4382_ = v___x_4295_;
v_isShared_4383_ = v_isSharedCheck_4387_;
goto v_resetjp_4381_;
}
else
{
lean_inc(v_a_4380_);
lean_dec(v___x_4295_);
v___x_4382_ = lean_box(0);
v_isShared_4383_ = v_isSharedCheck_4387_;
goto v_resetjp_4381_;
}
v_resetjp_4381_:
{
lean_object* v___x_4385_; 
if (v_isShared_4383_ == 0)
{
v___x_4385_ = v___x_4382_;
goto v_reusejp_4384_;
}
else
{
lean_object* v_reuseFailAlloc_4386_; 
v_reuseFailAlloc_4386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4386_, 0, v_a_4380_);
v___x_4385_ = v_reuseFailAlloc_4386_;
goto v_reusejp_4384_;
}
v_reusejp_4384_:
{
return v___x_4385_;
}
}
}
}
else
{
goto v___jp_4218_;
}
}
else
{
goto v___jp_4218_;
}
v___jp_4171_:
{
lean_object* v___x_4175_; double v___x_4176_; double v___x_4177_; double v___x_4178_; double v___x_4179_; double v___x_4180_; lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; 
v___x_4175_ = lean_io_mono_nanos_now();
v___x_4176_ = lean_float_of_nat(v___y_4172_);
lean_dec(v___y_4172_);
v___x_4177_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4178_ = lean_float_div(v___x_4176_, v___x_4177_);
v___x_4179_ = lean_float_of_nat(v___x_4175_);
lean_dec(v___x_4175_);
v___x_4180_ = lean_float_div(v___x_4179_, v___x_4177_);
v___x_4181_ = lean_box_float(v___x_4178_);
v___x_4182_ = lean_box_float(v___x_4180_);
v___x_4183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4183_, 0, v___x_4181_);
lean_ctor_set(v___x_4183_, 1, v___x_4182_);
v___x_4184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4184_, 0, v_a_4174_);
lean_ctor_set(v___x_4184_, 1, v___x_4183_);
v___x_4185_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(v___x_4167_, v_hasTrace_4071_, v___x_4168_, v_options_4069_, v___x_4170_, v___y_4173_, v___f_4166_, v___x_4184_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
return v___x_4185_;
}
v___jp_4186_:
{
lean_object* v___x_4190_; 
v___x_4190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4190_, 0, v_a_4189_);
v___y_4172_ = v___y_4187_;
v___y_4173_ = v___y_4188_;
v_a_4174_ = v___x_4190_;
goto v___jp_4171_;
}
v___jp_4191_:
{
lean_object* v___x_4195_; 
v___x_4195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4195_, 0, v_a_4194_);
v___y_4172_ = v___y_4192_;
v___y_4173_ = v___y_4193_;
v_a_4174_ = v___x_4195_;
goto v___jp_4171_;
}
v___jp_4196_:
{
lean_object* v___x_4200_; double v___x_4201_; double v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; 
v___x_4200_ = lean_io_get_num_heartbeats();
v___x_4201_ = lean_float_of_nat(v___y_4197_);
lean_dec(v___y_4197_);
v___x_4202_ = lean_float_of_nat(v___x_4200_);
lean_dec(v___x_4200_);
v___x_4203_ = lean_box_float(v___x_4201_);
v___x_4204_ = lean_box_float(v___x_4202_);
v___x_4205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4205_, 0, v___x_4203_);
lean_ctor_set(v___x_4205_, 1, v___x_4204_);
v___x_4206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4206_, 0, v_a_4199_);
lean_ctor_set(v___x_4206_, 1, v___x_4205_);
v___x_4207_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkBelow_spec__4(v___x_4167_, v_hasTrace_4071_, v___x_4168_, v_options_4069_, v___x_4170_, v___y_4198_, v___f_4166_, v___x_4206_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
return v___x_4207_;
}
v___jp_4208_:
{
lean_object* v___x_4212_; 
v___x_4212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4212_, 0, v_a_4211_);
v___y_4197_ = v___y_4209_;
v___y_4198_ = v___y_4210_;
v_a_4199_ = v___x_4212_;
goto v___jp_4196_;
}
v___jp_4213_:
{
lean_object* v___x_4217_; 
v___x_4217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4217_, 0, v_a_4216_);
v___y_4197_ = v___y_4214_;
v___y_4198_ = v___y_4215_;
v_a_4199_ = v___x_4217_;
goto v___jp_4196_;
}
v___jp_4218_:
{
lean_object* v___x_4219_; lean_object* v_a_4220_; lean_object* v___x_4221_; uint8_t v___x_4222_; 
v___x_4219_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkBelow_spec__2___redArg(v_a_4066_);
v_a_4220_ = lean_ctor_get(v___x_4219_, 0);
lean_inc(v_a_4220_);
lean_dec_ref(v___x_4219_);
v___x_4221_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4222_ = l_Lean_Option_get___at___00Lean_mkBelow_spec__3(v_options_4069_, v___x_4221_);
if (v___x_4222_ == 0)
{
lean_object* v___x_4223_; lean_object* v___x_4224_; 
v___x_4223_ = lean_io_mono_nanos_now();
lean_inc(v_indName_4062_);
v___x_4224_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4224_) == 0)
{
lean_object* v_a_4225_; 
v_a_4225_ = lean_ctor_get(v___x_4224_, 0);
lean_inc(v_a_4225_);
lean_dec_ref_known(v___x_4224_, 1);
if (lean_obj_tag(v_a_4225_) == 5)
{
lean_object* v_val_4226_; uint8_t v_isRec_4227_; 
v_val_4226_ = lean_ctor_get(v_a_4225_, 0);
lean_inc_ref(v_val_4226_);
lean_dec_ref_known(v_a_4225_, 1);
v_isRec_4227_ = lean_ctor_get_uint8(v_val_4226_, sizeof(void*)*6);
if (v_isRec_4227_ == 0)
{
lean_object* v___x_4228_; 
lean_dec_ref(v_val_4226_);
lean_dec(v_indName_4062_);
v___x_4228_ = lean_box(0);
v___y_4187_ = v___x_4223_;
v___y_4188_ = v_a_4220_;
v_a_4189_ = v___x_4228_;
goto v___jp_4186_;
}
else
{
lean_object* v_toConstantVal_4229_; lean_object* v_numParams_4230_; lean_object* v_all_4231_; lean_object* v_numNested_4232_; lean_object* v_type_4233_; lean_object* v___x_4234_; 
v_toConstantVal_4229_ = lean_ctor_get(v_val_4226_, 0);
lean_inc_ref(v_toConstantVal_4229_);
v_numParams_4230_ = lean_ctor_get(v_val_4226_, 1);
lean_inc(v_numParams_4230_);
v_all_4231_ = lean_ctor_get(v_val_4226_, 3);
lean_inc(v_all_4231_);
v_numNested_4232_ = lean_ctor_get(v_val_4226_, 5);
lean_inc(v_numNested_4232_);
lean_dec_ref(v_val_4226_);
v_type_4233_ = lean_ctor_get(v_toConstantVal_4229_, 2);
lean_inc_ref(v_type_4233_);
lean_dec_ref(v_toConstantVal_4229_);
v___x_4234_ = l_Lean_Meta_isPropFormerType(v_type_4233_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4234_) == 0)
{
lean_object* v_a_4235_; uint8_t v___x_4236_; 
v_a_4235_ = lean_ctor_get(v___x_4234_, 0);
lean_inc(v_a_4235_);
lean_dec_ref_known(v___x_4234_, 1);
v___x_4236_ = lean_unbox(v_a_4235_);
lean_dec(v_a_4235_);
if (v___x_4236_ == 0)
{
lean_object* v___x_4237_; 
lean_inc(v_indName_4062_);
v___x_4237_ = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4237_) == 0)
{
lean_object* v_a_4238_; uint8_t v___x_4239_; 
v_a_4238_ = lean_ctor_get(v___x_4237_, 0);
lean_inc(v_a_4238_);
lean_dec_ref_known(v___x_4237_, 1);
v___x_4239_ = lean_unbox(v_a_4238_);
lean_dec(v_a_4238_);
if (v___x_4239_ == 0)
{
lean_object* v___x_4240_; 
lean_dec(v_numNested_4232_);
lean_dec(v_all_4231_);
lean_dec(v_numParams_4230_);
lean_dec(v_indName_4062_);
v___x_4240_ = lean_box(0);
v___y_4187_ = v___x_4223_;
v___y_4188_ = v_a_4220_;
v_a_4189_ = v___x_4240_;
goto v___jp_4186_;
}
else
{
lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; 
lean_inc_n(v_indName_4062_, 2);
v___x_4241_ = l_Lean_mkRecName(v_indName_4062_);
v___x_4242_ = l_Lean_mkBRecOnName(v_indName_4062_);
lean_inc(v_all_4231_);
v___x_4243_ = lean_array_mk(v_all_4231_);
lean_inc(v___x_4242_);
lean_inc_ref(v___x_4243_);
lean_inc(v_numParams_4230_);
lean_inc(v___x_4241_);
v___x_4244_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v___x_4241_, v_numParams_4230_, v___x_4243_, v___x_4242_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4244_) == 0)
{
lean_object* v___x_4245_; lean_object* v___x_4246_; uint8_t v___x_4247_; 
lean_dec_ref_known(v___x_4244_, 1);
v___x_4245_ = lean_unsigned_to_nat(0u);
v___x_4246_ = l_List_get_x21Internal___redArg(v___x_4072_, v_all_4231_, v___x_4245_);
lean_dec(v_all_4231_);
v___x_4247_ = lean_name_eq(v___x_4246_, v_indName_4062_);
lean_dec(v_indName_4062_);
lean_dec(v___x_4246_);
if (v___x_4247_ == 0)
{
lean_object* v___x_4248_; 
lean_dec_ref(v___x_4243_);
lean_dec(v___x_4242_);
lean_dec(v___x_4241_);
lean_dec(v_numNested_4232_);
lean_dec(v_numParams_4230_);
v___x_4248_ = lean_box(0);
v___y_4187_ = v___x_4223_;
v___y_4188_ = v_a_4220_;
v_a_4189_ = v___x_4248_;
goto v___jp_4186_;
}
else
{
lean_object* v___x_4249_; lean_object* v___x_4250_; 
v___x_4249_ = lean_box(0);
v___x_4250_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_numNested_4232_, v___x_4241_, v___x_4242_, v_numParams_4230_, v___x_4243_, v___x_4245_, v___x_4249_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
lean_dec(v_numNested_4232_);
if (lean_ptr_tag(v___x_4250_) == 0)
{
lean_dec_ref_known(v___x_4250_, 1);
v___y_4187_ = v___x_4223_;
v___y_4188_ = v_a_4220_;
v_a_4189_ = v___x_4249_;
goto v___jp_4186_;
}
else
{
lean_object* v_a_4251_; 
v_a_4251_ = lean_ctor_get(v___x_4250_, 0);
lean_inc(v_a_4251_);
lean_dec_ref_known(v___x_4250_, 1);
v___y_4192_ = v___x_4223_;
v___y_4193_ = v_a_4220_;
v_a_4194_ = v_a_4251_;
goto v___jp_4191_;
}
}
}
else
{
lean_object* v_a_4252_; 
lean_dec_ref(v___x_4243_);
lean_dec(v___x_4242_);
lean_dec(v___x_4241_);
lean_dec(v_numNested_4232_);
lean_dec(v_all_4231_);
lean_dec(v_numParams_4230_);
lean_dec(v_indName_4062_);
v_a_4252_ = lean_ctor_get(v___x_4244_, 0);
lean_inc(v_a_4252_);
lean_dec_ref_known(v___x_4244_, 1);
v___y_4192_ = v___x_4223_;
v___y_4193_ = v_a_4220_;
v_a_4194_ = v_a_4252_;
goto v___jp_4191_;
}
}
}
else
{
lean_object* v_a_4253_; 
lean_dec(v_numNested_4232_);
lean_dec(v_all_4231_);
lean_dec(v_numParams_4230_);
lean_dec(v_indName_4062_);
v_a_4253_ = lean_ctor_get(v___x_4237_, 0);
lean_inc(v_a_4253_);
lean_dec_ref_known(v___x_4237_, 1);
v___y_4192_ = v___x_4223_;
v___y_4193_ = v_a_4220_;
v_a_4194_ = v_a_4253_;
goto v___jp_4191_;
}
}
else
{
lean_object* v___x_4254_; 
lean_dec(v_numNested_4232_);
lean_dec(v_all_4231_);
lean_dec(v_numParams_4230_);
lean_dec(v_indName_4062_);
v___x_4254_ = lean_box(0);
v___y_4187_ = v___x_4223_;
v___y_4188_ = v_a_4220_;
v_a_4189_ = v___x_4254_;
goto v___jp_4186_;
}
}
else
{
lean_object* v_a_4255_; 
lean_dec(v_numNested_4232_);
lean_dec(v_all_4231_);
lean_dec(v_numParams_4230_);
lean_dec(v_indName_4062_);
v_a_4255_ = lean_ctor_get(v___x_4234_, 0);
lean_inc(v_a_4255_);
lean_dec_ref_known(v___x_4234_, 1);
v___y_4192_ = v___x_4223_;
v___y_4193_ = v_a_4220_;
v_a_4194_ = v_a_4255_;
goto v___jp_4191_;
}
}
}
else
{
lean_object* v___x_4256_; 
lean_dec(v_a_4225_);
lean_dec(v_indName_4062_);
v___x_4256_ = lean_box(0);
v___y_4187_ = v___x_4223_;
v___y_4188_ = v_a_4220_;
v_a_4189_ = v___x_4256_;
goto v___jp_4186_;
}
}
else
{
lean_object* v_a_4257_; 
lean_dec(v_indName_4062_);
v_a_4257_ = lean_ctor_get(v___x_4224_, 0);
lean_inc(v_a_4257_);
lean_dec_ref_known(v___x_4224_, 1);
v___y_4192_ = v___x_4223_;
v___y_4193_ = v_a_4220_;
v_a_4194_ = v_a_4257_;
goto v___jp_4191_;
}
}
else
{
lean_object* v___x_4258_; lean_object* v___x_4259_; 
v___x_4258_ = lean_io_get_num_heartbeats();
lean_inc(v_indName_4062_);
v___x_4259_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBelowFromRec_spec__0(v_indName_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4259_) == 0)
{
lean_object* v_a_4260_; 
v_a_4260_ = lean_ctor_get(v___x_4259_, 0);
lean_inc(v_a_4260_);
lean_dec_ref_known(v___x_4259_, 1);
if (lean_obj_tag(v_a_4260_) == 5)
{
lean_object* v_val_4261_; uint8_t v_isRec_4262_; 
v_val_4261_ = lean_ctor_get(v_a_4260_, 0);
lean_inc_ref(v_val_4261_);
lean_dec_ref_known(v_a_4260_, 1);
v_isRec_4262_ = lean_ctor_get_uint8(v_val_4261_, sizeof(void*)*6);
if (v_isRec_4262_ == 0)
{
lean_object* v___x_4263_; 
lean_dec_ref(v_val_4261_);
lean_dec(v_indName_4062_);
v___x_4263_ = lean_box(0);
v___y_4209_ = v___x_4258_;
v___y_4210_ = v_a_4220_;
v_a_4211_ = v___x_4263_;
goto v___jp_4208_;
}
else
{
lean_object* v_toConstantVal_4264_; lean_object* v_numParams_4265_; lean_object* v_all_4266_; lean_object* v_numNested_4267_; lean_object* v_type_4268_; lean_object* v___x_4269_; 
v_toConstantVal_4264_ = lean_ctor_get(v_val_4261_, 0);
lean_inc_ref(v_toConstantVal_4264_);
v_numParams_4265_ = lean_ctor_get(v_val_4261_, 1);
lean_inc(v_numParams_4265_);
v_all_4266_ = lean_ctor_get(v_val_4261_, 3);
lean_inc(v_all_4266_);
v_numNested_4267_ = lean_ctor_get(v_val_4261_, 5);
lean_inc(v_numNested_4267_);
lean_dec_ref(v_val_4261_);
v_type_4268_ = lean_ctor_get(v_toConstantVal_4264_, 2);
lean_inc_ref(v_type_4268_);
lean_dec_ref(v_toConstantVal_4264_);
v___x_4269_ = l_Lean_Meta_isPropFormerType(v_type_4268_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4269_) == 0)
{
lean_object* v_a_4270_; uint8_t v___x_4271_; 
v_a_4270_ = lean_ctor_get(v___x_4269_, 0);
lean_inc(v_a_4270_);
lean_dec_ref_known(v___x_4269_, 1);
v___x_4271_ = lean_unbox(v_a_4270_);
lean_dec(v_a_4270_);
if (v___x_4271_ == 0)
{
lean_object* v___x_4272_; 
lean_inc(v_indName_4062_);
v___x_4272_ = l_Lean_isLargeEliminating___at___00Lean_mkBelow_spec__0(v_indName_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4272_) == 0)
{
lean_object* v_a_4273_; uint8_t v___x_4274_; 
v_a_4273_ = lean_ctor_get(v___x_4272_, 0);
lean_inc(v_a_4273_);
lean_dec_ref_known(v___x_4272_, 1);
v___x_4274_ = lean_unbox(v_a_4273_);
lean_dec(v_a_4273_);
if (v___x_4274_ == 0)
{
lean_object* v___x_4275_; 
lean_dec(v_numNested_4267_);
lean_dec(v_all_4266_);
lean_dec(v_numParams_4265_);
lean_dec(v_indName_4062_);
v___x_4275_ = lean_box(0);
v___y_4209_ = v___x_4258_;
v___y_4210_ = v_a_4220_;
v_a_4211_ = v___x_4275_;
goto v___jp_4208_;
}
else
{
lean_object* v___x_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; 
lean_inc_n(v_indName_4062_, 2);
v___x_4276_ = l_Lean_mkRecName(v_indName_4062_);
v___x_4277_ = l_Lean_mkBRecOnName(v_indName_4062_);
lean_inc(v_all_4266_);
v___x_4278_ = lean_array_mk(v_all_4266_);
lean_inc(v___x_4277_);
lean_inc_ref(v___x_4278_);
lean_inc(v_numParams_4265_);
lean_inc(v___x_4276_);
v___x_4279_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_mkBRecOnFromRec(v___x_4276_, v_numParams_4265_, v___x_4278_, v___x_4277_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
if (lean_ptr_tag(v___x_4279_) == 0)
{
lean_object* v___x_4280_; lean_object* v___x_4281_; uint8_t v___x_4282_; 
lean_dec_ref_known(v___x_4279_, 1);
v___x_4280_ = lean_unsigned_to_nat(0u);
v___x_4281_ = l_List_get_x21Internal___redArg(v___x_4072_, v_all_4266_, v___x_4280_);
lean_dec(v_all_4266_);
v___x_4282_ = lean_name_eq(v___x_4281_, v_indName_4062_);
lean_dec(v_indName_4062_);
lean_dec(v___x_4281_);
if (v___x_4282_ == 0)
{
lean_object* v___x_4283_; 
lean_dec_ref(v___x_4278_);
lean_dec(v___x_4277_);
lean_dec(v___x_4276_);
lean_dec(v_numNested_4267_);
lean_dec(v_numParams_4265_);
v___x_4283_ = lean_box(0);
v___y_4209_ = v___x_4258_;
v___y_4210_ = v_a_4220_;
v_a_4211_ = v___x_4283_;
goto v___jp_4208_;
}
else
{
lean_object* v___x_4284_; lean_object* v___x_4285_; 
v___x_4284_ = lean_box(0);
v___x_4285_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_numNested_4267_, v___x_4276_, v___x_4277_, v_numParams_4265_, v___x_4278_, v___x_4280_, v___x_4284_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
lean_dec(v_numNested_4267_);
if (lean_ptr_tag(v___x_4285_) == 0)
{
lean_dec_ref_known(v___x_4285_, 1);
v___y_4209_ = v___x_4258_;
v___y_4210_ = v_a_4220_;
v_a_4211_ = v___x_4284_;
goto v___jp_4208_;
}
else
{
lean_object* v_a_4286_; 
v_a_4286_ = lean_ctor_get(v___x_4285_, 0);
lean_inc(v_a_4286_);
lean_dec_ref_known(v___x_4285_, 1);
v___y_4214_ = v___x_4258_;
v___y_4215_ = v_a_4220_;
v_a_4216_ = v_a_4286_;
goto v___jp_4213_;
}
}
}
else
{
lean_object* v_a_4287_; 
lean_dec_ref(v___x_4278_);
lean_dec(v___x_4277_);
lean_dec(v___x_4276_);
lean_dec(v_numNested_4267_);
lean_dec(v_all_4266_);
lean_dec(v_numParams_4265_);
lean_dec(v_indName_4062_);
v_a_4287_ = lean_ctor_get(v___x_4279_, 0);
lean_inc(v_a_4287_);
lean_dec_ref_known(v___x_4279_, 1);
v___y_4214_ = v___x_4258_;
v___y_4215_ = v_a_4220_;
v_a_4216_ = v_a_4287_;
goto v___jp_4213_;
}
}
}
else
{
lean_object* v_a_4288_; 
lean_dec(v_numNested_4267_);
lean_dec(v_all_4266_);
lean_dec(v_numParams_4265_);
lean_dec(v_indName_4062_);
v_a_4288_ = lean_ctor_get(v___x_4272_, 0);
lean_inc(v_a_4288_);
lean_dec_ref_known(v___x_4272_, 1);
v___y_4214_ = v___x_4258_;
v___y_4215_ = v_a_4220_;
v_a_4216_ = v_a_4288_;
goto v___jp_4213_;
}
}
else
{
lean_object* v___x_4289_; 
lean_dec(v_numNested_4267_);
lean_dec(v_all_4266_);
lean_dec(v_numParams_4265_);
lean_dec(v_indName_4062_);
v___x_4289_ = lean_box(0);
v___y_4209_ = v___x_4258_;
v___y_4210_ = v_a_4220_;
v_a_4211_ = v___x_4289_;
goto v___jp_4208_;
}
}
else
{
lean_object* v_a_4290_; 
lean_dec(v_numNested_4267_);
lean_dec(v_all_4266_);
lean_dec(v_numParams_4265_);
lean_dec(v_indName_4062_);
v_a_4290_ = lean_ctor_get(v___x_4269_, 0);
lean_inc(v_a_4290_);
lean_dec_ref_known(v___x_4269_, 1);
v___y_4214_ = v___x_4258_;
v___y_4215_ = v_a_4220_;
v_a_4216_ = v_a_4290_;
goto v___jp_4213_;
}
}
}
else
{
lean_object* v___x_4291_; 
lean_dec(v_a_4260_);
lean_dec(v_indName_4062_);
v___x_4291_ = lean_box(0);
v___y_4209_ = v___x_4258_;
v___y_4210_ = v_a_4220_;
v_a_4211_ = v___x_4291_;
goto v___jp_4208_;
}
}
else
{
lean_object* v_a_4292_; 
lean_dec(v_indName_4062_);
v_a_4292_ = lean_ctor_get(v___x_4259_, 0);
lean_inc(v_a_4292_);
lean_dec_ref_known(v___x_4259_, 1);
v___y_4214_ = v___x_4258_;
v___y_4215_ = v_a_4220_;
v_a_4216_ = v_a_4292_;
goto v___jp_4213_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkBRecOn___boxed(lean_object* v_indName_4388_, lean_object* v_a_4389_, lean_object* v_a_4390_, lean_object* v_a_4391_, lean_object* v_a_4392_, lean_object* v_a_4393_){
_start:
{
lean_object* v_res_4394_; 
v_res_4394_ = l_Lean_mkBRecOn(v_indName_4388_, v_a_4389_, v_a_4390_, v_a_4391_, v_a_4392_);
lean_dec(v_a_4392_);
lean_dec_ref(v_a_4391_);
lean_dec(v_a_4390_);
lean_dec_ref(v_a_4389_);
return v_res_4394_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0(lean_object* v_upperBound_4395_, lean_object* v___x_4396_, lean_object* v___x_4397_, lean_object* v___x_4398_, lean_object* v___x_4399_, lean_object* v_inst_4400_, lean_object* v_R_4401_, lean_object* v_a_4402_, lean_object* v_b_4403_, lean_object* v_c_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_){
_start:
{
lean_object* v___x_4410_; 
v___x_4410_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___redArg(v_upperBound_4395_, v___x_4396_, v___x_4397_, v___x_4398_, v___x_4399_, v_a_4402_, v_b_4403_, v___y_4405_, v___y_4406_, v___y_4407_, v___y_4408_);
return v___x_4410_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0___boxed(lean_object* v_upperBound_4411_, lean_object* v___x_4412_, lean_object* v___x_4413_, lean_object* v___x_4414_, lean_object* v___x_4415_, lean_object* v_inst_4416_, lean_object* v_R_4417_, lean_object* v_a_4418_, lean_object* v_b_4419_, lean_object* v_c_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_){
_start:
{
lean_object* v_res_4426_; 
v_res_4426_ = l_WellFounded_opaqueFix_u2083___at___00Lean_mkBRecOn_spec__0(v_upperBound_4411_, v___x_4412_, v___x_4413_, v___x_4414_, v___x_4415_, v_inst_4416_, v_R_4417_, v_a_4418_, v_b_4419_, v_c_4420_, v___y_4421_, v___y_4422_, v___y_4423_, v___y_4424_);
lean_dec(v___y_4424_);
lean_dec_ref(v___y_4423_);
lean_dec(v___y_4422_);
lean_dec_ref(v___y_4421_);
lean_dec(v_upperBound_4411_);
return v_res_4426_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4472_; lean_object* v___x_4473_; lean_object* v___x_4474_; 
v___x_4472_ = lean_unsigned_to_nat(2304625798u);
v___x_4473_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_));
v___x_4474_ = l_Lean_Name_num___override(v___x_4473_, v___x_4472_);
return v___x_4474_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4476_; lean_object* v___x_4477_; lean_object* v___x_4478_; 
v___x_4476_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_));
v___x_4477_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_);
v___x_4478_ = l_Lean_Name_str___override(v___x_4477_, v___x_4476_);
return v___x_4478_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4480_; lean_object* v___x_4481_; lean_object* v___x_4482_; 
v___x_4480_ = ((lean_object*)(l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_));
v___x_4481_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_);
v___x_4482_ = l_Lean_Name_str___override(v___x_4481_, v___x_4480_);
return v___x_4482_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4483_; lean_object* v___x_4484_; lean_object* v___x_4485_; 
v___x_4483_ = lean_unsigned_to_nat(2u);
v___x_4484_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_);
v___x_4485_ = l_Lean_Name_num___override(v___x_4484_, v___x_4483_);
return v___x_4485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4487_; uint8_t v___x_4488_; lean_object* v___x_4489_; lean_object* v___x_4490_; 
v___x_4487_ = ((lean_object*)(l_Lean_mkBRecOn___closed__1));
v___x_4488_ = 0;
v___x_4489_ = lean_obj_once(&l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_);
v___x_4490_ = l_Lean_registerTraceClass(v___x_4487_, v___x_4488_, v___x_4489_);
return v___x_4490_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2____boxed(lean_object* v_a_4491_){
_start:
{
lean_object* v_res_4492_; 
v_res_4492_ = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_();
return v_res_4492_;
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
res = l___private_Lean_Meta_Constructions_BRecOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_BRecOn_2304625798____hygCtx___hyg_2_();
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
