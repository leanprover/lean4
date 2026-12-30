// Lean compiler output
// Module: Lean.Meta.Injective
// Imports: public import Lean.Meta.Basic import Lean.Meta.Tactic.Refl import Lean.Meta.Tactic.Assumption import Lean.Meta.SameCtorUtils import Init.Omega import Lean.Meta.Tactic.Subst import Lean.Meta.Tactic.Simp.Attr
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
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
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
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Expr_updateAppN(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_IO_CancelToken_isSet(lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Meta_mkAndIntroN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_mkNoConfusion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_simpExtension;
struct lean_results_1 l_Lean_Meta_addSimpTheorem(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 l_Lean_Meta_introSubstEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_applyN(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_occursOrInType(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isArrow(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
struct lean_results_1 l_Lean_mkArrowN(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
struct lean_results_1 l_Lean_MVarId_intros(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_splitAndCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_assumptionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_realizeConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerReservedNameAction(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerReservedNamePredicate(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
struct lean_results_1 l_Lean_Meta_isInductivePredicate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__1_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__2;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_elimOptParam___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "optParam"};
static const lean_object* l_Lean_Meta_elimOptParam___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_elimOptParam___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_elimOptParam___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_elimOptParam___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(140, 160, 223, 165, 16, 51, 54, 209)}};
static const lean_object* l_Lean_Meta_elimOptParam___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_elimOptParam___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_elimOptParam___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_elimOptParam___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_elimOptParam___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimOptParam___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimOptParam___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_elimOptParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_elimOptParam___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_elimOptParam___closed__0 = (const lean_object*)&l_Lean_Meta_elimOptParam___closed__0_value;
static const lean_closure_object l_Lean_Meta_elimOptParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_elimOptParam___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_elimOptParam___closed__1 = (const lean_object*)&l_Lean_Meta_elimOptParam___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimOptParam(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "failed to prove injectivity theorem for constructor `"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "`, use 'set_option genInjectivity false' to disable the generation"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__2 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkInjectiveTheoremNameFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inj"};
static const lean_object* l_Lean_Meta_mkInjectiveTheoremNameFor___closed__0 = (const lean_object*)&l_Lean_Meta_mkInjectiveTheoremNameFor___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkInjectiveTheoremNameFor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkInjectiveTheoremNameFor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(38, 11, 58, 56, 192, 58, 162, 195)}};
static const lean_object* l_Lean_Meta_mkInjectiveTheoremNameFor___closed__1 = (const lean_object*)&l_Lean_Meta_mkInjectiveTheoremNameFor___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheoremNameFor(lean_object*);
static const lean_string_object l_Lean_Meta_mkInjectiveEqTheoremNameFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "injEq"};
static const lean_object* l_Lean_Meta_mkInjectiveEqTheoremNameFor___closed__0 = (const lean_object*)&l_Lean_Meta_mkInjectiveEqTheoremNameFor___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkInjectiveEqTheoremNameFor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkInjectiveEqTheoremNameFor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(139, 235, 155, 31, 77, 126, 235, 172)}};
static const lean_object* l_Lean_Meta_mkInjectiveEqTheoremNameFor___closed__1 = (const lean_object*)&l_Lean_Meta_mkInjectiveEqTheoremNameFor___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveEqTheoremNameFor(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__3 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "type: "};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "generating `"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__2 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "injective"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__1 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__1_value),LEAN_SCALAR_PTR_LITERAL(39, 126, 11, 127, 131, 182, 22, 10)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "injEq_helper"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(167, 111, 180, 146, 132, 58, 155, 57)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "propIntro"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(189, 136, 38, 165, 207, 169, 133, 34)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unexpected constructor type for `"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "genInjectivity"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(56, 68, 112, 222, 169, 79, 62, 37)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 169, .m_capacity = 169, .m_length = 168, .m_data = "generate injectivity theorems for inductive datatype constructors. Temporarily (for bootstrapping reasons) also controls the generation of the\n    `ctorIdx` definition."};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(53, 17, 232, 138, 187, 170, 36, 13)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_genInjectivity;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkInjectiveTheorems___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__2 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__3 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__4 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__2 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__2_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__3 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__3_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__4 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__4_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkInjectiveTheorems___lam__1(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__25 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__25_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_mkInjectiveTheorems___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkInjectiveTheorems___closed__0;
static lean_once_cell_t l_Lean_Meta_mkInjectiveTheorems___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkInjectiveTheorems___closed__1;
static const lean_array_object l_Lean_Meta_mkInjectiveTheorems___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_mkInjectiveTheorems___closed__2 = (const lean_object*)&l_Lean_Meta_mkInjectiveTheorems___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkInjectiveTheorems(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Injective"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(55, 101, 109, 194, 24, 99, 201, 78)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(74, 76, 255, 124, 31, 108, 47, 16)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 106, 16, 37, 3, 60, 11, 157)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 239, 173, 245, 77, 160, 209, 24)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(98, 239, 175, 71, 176, 92, 247, 26)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(235, 126, 32, 109, 177, 184, 17, 126)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 151, 10, 103, 183, 199, 62, 165)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 157, 244, 230, 219, 101, 50, 39)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(67, 105, 167, 47, 98, 73, 248, 220)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_getCtorAppIndices_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0_value)}};
static const lean_object* l_Lean_Meta_getCtorAppIndices_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_getCtorAppIndices_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getCtorAppIndices_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getCtorAppIndices_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "failed to generate heterogeneous injectivity theorem for `"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "noConfusion"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hinj"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkHInjectiveTheoremNameFor(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__1));
v___x_6_ = l_Lean_mkConst(v___x_5_, v___x_4_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg(lean_object* v_a_7_, lean_object* v_b_8_){
_start:
{
lean_object* v_array_9_; lean_object* v_start_10_; lean_object* v_stop_11_; lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_25_; 
v_array_9_ = lean_ctor_get(v_a_7_, 0);
v_start_10_ = lean_ctor_get(v_a_7_, 1);
v_stop_11_ = lean_ctor_get(v_a_7_, 2);
v_isSharedCheck_25_ = !lean_is_exclusive(v_a_7_);
if (v_isSharedCheck_25_ == 0)
{
v___x_13_ = v_a_7_;
v_isShared_14_ = v_isSharedCheck_25_;
goto v_resetjp_12_;
}
else
{
lean_inc(v_stop_11_);
lean_inc(v_start_10_);
lean_inc(v_array_9_);
lean_dec(v_a_7_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_25_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
uint8_t v___x_15_; 
v___x_15_ = lean_nat_dec_lt(v_start_10_, v_stop_11_);
if (v___x_15_ == 0)
{
lean_del_object(v___x_13_);
lean_dec(v_stop_11_);
lean_dec(v_start_10_);
lean_dec_ref(v_array_9_);
return v_b_8_;
}
else
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_19_; 
v___x_16_ = lean_unsigned_to_nat(1u);
v___x_17_ = lean_nat_add(v_start_10_, v___x_16_);
lean_inc_ref(v_array_9_);
if (v_isShared_14_ == 0)
{
lean_ctor_set(v___x_13_, 1, v___x_17_);
v___x_19_ = v___x_13_;
goto v_reusejp_18_;
}
else
{
lean_object* v_reuseFailAlloc_24_; 
v_reuseFailAlloc_24_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_24_, 0, v_array_9_);
lean_ctor_set(v_reuseFailAlloc_24_, 1, v___x_17_);
lean_ctor_set(v_reuseFailAlloc_24_, 2, v_stop_11_);
v___x_19_ = v_reuseFailAlloc_24_;
goto v_reusejp_18_;
}
v_reusejp_18_:
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_20_ = lean_array_fget(v_array_9_, v_start_10_);
lean_dec(v_start_10_);
lean_dec_ref(v_array_9_);
v___x_21_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__2);
v___x_22_ = l_Lean_mkAppB(v___x_21_, v___x_20_, v_b_8_);
v_a_7_ = v___x_19_;
v_b_8_ = v___x_22_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f(lean_object* v_args_26_){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; uint8_t v___x_29_; 
v___x_27_ = lean_array_get_size(v_args_26_);
v___x_28_ = lean_unsigned_to_nat(0u);
v___x_29_ = lean_nat_dec_eq(v___x_27_, v___x_28_);
if (v___x_29_ == 0)
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v_result_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_30_ = l_Lean_instInhabitedExpr;
v___x_31_ = lean_unsigned_to_nat(1u);
v___x_32_ = lean_nat_sub(v___x_27_, v___x_31_);
v_result_33_ = lean_array_get(v___x_30_, v_args_26_, v___x_32_);
lean_dec(v___x_32_);
v___x_34_ = l_Array_reverse___redArg(v_args_26_);
v___x_35_ = lean_array_get_size(v___x_34_);
v___x_36_ = l_Array_toSubarray___redArg(v___x_34_, v___x_31_, v___x_35_);
v___x_37_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg(v___x_36_, v_result_33_);
v___x_38_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_38_, 0, v___x_37_);
return v___x_38_;
}
else
{
lean_object* v___x_39_; 
lean_dec_ref(v_args_26_);
v___x_39_ = lean_box(0);
return v___x_39_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0(lean_object* v_inst_40_, lean_object* v_R_41_, lean_object* v_a_42_, lean_object* v_b_43_, lean_object* v_c_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg(v_a_42_, v_b_43_);
return v___x_45_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimOptParam___lam__0(lean_object* v_e_51_, lean_object* v___y_52_, lean_object* v___y_53_){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; uint8_t v___x_57_; 
v___x_55_ = ((lean_object*)(l_Lean_Meta_elimOptParam___lam__0___closed__1));
v___x_56_ = lean_unsigned_to_nat(2u);
v___x_57_ = l_Lean_Expr_isAppOfArity(v_e_51_, v___x_55_, v___x_56_);
if (v___x_57_ == 0)
{
lean_object* v___x_58_; uint8_t v_tag_59_; 
v___x_58_ = ((lean_object*)(l_Lean_Meta_elimOptParam___lam__0___closed__2));
v_tag_59_ = 0;
struct lean_results_1 _res = {v___x_58_, v_tag_59_};
return _res;
}
else
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; uint8_t v_tag_65_; 
v___x_60_ = l_Lean_Expr_getAppNumArgs(v_e_51_);
v___x_61_ = lean_unsigned_to_nat(1u);
v___x_62_ = lean_nat_sub(v___x_60_, v___x_61_);
lean_dec(v___x_60_);
v___x_63_ = l_Lean_Expr_getRevArg_x21(v_e_51_, v___x_62_);
v___x_64_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
v_tag_65_ = 0;
struct lean_results_1 _res = {v___x_64_, v_tag_65_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___lam__0___boxed(lean_object* v_e_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l_Lean_Meta_elimOptParam___lam__0(v_e_66_, v___y_67_, v___y_68_);
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
lean_dec_ref(v_e_66_);
return v_res_70_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimOptParam___lam__1(lean_object* v_e_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v___x_75_; uint8_t v_tag_76_; 
v___x_75_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_75_, 0, v_e_71_);
v_tag_76_ = 0;
struct lean_results_1 _res = {v___x_75_, v_tag_76_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___lam__1___boxed(lean_object* v_e_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
lean_object* v_res_81_; 
{
struct lean_results_1 _res = l_Lean_Meta_elimOptParam___lam__1(v_e_77_, v___y_78_, v___y_79_);
v_res_81_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_81_, 0, _res.v0);
}
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
return v_res_81_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___redArg(lean_object* v_a_82_, lean_object* v_x_83_){
_start:
{
if (!lean_is_scalar(v_x_83_))
{
lean_object* v_key_85_; lean_object* v_tail_86_; uint8_t v___x_87_; 
v_key_85_ = lean_ctor_get(v_x_83_, 0);
v_tail_86_ = lean_ctor_get(v_x_83_, 2);
v___x_87_ = l_Lean_ExprStructEq_beq(v_key_85_, v_a_82_);
if (v___x_87_ == 0)
{
v_x_83_ = v_tail_86_;
goto _start;
}
else
{
return v___x_87_;
}
}
else
{
uint8_t v___x_84_; 
v___x_84_ = 0;
return v___x_84_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object* v_a_89_, lean_object* v_x_90_){
_start:
{
uint8_t v_res_91_; lean_object* v_r_92_; 
v_res_91_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___redArg(v_a_89_, v_x_90_);
lean_dec(v_x_90_);
lean_dec_ref(v_a_89_);
v_r_92_ = lean_box(v_res_91_);
return v_r_92_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object* v_x_93_, lean_object* v_x_94_){
_start:
{
if (!lean_is_scalar(v_x_94_))
{
lean_object* v_key_95_; lean_object* v_value_96_; lean_object* v_tail_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_120_; 
v_key_95_ = lean_ctor_get(v_x_94_, 0);
v_value_96_ = lean_ctor_get(v_x_94_, 1);
v_tail_97_ = lean_ctor_get(v_x_94_, 2);
v_isSharedCheck_120_ = !lean_is_exclusive(v_x_94_);
if (v_isSharedCheck_120_ == 0)
{
v___x_99_ = v_x_94_;
v_isShared_100_ = v_isSharedCheck_120_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_tail_97_);
lean_inc(v_value_96_);
lean_inc(v_key_95_);
lean_dec(v_x_94_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_120_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
lean_object* v___x_101_; uint64_t v___x_102_; uint64_t v___x_103_; uint64_t v___x_104_; uint64_t v_fold_105_; uint64_t v___x_106_; uint64_t v___x_107_; uint64_t v___x_108_; size_t v___x_109_; size_t v___x_110_; size_t v___x_111_; size_t v___x_112_; size_t v___x_113_; lean_object* v___x_114_; lean_object* v___x_116_; 
v___x_101_ = lean_array_get_size(v_x_93_);
v___x_102_ = l_Lean_ExprStructEq_hash(v_key_95_);
v___x_103_ = 32ULL;
v___x_104_ = lean_uint64_shift_right(v___x_102_, v___x_103_);
v_fold_105_ = lean_uint64_xor(v___x_102_, v___x_104_);
v___x_106_ = 16ULL;
v___x_107_ = lean_uint64_shift_right(v_fold_105_, v___x_106_);
v___x_108_ = lean_uint64_xor(v_fold_105_, v___x_107_);
v___x_109_ = lean_uint64_to_usize(v___x_108_);
v___x_110_ = lean_usize_of_nat(v___x_101_);
v___x_111_ = ((size_t)1ULL);
v___x_112_ = lean_usize_sub(v___x_110_, v___x_111_);
v___x_113_ = lean_usize_land(v___x_109_, v___x_112_);
v___x_114_ = lean_array_uget_borrowed(v_x_93_, v___x_113_);
lean_inc(v___x_114_);
if (v_isShared_100_ == 0)
{
lean_ctor_set(v___x_99_, 2, v___x_114_);
v___x_116_ = v___x_99_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v_key_95_);
lean_ctor_set(v_reuseFailAlloc_119_, 1, v_value_96_);
lean_ctor_set(v_reuseFailAlloc_119_, 2, v___x_114_);
v___x_116_ = v_reuseFailAlloc_119_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
lean_object* v___x_117_; 
v___x_117_ = lean_array_uset(v_x_93_, v___x_113_, v___x_116_);
v_x_93_ = v___x_117_;
v_x_94_ = v_tail_97_;
goto _start;
}
}
}
else
{
return v_x_93_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object* v_i_121_, lean_object* v_source_122_, lean_object* v_target_123_){
_start:
{
lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_124_ = lean_array_get_size(v_source_122_);
v___x_125_ = lean_nat_dec_lt(v_i_121_, v___x_124_);
if (v___x_125_ == 0)
{
lean_dec_ref(v_source_122_);
lean_dec(v_i_121_);
return v_target_123_;
}
else
{
lean_object* v_xs_126_; lean_object* v_es_127_; lean_object* v___x_128_; lean_object* v_source_129_; lean_object* v_target_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v_xs_126_ = lean_ensure_exclusive_array(v_source_122_);
v_es_127_ = lean_array_fget_borrowed(v_xs_126_, v_i_121_);
v___x_128_ = lean_box(0);
v_source_129_ = lean_array_fset_exclusive_no_dec(v_xs_126_, v_i_121_, v___x_128_);
v_target_130_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_target_123_, v_es_127_);
v___x_131_ = lean_unsigned_to_nat(1u);
v___x_132_ = lean_nat_add(v_i_121_, v___x_131_);
lean_dec(v_i_121_);
v_i_121_ = v___x_132_;
v_source_122_ = v_source_129_;
v_target_123_ = v_target_130_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10___redArg(lean_object* v_data_134_){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v_nbuckets_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_135_ = lean_array_get_size(v_data_134_);
v___x_136_ = lean_unsigned_to_nat(2u);
v_nbuckets_137_ = lean_nat_mul(v___x_135_, v___x_136_);
v___x_138_ = lean_unsigned_to_nat(0u);
v___x_139_ = lean_box(0);
v___x_140_ = lean_mk_array(v_nbuckets_137_, v___x_139_);
v___x_141_ = lean_array_propagate_mark(v_data_134_, v___x_140_);
v___x_142_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v___x_138_, v_data_134_, v___x_141_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11___redArg(lean_object* v_a_143_, lean_object* v_b_144_, lean_object* v_x_145_){
_start:
{
if (!lean_is_scalar(v_x_145_))
{
lean_object* v_key_146_; lean_object* v_value_147_; lean_object* v_tail_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_160_; 
v_key_146_ = lean_ctor_get(v_x_145_, 0);
v_value_147_ = lean_ctor_get(v_x_145_, 1);
v_tail_148_ = lean_ctor_get(v_x_145_, 2);
v_isSharedCheck_160_ = !lean_is_exclusive(v_x_145_);
if (v_isSharedCheck_160_ == 0)
{
v___x_150_ = v_x_145_;
v_isShared_151_ = v_isSharedCheck_160_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_tail_148_);
lean_inc(v_value_147_);
lean_inc(v_key_146_);
lean_dec(v_x_145_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_160_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
uint8_t v___x_152_; 
v___x_152_ = l_Lean_ExprStructEq_beq(v_key_146_, v_a_143_);
if (v___x_152_ == 0)
{
lean_object* v___x_153_; lean_object* v___x_155_; 
v___x_153_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11___redArg(v_a_143_, v_b_144_, v_tail_148_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 2, v___x_153_);
v___x_155_ = v___x_150_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_key_146_);
lean_ctor_set(v_reuseFailAlloc_156_, 1, v_value_147_);
lean_ctor_set(v_reuseFailAlloc_156_, 2, v___x_153_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
return v___x_155_;
}
}
else
{
lean_object* v___x_158_; 
lean_dec(v_value_147_);
lean_dec(v_key_146_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 1, v_b_144_);
lean_ctor_set(v___x_150_, 0, v_a_143_);
v___x_158_ = v___x_150_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v_a_143_);
lean_ctor_set(v_reuseFailAlloc_159_, 1, v_b_144_);
lean_ctor_set(v_reuseFailAlloc_159_, 2, v_tail_148_);
v___x_158_ = v_reuseFailAlloc_159_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
return v___x_158_;
}
}
}
}
else
{
lean_dec(v_b_144_);
lean_dec_ref(v_a_143_);
return v_x_145_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5___redArg(lean_object* v_m_161_, lean_object* v_a_162_, lean_object* v_b_163_){
_start:
{
lean_object* v_size_164_; lean_object* v_buckets_165_; lean_object* v___x_167_; uint8_t v_isShared_168_; uint8_t v_isSharedCheck_208_; 
v_size_164_ = lean_ctor_get(v_m_161_, 0);
v_buckets_165_ = lean_ctor_get(v_m_161_, 1);
v_isSharedCheck_208_ = !lean_is_exclusive(v_m_161_);
if (v_isSharedCheck_208_ == 0)
{
v___x_167_ = v_m_161_;
v_isShared_168_ = v_isSharedCheck_208_;
goto v_resetjp_166_;
}
else
{
lean_inc(v_buckets_165_);
lean_inc(v_size_164_);
lean_dec(v_m_161_);
v___x_167_ = lean_box(0);
v_isShared_168_ = v_isSharedCheck_208_;
goto v_resetjp_166_;
}
v_resetjp_166_:
{
lean_object* v___x_169_; uint64_t v___x_170_; uint64_t v___x_171_; uint64_t v___x_172_; uint64_t v_fold_173_; uint64_t v___x_174_; uint64_t v___x_175_; uint64_t v___x_176_; size_t v___x_177_; size_t v___x_178_; size_t v___x_179_; size_t v___x_180_; size_t v___x_181_; lean_object* v_bkt_182_; uint8_t v___x_183_; 
v___x_169_ = lean_array_get_size(v_buckets_165_);
v___x_170_ = l_Lean_ExprStructEq_hash(v_a_162_);
v___x_171_ = 32ULL;
v___x_172_ = lean_uint64_shift_right(v___x_170_, v___x_171_);
v_fold_173_ = lean_uint64_xor(v___x_170_, v___x_172_);
v___x_174_ = 16ULL;
v___x_175_ = lean_uint64_shift_right(v_fold_173_, v___x_174_);
v___x_176_ = lean_uint64_xor(v_fold_173_, v___x_175_);
v___x_177_ = lean_uint64_to_usize(v___x_176_);
v___x_178_ = lean_usize_of_nat(v___x_169_);
v___x_179_ = ((size_t)1ULL);
v___x_180_ = lean_usize_sub(v___x_178_, v___x_179_);
v___x_181_ = lean_usize_land(v___x_177_, v___x_180_);
v_bkt_182_ = lean_array_uget_borrowed(v_buckets_165_, v___x_181_);
v___x_183_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___redArg(v_a_162_, v_bkt_182_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; lean_object* v_size_x27_185_; lean_object* v___x_186_; lean_object* v_buckets_x27_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v___x_184_ = lean_unsigned_to_nat(1u);
v_size_x27_185_ = lean_nat_add(v_size_164_, v___x_184_);
lean_dec(v_size_164_);
lean_inc(v_bkt_182_);
v___x_186_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_186_, 0, v_a_162_);
lean_ctor_set(v___x_186_, 1, v_b_163_);
lean_ctor_set(v___x_186_, 2, v_bkt_182_);
v_buckets_x27_187_ = lean_array_uset(v_buckets_165_, v___x_181_, v___x_186_);
v___x_188_ = lean_unsigned_to_nat(4u);
v___x_189_ = lean_nat_mul(v_size_x27_185_, v___x_188_);
v___x_190_ = lean_unsigned_to_nat(3u);
v___x_191_ = lean_nat_div(v___x_189_, v___x_190_);
lean_dec(v___x_189_);
v___x_192_ = lean_array_get_size(v_buckets_x27_187_);
v___x_193_ = lean_nat_dec_le(v___x_191_, v___x_192_);
lean_dec(v___x_191_);
if (v___x_193_ == 0)
{
lean_object* v_val_194_; lean_object* v___x_196_; 
v_val_194_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10___redArg(v_buckets_x27_187_);
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 1, v_val_194_);
lean_ctor_set(v___x_167_, 0, v_size_x27_185_);
v___x_196_ = v___x_167_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v_size_x27_185_);
lean_ctor_set(v_reuseFailAlloc_197_, 1, v_val_194_);
v___x_196_ = v_reuseFailAlloc_197_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
return v___x_196_;
}
}
else
{
lean_object* v___x_199_; 
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 1, v_buckets_x27_187_);
lean_ctor_set(v___x_167_, 0, v_size_x27_185_);
v___x_199_ = v___x_167_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v_size_x27_185_);
lean_ctor_set(v_reuseFailAlloc_200_, 1, v_buckets_x27_187_);
v___x_199_ = v_reuseFailAlloc_200_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
return v___x_199_;
}
}
}
else
{
lean_object* v___x_201_; lean_object* v_buckets_x27_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_206_; 
lean_inc(v_bkt_182_);
v___x_201_ = lean_box(0);
v_buckets_x27_202_ = lean_array_uset(v_buckets_165_, v___x_181_, v___x_201_);
v___x_203_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11___redArg(v_a_162_, v_b_163_, v_bkt_182_);
v___x_204_ = lean_array_uset(v_buckets_x27_202_, v___x_181_, v___x_203_);
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 1, v___x_204_);
v___x_206_ = v___x_167_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v_size_164_);
lean_ctor_set(v_reuseFailAlloc_207_, 1, v___x_204_);
v___x_206_ = v_reuseFailAlloc_207_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
return v___x_206_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__2(lean_object* v_a_209_, lean_object* v_e_210_, lean_object* v_a_211_){
_start:
{
lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_213_ = lean_st_ref_take(v_a_209_);
v___x_214_ = lean_box(0);
v___x_215_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5___redArg(v___x_213_, v_e_210_, v_a_211_);
v___x_216_ = lean_st_ref_put(v_a_209_, v___x_215_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__2___boxed(lean_object* v_a_217_, lean_object* v_e_218_, lean_object* v_a_219_, lean_object* v___y_220_){
_start:
{
lean_object* v_res_221_; 
v_res_221_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__2(v_a_217_, v_e_218_, v_a_219_);
lean_dec(v_a_217_);
return v_res_221_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_222_, lean_object* v_x_223_, lean_object* v___y_224_, lean_object* v___y_225_){
_start:
{
lean_object* v___x_227_; uint8_t v_tag_228_; 
v___x_227_ = lean_apply_1(v_x_223_, lean_box(0));
v_tag_228_ = 0;
struct lean_results_1 _res = {v___x_227_, v_tag_228_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_229_, lean_object* v_x_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_){
_start:
{
lean_object* v_res_234_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(v_00_u03b1_229_, v_x_230_, v___y_231_, v___y_232_);
v_res_234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_234_, 0, _res.v0);
}
lean_dec(v___y_232_);
lean_dec_ref(v___y_231_);
return v_res_234_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_235_ = lean_box(0);
v___x_236_ = l_Lean_interruptExceptionId;
v___x_237_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_236_);
lean_ctor_set(v___x_237_, 1, v___x_235_);
return v___x_237_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_239_; uint8_t v_tag_240_; 
v___x_239_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0);
v_tag_240_ = 1;
struct lean_results_1 _res = {v___x_239_, v_tag_240_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object* v___y_241_){
_start:
{
lean_object* v_res_242_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg();
v_res_242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_242_, 0, _res.v0);
}
return v_res_242_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_248_ = l_Lean_maxRecDepthErrorMessage;
v___x_249_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_249_, 0, v___x_248_);
return v___x_249_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_250_; lean_object* v___x_251_; 
v___x_250_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__3);
v___x_251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_251_, 0, v___x_250_);
return v___x_251_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_252_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4);
v___x_253_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__2));
v___x_254_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_254_, 0, v___x_253_);
lean_ctor_set(v___x_254_, 1, v___x_252_);
return v___x_254_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(lean_object* v_ref_255_){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v_tag_259_; 
v___x_257_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_258_, 0, v_ref_255_);
lean_ctor_set(v___x_258_, 1, v___x_257_);
v_tag_259_ = 1;
struct lean_results_1 _res = {v___x_258_, v_tag_259_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object* v_ref_260_, lean_object* v___y_261_){
_start:
{
lean_object* v_res_262_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_260_);
v_res_262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_262_, 0, _res.v0);
}
return v_res_262_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(lean_object* v_x_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v___y_269_; uint16_t v___y_273_; uint8_t v___y_274_; lean_object* v___y_275_; lean_object* v___y_276_; uint8_t v___y_277_; uint8_t v___y_278_; lean_object* v___y_279_; lean_object* v_toCold_284_; lean_object* v_currRecDepth_285_; lean_object* v_ref_286_; uint16_t v_optionFlags_287_; uint8_t v_suppressElabErrors_288_; uint8_t v_checkDeprecated_289_; uint8_t v_isRecordingDeps_290_; lean_object* v_maxRecDepth_291_; lean_object* v_cancelTk_x3f_292_; 
v_toCold_284_ = lean_ctor_get(v___y_265_, 0);
v_currRecDepth_285_ = lean_ctor_get(v___y_265_, 1);
v_ref_286_ = lean_ctor_get(v___y_265_, 2);
v_optionFlags_287_ = lean_ctor_get_uint16(v___y_265_, sizeof(void*)*3);
v_suppressElabErrors_288_ = lean_ctor_get_uint8(v___y_265_, sizeof(void*)*3 + 2);
v_checkDeprecated_289_ = lean_ctor_get_uint8(v___y_265_, sizeof(void*)*3 + 3);
v_isRecordingDeps_290_ = lean_ctor_get_uint8(v___y_265_, sizeof(void*)*3 + 4);
v_maxRecDepth_291_ = lean_ctor_get(v_toCold_284_, 3);
v_cancelTk_x3f_292_ = lean_ctor_get(v_toCold_284_, 10);
if (lean_obj_tag(v_cancelTk_x3f_292_) == 1)
{
lean_object* v_val_298_; uint8_t v___x_299_; 
v_val_298_ = lean_ctor_get(v_cancelTk_x3f_292_, 0);
v___x_299_ = l_IO_CancelToken_isSet(v_val_298_);
if (v___x_299_ == 0)
{
goto v___jp_293_;
}
else
{
lean_object* v___y_300_; uint8_t v___y_301_; uint8_t v_tag_302_; 
lean_dec_ref(v_x_263_);
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg();
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
v_tag_302_ = 1;
struct lean_results_1 _res = {v___y_300_, v_tag_302_};
return _res;
}
}
else
{
goto v___jp_293_;
}
v___jp_268_:
{
if (lean_ptr_tag(v___y_269_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_269_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_269_);
lean_dec_ref(v___y_269_);
return _res;
}
else
{
lean_object* v_a_270_; uint8_t v_tag_271_; 
v_a_270_ = lean_ctor_get(v___y_269_, 0);
lean_inc(v_a_270_);
lean_dec_ref_known(v___y_269_, 1);
v_tag_271_ = 1;
struct lean_results_1 _res = {v_a_270_, v_tag_271_};
return _res;
}
}
v___jp_272_:
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_280_ = lean_unsigned_to_nat(1u);
v___x_281_ = lean_nat_add(v___y_279_, v___x_280_);
lean_inc_ref(v___y_276_);
v___x_282_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_282_, 0, v___y_276_);
lean_ctor_set(v___x_282_, 1, v___x_281_);
lean_ctor_set(v___x_282_, 2, v___y_275_);
lean_ctor_set_uint16(v___x_282_, sizeof(void*)*3, v___y_273_);
lean_ctor_set_uint8(v___x_282_, sizeof(void*)*3 + 2, v___y_278_);
lean_ctor_set_uint8(v___x_282_, sizeof(void*)*3 + 3, v___y_274_);
lean_ctor_set_uint8(v___x_282_, sizeof(void*)*3 + 4, v___y_277_);
lean_inc(v___y_266_);
lean_inc(v___y_264_);
v___x_283_ = lean_apply_4(v_x_263_, v___y_264_, v___x_282_, v___y_266_, lean_box(0));
v___y_269_ = v___x_283_;
goto v___jp_268_;
}
v___jp_293_:
{
lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_294_ = lean_unsigned_to_nat(0u);
v___x_295_ = lean_nat_dec_eq(v_maxRecDepth_291_, v___x_294_);
if (v___x_295_ == 0)
{
uint8_t v___x_296_; 
v___x_296_ = lean_nat_dec_eq(v_currRecDepth_285_, v_maxRecDepth_291_);
if (v___x_296_ == 0)
{
lean_inc(v_ref_286_);
v___y_273_ = v_optionFlags_287_;
v___y_274_ = v_checkDeprecated_289_;
v___y_275_ = v_ref_286_;
v___y_276_ = v_toCold_284_;
v___y_277_ = v_isRecordingDeps_290_;
v___y_278_ = v_suppressElabErrors_288_;
v___y_279_ = v_currRecDepth_285_;
goto v___jp_272_;
}
else
{
lean_object* v___x_297_; 
lean_dec_ref(v_x_263_);
lean_inc(v_ref_286_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_286_);
v___x_297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_297_, 0, _res.v0);
}
v___y_269_ = v___x_297_;
goto v___jp_268_;
}
}
else
{
lean_inc(v_ref_286_);
v___y_273_ = v_optionFlags_287_;
v___y_274_ = v_checkDeprecated_289_;
v___y_275_ = v_ref_286_;
v___y_276_ = v_toCold_284_;
v___y_277_ = v_isRecordingDeps_290_;
v___y_278_ = v_suppressElabErrors_288_;
v___y_279_ = v_currRecDepth_285_;
goto v___jp_272_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(v_x_303_, v___y_304_, v___y_305_, v___y_306_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec(v___y_304_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_309_, lean_object* v_x_310_){
_start:
{
if (!lean_is_scalar(v_x_310_))
{
lean_object* v_key_312_; lean_object* v_value_313_; lean_object* v_tail_314_; uint8_t v___x_315_; 
v_key_312_ = lean_ctor_get(v_x_310_, 0);
v_value_313_ = lean_ctor_get(v_x_310_, 1);
v_tail_314_ = lean_ctor_get(v_x_310_, 2);
v___x_315_ = l_Lean_ExprStructEq_beq(v_key_312_, v_a_309_);
if (v___x_315_ == 0)
{
v_x_310_ = v_tail_314_;
goto _start;
}
else
{
lean_object* v___x_317_; 
lean_inc(v_value_313_);
v___x_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_317_, 0, v_value_313_);
return v___x_317_;
}
}
else
{
lean_object* v___x_311_; 
v___x_311_ = lean_box(0);
return v___x_311_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_318_, lean_object* v_x_319_){
_start:
{
lean_object* v_res_320_; 
v_res_320_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(v_a_318_, v_x_319_);
lean_dec(v_x_319_);
lean_dec_ref(v_a_318_);
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(lean_object* v_m_321_, lean_object* v_a_322_){
_start:
{
lean_object* v_buckets_323_; lean_object* v___x_324_; uint64_t v___x_325_; uint64_t v___x_326_; uint64_t v___x_327_; uint64_t v_fold_328_; uint64_t v___x_329_; uint64_t v___x_330_; uint64_t v___x_331_; size_t v___x_332_; size_t v___x_333_; size_t v___x_334_; size_t v___x_335_; size_t v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
v_buckets_323_ = lean_ctor_get(v_m_321_, 1);
v___x_324_ = lean_array_get_size(v_buckets_323_);
v___x_325_ = l_Lean_ExprStructEq_hash(v_a_322_);
v___x_326_ = 32ULL;
v___x_327_ = lean_uint64_shift_right(v___x_325_, v___x_326_);
v_fold_328_ = lean_uint64_xor(v___x_325_, v___x_327_);
v___x_329_ = 16ULL;
v___x_330_ = lean_uint64_shift_right(v_fold_328_, v___x_329_);
v___x_331_ = lean_uint64_xor(v_fold_328_, v___x_330_);
v___x_332_ = lean_uint64_to_usize(v___x_331_);
v___x_333_ = lean_usize_of_nat(v___x_324_);
v___x_334_ = ((size_t)1ULL);
v___x_335_ = lean_usize_sub(v___x_333_, v___x_334_);
v___x_336_ = lean_usize_land(v___x_332_, v___x_335_);
v___x_337_ = lean_array_uget_borrowed(v_buckets_323_, v___x_336_);
v___x_338_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(v_a_322_, v___x_337_);
return v___x_338_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_339_, lean_object* v_a_340_){
_start:
{
lean_object* v_res_341_; 
v_res_341_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(v_m_339_, v_a_340_);
lean_dec_ref(v_a_340_);
lean_dec_ref(v_m_339_);
return v_res_341_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3(lean_object* v_pre_343_, lean_object* v_post_344_, size_t v_sz_345_, size_t v_i_346_, lean_object* v_bs_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_){
_start:
{
uint8_t v___x_352_; 
v___x_352_ = lean_usize_dec_lt(v_i_346_, v_sz_345_);
if (v___x_352_ == 0)
{
uint8_t v_tag_353_; 
lean_dec_ref(v_post_344_);
lean_dec_ref(v_pre_343_);
v_tag_353_ = 0;
struct lean_results_1 _res = {v_bs_347_, v_tag_353_};
return _res;
}
else
{
lean_object* v_v_354_; lean_object* v___x_355_; lean_object* v_bs_x27_356_; lean_object* v___y_357_; uint8_t v___y_358_; 
v_v_354_ = lean_array_uget(v_bs_347_, v_i_346_);
v___x_355_ = lean_unsigned_to_nat(0u);
v_bs_x27_356_ = lean_array_uset(v_bs_347_, v_i_346_, v___x_355_);
lean_inc_ref(v_post_344_);
lean_inc_ref(v_pre_343_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_343_, v_post_344_, v_v_354_, v___y_348_, v___y_349_, v___y_350_);
v___y_357_ = _res.v0;
v___y_358_ = _res.v1;
}
if (v___y_358_ == 0)
{
size_t v___x_359_; size_t v___x_360_; lean_object* v___x_361_; 
v___x_359_ = ((size_t)1ULL);
v___x_360_ = lean_usize_add(v_i_346_, v___x_359_);
v___x_361_ = lean_array_uset(v_bs_x27_356_, v_i_346_, v___y_357_);
v_i_346_ = v___x_360_;
v_bs_347_ = v___x_361_;
goto _start;
}
else
{
uint8_t v_tag_364_; 
lean_dec_ref(v_bs_x27_356_);
lean_dec_ref(v_post_344_);
lean_dec_ref(v_pre_343_);
v_tag_364_ = 1;
struct lean_results_1 _res = {v___y_357_, v_tag_364_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1(lean_object* v___x_367_, lean_object* v_pre_368_, lean_object* v_e_369_, lean_object* v_post_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_){
_start:
{
lean_object* v___y_375_; uint8_t v___y_376_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_367_, v___y_372_, v___y_373_);
v___y_375_ = _res.v0;
v___y_376_ = _res.v1;
}
if (v___y_376_ == 0)
{
lean_object* v___x_377_; 
lean_dec(v___y_375_);
lean_inc_ref(v_pre_368_);
lean_inc(v___y_373_);
lean_inc_ref(v___y_372_);
lean_inc_ref(v_e_369_);
v___x_377_ = lean_apply_4(v_pre_368_, v_e_369_, v___y_372_, v___y_373_, lean_box(0));
if (lean_ptr_tag(v___x_377_) == 0)
{
lean_object* v_a_378_; lean_object* v___y_380_; lean_object* v_f_381_; lean_object* v_args_382_; lean_object* v___y_394_; 
v_a_378_ = lean_ctor_get(v___x_377_, 0);
lean_inc(v_a_378_);
lean_dec_ref_known(v___x_377_, 1);
switch(lean_obj_tag(v_a_378_))
{
case 0:
{
lean_object* v_e_510_; uint8_t v_tag_511_; 
lean_dec_ref(v_post_370_);
lean_dec_ref(v_e_369_);
lean_dec_ref(v_pre_368_);
v_e_510_ = lean_ctor_get(v_a_378_, 0);
lean_inc_ref(v_e_510_);
lean_dec_ref_known(v_a_378_, 1);
v_tag_511_ = 0;
struct lean_results_1 _res = {v_e_510_, v_tag_511_};
return _res;
}
case 1:
{
lean_object* v_e_512_; lean_object* v___y_513_; uint8_t v___y_514_; 
lean_dec_ref(v_e_369_);
v_e_512_ = lean_ctor_get(v_a_378_, 0);
lean_inc_ref(v_e_512_);
lean_dec_ref_known(v_a_378_, 1);
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_368_, v_post_370_, v_e_512_, v___y_371_, v___y_372_, v___y_373_);
v___y_513_ = _res.v0;
v___y_514_ = _res.v1;
}
if (v___y_514_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___y_513_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
struct lean_results_1 _res = {v___y_513_, v___y_514_};
return _res;
}
}
case 2:
{
lean_object* v_e_x3f_517_; 
v_e_x3f_517_ = lean_ctor_get(v_a_378_, 0);
lean_inc(v_e_x3f_517_);
lean_dec_ref_known(v_a_378_, 1);
if (!lean_is_scalar(v_e_x3f_517_))
{
lean_object* v_val_518_; 
lean_dec_ref(v_e_369_);
v_val_518_ = lean_ctor_get(v_e_x3f_517_, 0);
lean_inc(v_val_518_);
lean_dec_ref_known(v_e_x3f_517_, 1);
v___y_394_ = v_val_518_;
goto v___jp_393_;
}
else
{
v___y_394_ = v_e_369_;
goto v___jp_393_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_379_:
{
lean_object* v___y_383_; uint8_t v___y_384_; 
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_368_, v_post_370_, v_f_381_, v___y_371_, v___y_372_, v___y_373_);
v___y_383_ = _res.v0;
v___y_384_ = _res.v1;
}
if (v___y_384_ == 0)
{
size_t v_sz_385_; size_t v___x_386_; lean_object* v___y_387_; uint8_t v___y_388_; 
v_sz_385_ = lean_array_size(v_args_382_);
v___x_386_ = ((size_t)0ULL);
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3(v_pre_368_, v_post_370_, v_sz_385_, v___x_386_, v_args_382_, v___y_371_, v___y_372_, v___y_373_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
if (v___y_388_ == 0)
{
lean_object* v___x_389_; 
v___x_389_ = l_Lean_Expr_updateAppN(v___y_380_, v___y_383_, v___y_387_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_380_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_389_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
uint8_t v_tag_392_; 
lean_dec(v___y_383_);
lean_dec_ref(v___y_380_);
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
v_tag_392_ = 1;
struct lean_results_1 _res = {v___y_387_, v_tag_392_};
return _res;
}
}
else
{
lean_dec_ref(v_args_382_);
lean_dec_ref(v___y_380_);
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
struct lean_results_1 _res = {v___y_383_, v___y_384_};
return _res;
}
}
v___jp_393_:
{
switch(lean_ptr_tag(v___y_394_))
{
case 7:
{
lean_object* v_binderName_395_; lean_object* v_binderType_396_; lean_object* v_body_397_; uint8_t v_binderInfo_398_; lean_object* v___y_399_; uint8_t v___y_400_; 
v_binderName_395_ = lean_ctor_get(v___y_394_, 0);
v_binderType_396_ = lean_ctor_get(v___y_394_, 1);
v_body_397_ = lean_ctor_get(v___y_394_, 2);
v_binderInfo_398_ = lean_ctor_get_uint8(v___y_394_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_396_);
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_368_, v_post_370_, v_binderType_396_, v___y_371_, v___y_372_, v___y_373_);
v___y_399_ = _res.v0;
v___y_400_ = _res.v1;
}
if (v___y_400_ == 0)
{
lean_object* v___y_401_; uint8_t v___y_402_; 
lean_inc_ref(v_body_397_);
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_368_, v_post_370_, v_body_397_, v___y_371_, v___y_372_, v___y_373_);
v___y_401_ = _res.v0;
v___y_402_ = _res.v1;
}
if (v___y_402_ == 0)
{
size_t v___x_403_; size_t v___x_404_; uint8_t v___x_405_; 
v___x_403_ = lean_ptr_addr(v_binderType_396_);
v___x_404_ = lean_ptr_addr(v___y_399_);
v___x_405_ = lean_usize_dec_eq(v___x_403_, v___x_404_);
if (v___x_405_ == 0)
{
lean_object* v___x_406_; 
lean_inc(v_binderName_395_);
lean_dec_ref_known(v___y_394_, 3);
v___x_406_ = l_Lean_Expr_forallE___override(v_binderName_395_, v___y_399_, v___y_401_, v_binderInfo_398_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_406_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
size_t v___x_409_; size_t v___x_410_; uint8_t v___x_411_; 
v___x_409_ = lean_ptr_addr(v_body_397_);
v___x_410_ = lean_ptr_addr(v___y_401_);
v___x_411_ = lean_usize_dec_eq(v___x_409_, v___x_410_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; 
lean_inc(v_binderName_395_);
lean_dec_ref_known(v___y_394_, 3);
v___x_412_ = l_Lean_Expr_forallE___override(v_binderName_395_, v___y_399_, v___y_401_, v_binderInfo_398_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_412_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
uint8_t v___x_415_; 
v___x_415_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_398_, v_binderInfo_398_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; 
lean_inc(v_binderName_395_);
lean_dec_ref_known(v___y_394_, 3);
v___x_416_ = l_Lean_Expr_forallE___override(v_binderName_395_, v___y_399_, v___y_401_, v_binderInfo_398_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_416_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
lean_dec(v___y_401_);
lean_dec(v___y_399_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___y_394_, v___y_371_, v___y_372_, v___y_373_);
}
}
}
}
else
{
lean_dec(v___y_399_);
lean_dec_ref_known(v___y_394_, 3);
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
struct lean_results_1 _res = {v___y_401_, v___y_402_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_394_, 3);
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
struct lean_results_1 _res = {v___y_399_, v___y_400_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_421_; lean_object* v_binderType_422_; lean_object* v_body_423_; uint8_t v_binderInfo_424_; lean_object* v___y_425_; uint8_t v___y_426_; 
v_binderName_421_ = lean_ctor_get(v___y_394_, 0);
v_binderType_422_ = lean_ctor_get(v___y_394_, 1);
v_body_423_ = lean_ctor_get(v___y_394_, 2);
v_binderInfo_424_ = lean_ctor_get_uint8(v___y_394_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_422_);
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_368_, v_post_370_, v_binderType_422_, v___y_371_, v___y_372_, v___y_373_);
v___y_425_ = _res.v0;
v___y_426_ = _res.v1;
}
if (v___y_426_ == 0)
{
lean_object* v___y_427_; uint8_t v___y_428_; 
lean_inc_ref(v_body_423_);
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_368_, v_post_370_, v_body_423_, v___y_371_, v___y_372_, v___y_373_);
v___y_427_ = _res.v0;
v___y_428_ = _res.v1;
}
if (v___y_428_ == 0)
{
size_t v___x_429_; size_t v___x_430_; uint8_t v___x_431_; 
v___x_429_ = lean_ptr_addr(v_binderType_422_);
v___x_430_ = lean_ptr_addr(v___y_425_);
v___x_431_ = lean_usize_dec_eq(v___x_429_, v___x_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; 
lean_inc(v_binderName_421_);
lean_dec_ref_known(v___y_394_, 3);
v___x_432_ = l_Lean_Expr_lam___override(v_binderName_421_, v___y_425_, v___y_427_, v_binderInfo_424_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_432_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
size_t v___x_435_; size_t v___x_436_; uint8_t v___x_437_; 
v___x_435_ = lean_ptr_addr(v_body_423_);
v___x_436_ = lean_ptr_addr(v___y_427_);
v___x_437_ = lean_usize_dec_eq(v___x_435_, v___x_436_);
if (v___x_437_ == 0)
{
lean_object* v___x_438_; 
lean_inc(v_binderName_421_);
lean_dec_ref_known(v___y_394_, 3);
v___x_438_ = l_Lean_Expr_lam___override(v_binderName_421_, v___y_425_, v___y_427_, v_binderInfo_424_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_438_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
uint8_t v___x_441_; 
v___x_441_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_424_, v_binderInfo_424_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; 
lean_inc(v_binderName_421_);
lean_dec_ref_known(v___y_394_, 3);
v___x_442_ = l_Lean_Expr_lam___override(v_binderName_421_, v___y_425_, v___y_427_, v_binderInfo_424_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_442_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
lean_dec(v___y_427_);
lean_dec(v___y_425_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___y_394_, v___y_371_, v___y_372_, v___y_373_);
}
}
}
}
else
{
lean_dec(v___y_425_);
lean_dec_ref_known(v___y_394_, 3);
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
struct lean_results_1 _res = {v___y_427_, v___y_428_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_394_, 3);
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
struct lean_results_1 _res = {v___y_425_, v___y_426_};
return _res;
}
}
case 8:
{
lean_object* v_declName_447_; lean_object* v_type_448_; lean_object* v_value_449_; lean_object* v_body_450_; uint8_t v_nondep_451_; lean_object* v___y_452_; uint8_t v___y_453_; 
v_declName_447_ = lean_ctor_get(v___y_394_, 0);
v_type_448_ = lean_ctor_get(v___y_394_, 1);
v_value_449_ = lean_ctor_get(v___y_394_, 2);
v_body_450_ = lean_ctor_get(v___y_394_, 3);
v_nondep_451_ = lean_ctor_get_uint8(v___y_394_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_448_);
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_368_, v_post_370_, v_type_448_, v___y_371_, v___y_372_, v___y_373_);
v___y_452_ = _res.v0;
v___y_453_ = _res.v1;
}
if (v___y_453_ == 0)
{
lean_object* v___y_454_; uint8_t v___y_455_; 
lean_inc_ref(v_value_449_);
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_368_, v_post_370_, v_value_449_, v___y_371_, v___y_372_, v___y_373_);
v___y_454_ = _res.v0;
v___y_455_ = _res.v1;
}
if (v___y_455_ == 0)
{
lean_object* v___y_456_; uint8_t v___y_457_; 
lean_inc_ref(v_body_450_);
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_368_, v_post_370_, v_body_450_, v___y_371_, v___y_372_, v___y_373_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
if (v___y_457_ == 0)
{
size_t v___x_458_; size_t v___x_459_; uint8_t v___x_460_; 
v___x_458_ = lean_ptr_addr(v_type_448_);
v___x_459_ = lean_ptr_addr(v___y_452_);
v___x_460_ = lean_usize_dec_eq(v___x_458_, v___x_459_);
if (v___x_460_ == 0)
{
lean_object* v___x_461_; 
lean_inc(v_declName_447_);
lean_dec_ref_known(v___y_394_, 4);
v___x_461_ = l_Lean_Expr_letE___override(v_declName_447_, v___y_452_, v___y_454_, v___y_456_, v_nondep_451_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_461_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
size_t v___x_464_; size_t v___x_465_; uint8_t v___x_466_; 
v___x_464_ = lean_ptr_addr(v_value_449_);
v___x_465_ = lean_ptr_addr(v___y_454_);
v___x_466_ = lean_usize_dec_eq(v___x_464_, v___x_465_);
if (v___x_466_ == 0)
{
lean_object* v___x_467_; 
lean_inc(v_declName_447_);
lean_dec_ref_known(v___y_394_, 4);
v___x_467_ = l_Lean_Expr_letE___override(v_declName_447_, v___y_452_, v___y_454_, v___y_456_, v_nondep_451_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_467_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
size_t v___x_470_; size_t v___x_471_; uint8_t v___x_472_; 
v___x_470_ = lean_ptr_addr(v_body_450_);
v___x_471_ = lean_ptr_addr(v___y_456_);
v___x_472_ = lean_usize_dec_eq(v___x_470_, v___x_471_);
if (v___x_472_ == 0)
{
lean_object* v___x_473_; 
lean_inc(v_declName_447_);
lean_dec_ref_known(v___y_394_, 4);
v___x_473_ = l_Lean_Expr_letE___override(v_declName_447_, v___y_452_, v___y_454_, v___y_456_, v_nondep_451_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_473_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
lean_dec(v___y_456_);
lean_dec(v___y_454_);
lean_dec(v___y_452_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___y_394_, v___y_371_, v___y_372_, v___y_373_);
}
}
}
}
else
{
lean_dec(v___y_454_);
lean_dec(v___y_452_);
lean_dec_ref_known(v___y_394_, 4);
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
struct lean_results_1 _res = {v___y_456_, v___y_457_};
return _res;
}
}
else
{
lean_dec(v___y_452_);
lean_dec_ref_known(v___y_394_, 4);
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
struct lean_results_1 _res = {v___y_454_, v___y_455_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_394_, 4);
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
struct lean_results_1 _res = {v___y_452_, v___y_453_};
return _res;
}
}
case 5:
{
lean_object* v___x_478_; uint8_t v___x_479_; 
v___x_478_ = l_Lean_Expr_getAppFn(v___y_394_);
v___x_479_ = l_Lean_Expr_isApp(v___y_394_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; 
v___x_480_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___y_380_ = v___y_394_;
v_f_381_ = v___x_478_;
v_args_382_ = v___x_480_;
goto v___jp_379_;
}
else
{
lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_481_ = l_Lean_Expr_getAppNumArgs(v___y_394_);
v___x_482_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_481_, v___y_394_);
lean_dec(v___x_481_);
v___y_380_ = v___y_394_;
v_f_381_ = v___x_478_;
v_args_382_ = v___x_482_;
goto v___jp_379_;
}
}
case 10:
{
lean_object* v_data_483_; lean_object* v_expr_484_; lean_object* v___y_485_; uint8_t v___y_486_; 
v_data_483_ = lean_ctor_get(v___y_394_, 0);
v_expr_484_ = lean_ctor_get(v___y_394_, 1);
lean_inc_ref(v_expr_484_);
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_368_, v_post_370_, v_expr_484_, v___y_371_, v___y_372_, v___y_373_);
v___y_485_ = _res.v0;
v___y_486_ = _res.v1;
}
if (v___y_486_ == 0)
{
size_t v___x_487_; size_t v___x_488_; uint8_t v___x_489_; 
v___x_487_ = lean_ptr_addr(v_expr_484_);
v___x_488_ = lean_ptr_addr(v___y_485_);
v___x_489_ = lean_usize_dec_eq(v___x_487_, v___x_488_);
if (v___x_489_ == 0)
{
lean_object* v___x_490_; 
lean_inc(v_data_483_);
lean_dec_ref_known(v___y_394_, 2);
v___x_490_ = l_Lean_Expr_mdata___override(v_data_483_, v___y_485_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_490_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
lean_dec(v___y_485_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___y_394_, v___y_371_, v___y_372_, v___y_373_);
}
}
else
{
lean_dec_ref_known(v___y_394_, 2);
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
struct lean_results_1 _res = {v___y_485_, v___y_486_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_495_; lean_object* v_idx_496_; lean_object* v_struct_497_; lean_object* v___y_498_; uint8_t v___y_499_; 
v_typeName_495_ = lean_ctor_get(v___y_394_, 0);
v_idx_496_ = lean_ctor_get(v___y_394_, 1);
v_struct_497_ = lean_ctor_get(v___y_394_, 2);
lean_inc_ref(v_struct_497_);
lean_inc_ref(v_post_370_);
lean_inc_ref(v_pre_368_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_368_, v_post_370_, v_struct_497_, v___y_371_, v___y_372_, v___y_373_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
size_t v___x_500_; size_t v___x_501_; uint8_t v___x_502_; 
v___x_500_ = lean_ptr_addr(v_struct_497_);
v___x_501_ = lean_ptr_addr(v___y_498_);
v___x_502_ = lean_usize_dec_eq(v___x_500_, v___x_501_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; 
lean_inc(v_idx_496_);
lean_inc(v_typeName_495_);
lean_dec_ref_known(v___y_394_, 3);
v___x_503_ = l_Lean_Expr_proj___override(v_typeName_495_, v_idx_496_, v___y_498_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___x_503_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
lean_dec(v___y_498_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___y_394_, v___y_371_, v___y_372_, v___y_373_);
}
}
else
{
lean_dec_ref_known(v___y_394_, 3);
lean_dec_ref(v_post_370_);
lean_dec_ref(v_pre_368_);
struct lean_results_1 _res = {v___y_498_, v___y_499_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_368_, v_post_370_, v___y_394_, v___y_371_, v___y_372_, v___y_373_);
}
}
}
}
else
{
lean_object* v_a_519_; uint8_t v_tag_520_; 
lean_dec_ref(v_post_370_);
lean_dec_ref(v_e_369_);
lean_dec_ref(v_pre_368_);
v_a_519_ = lean_ctor_get(v___x_377_, 0);
lean_inc(v_a_519_);
lean_dec_ref_known(v___x_377_, 1);
v_tag_520_ = 1;
struct lean_results_1 _res = {v_a_519_, v_tag_520_};
return _res;
}
}
else
{
uint8_t v_tag_521_; 
lean_dec_ref(v_post_370_);
lean_dec_ref(v_e_369_);
lean_dec_ref(v_pre_368_);
v_tag_521_ = 1;
struct lean_results_1 _res = {v___y_375_, v_tag_521_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___boxed(lean_object* v___x_522_, lean_object* v_pre_523_, lean_object* v_e_524_, lean_object* v_post_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_){
_start:
{
lean_object* v_res_530_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1(v___x_522_, v_pre_523_, v_e_524_, v_post_525_, v___y_526_, v___y_527_, v___y_528_);
v_res_530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_530_, 0, _res.v0);
}
lean_dec(v___y_528_);
lean_dec_ref(v___y_527_);
lean_dec(v___y_526_);
return v_res_530_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(lean_object* v_pre_531_, lean_object* v_post_532_, lean_object* v_e_533_, lean_object* v_a_534_, lean_object* v___y_535_, lean_object* v___y_536_){
_start:
{
lean_object* v___x_538_; lean_object* v___y_539_; uint8_t v___y_540_; 
lean_inc(v_a_534_);
v___x_538_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_538_, 0, lean_box(0));
lean_closure_set(v___x_538_, 1, lean_box(0));
lean_closure_set(v___x_538_, 2, v_a_534_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(lean_box(0), v___x_538_, v___y_535_, v___y_536_);
v___y_539_ = _res.v0;
v___y_540_ = _res.v1;
}
if (v___y_540_ == 0)
{
lean_object* v___x_541_; 
v___x_541_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(v___y_539_, v_e_533_);
lean_dec(v___y_539_);
if (!lean_is_scalar(v___x_541_))
{
lean_object* v_val_551_; uint8_t v_tag_552_; 
lean_dec_ref(v_e_533_);
lean_dec_ref(v_post_532_);
lean_dec_ref(v_pre_531_);
v_val_551_ = lean_ctor_get(v___x_541_, 0);
lean_inc(v_val_551_);
lean_dec_ref_known(v___x_541_, 1);
v_tag_552_ = 0;
struct lean_results_1 _res = {v_val_551_, v_tag_552_};
return _res;
}
else
{
lean_object* v___x_542_; lean_object* v___f_543_; lean_object* v___y_544_; uint8_t v___y_545_; 
v___x_542_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___closed__0));
lean_inc_ref(v_e_533_);
v___f_543_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v___f_543_, 0, v___x_542_);
lean_closure_set(v___f_543_, 1, v_pre_531_);
lean_closure_set(v___f_543_, 2, v_e_533_);
lean_closure_set(v___f_543_, 3, v_post_532_);
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(v___f_543_, v_a_534_, v___y_535_, v___y_536_);
v___y_544_ = _res.v0;
v___y_545_ = _res.v1;
}
if (v___y_545_ == 0)
{
lean_object* v___f_546_; lean_object* v___y_547_; uint8_t v___y_548_; 
lean_inc(v___y_544_);
lean_inc(v_a_534_);
v___f_546_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_546_, 0, v_a_534_);
lean_closure_set(v___f_546_, 1, v_e_533_);
lean_closure_set(v___f_546_, 2, v___y_544_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(lean_box(0), v___f_546_, v___y_535_, v___y_536_);
v___y_547_ = _res.v0;
v___y_548_ = _res.v1;
}
if (v___y_548_ == 0)
{
uint8_t v_tag_549_; 
lean_dec(v___y_547_);
v_tag_549_ = 0;
struct lean_results_1 _res = {v___y_544_, v_tag_549_};
return _res;
}
else
{
uint8_t v_tag_550_; 
lean_dec(v___y_544_);
v_tag_550_ = 1;
struct lean_results_1 _res = {v___y_547_, v_tag_550_};
return _res;
}
}
else
{
lean_dec_ref(v_e_533_);
struct lean_results_1 _res = {v___y_544_, v___y_545_};
return _res;
}
}
}
else
{
uint8_t v_tag_553_; 
lean_dec_ref(v_e_533_);
lean_dec_ref(v_post_532_);
lean_dec_ref(v_pre_531_);
v_tag_553_ = 1;
struct lean_results_1 _res = {v___y_539_, v_tag_553_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(lean_object* v_pre_554_, lean_object* v_post_555_, lean_object* v_e_556_, lean_object* v_a_557_, lean_object* v___y_558_, lean_object* v___y_559_){
_start:
{
lean_object* v___x_561_; 
lean_inc_ref(v_post_555_);
lean_inc(v___y_559_);
lean_inc_ref(v___y_558_);
lean_inc_ref(v_e_556_);
v___x_561_ = lean_apply_4(v_post_555_, v_e_556_, v___y_558_, v___y_559_, lean_box(0));
if (lean_ptr_tag(v___x_561_) == 0)
{
lean_object* v_a_562_; 
v_a_562_ = lean_ctor_get(v___x_561_, 0);
lean_inc(v_a_562_);
lean_dec_ref_known(v___x_561_, 1);
switch(lean_obj_tag(v_a_562_))
{
case 0:
{
lean_object* v_e_563_; uint8_t v_tag_564_; 
lean_dec_ref(v_e_556_);
lean_dec_ref(v_post_555_);
lean_dec_ref(v_pre_554_);
v_e_563_ = lean_ctor_get(v_a_562_, 0);
lean_inc_ref(v_e_563_);
lean_dec_ref_known(v_a_562_, 1);
v_tag_564_ = 0;
struct lean_results_1 _res = {v_e_563_, v_tag_564_};
return _res;
}
case 1:
{
lean_object* v_e_565_; 
lean_dec_ref(v_e_556_);
v_e_565_ = lean_ctor_get(v_a_562_, 0);
lean_inc_ref(v_e_565_);
lean_dec_ref_known(v_a_562_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_554_, v_post_555_, v_e_565_, v_a_557_, v___y_558_, v___y_559_);
}
case 2:
{
lean_object* v_e_x3f_568_; 
lean_dec_ref(v_post_555_);
lean_dec_ref(v_pre_554_);
v_e_x3f_568_ = lean_ctor_get(v_a_562_, 0);
lean_inc(v_e_x3f_568_);
lean_dec_ref_known(v_a_562_, 1);
if (!lean_is_scalar(v_e_x3f_568_))
{
lean_object* v_val_570_; uint8_t v_tag_571_; 
lean_dec_ref(v_e_556_);
v_val_570_ = lean_ctor_get(v_e_x3f_568_, 0);
lean_inc(v_val_570_);
lean_dec_ref_known(v_e_x3f_568_, 1);
v_tag_571_ = 0;
struct lean_results_1 _res = {v_val_570_, v_tag_571_};
return _res;
}
else
{
uint8_t v_tag_569_; 
v_tag_569_ = 0;
struct lean_results_1 _res = {v_e_556_, v_tag_569_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_572_; uint8_t v_tag_573_; 
lean_dec_ref(v_e_556_);
lean_dec_ref(v_post_555_);
lean_dec_ref(v_pre_554_);
v_a_572_ = lean_ctor_get(v___x_561_, 0);
lean_inc(v_a_572_);
lean_dec_ref_known(v___x_561_, 1);
v_tag_573_ = 1;
struct lean_results_1 _res = {v_a_572_, v_tag_573_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_574_, lean_object* v_post_575_, lean_object* v_e_576_, lean_object* v_a_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_){
_start:
{
lean_object* v_res_581_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_574_, v_post_575_, v_e_576_, v_a_577_, v___y_578_, v___y_579_);
v_res_581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_581_, 0, _res.v0);
}
lean_dec(v___y_579_);
lean_dec_ref(v___y_578_);
lean_dec(v_a_577_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_582_, lean_object* v_post_583_, lean_object* v_sz_584_, lean_object* v_i_585_, lean_object* v_bs_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
size_t v_sz_boxed_591_; size_t v_i_boxed_592_; lean_object* v_res_593_; 
v_sz_boxed_591_ = lean_unbox_usize(v_sz_584_);
lean_dec(v_sz_584_);
v_i_boxed_592_ = lean_unbox_usize(v_i_585_);
lean_dec(v_i_585_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3(v_pre_582_, v_post_583_, v_sz_boxed_591_, v_i_boxed_592_, v_bs_586_, v___y_587_, v___y_588_, v___y_589_);
v_res_593_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_593_, 0, _res.v0);
}
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___boxed(lean_object* v_pre_594_, lean_object* v_post_595_, lean_object* v_e_596_, lean_object* v_a_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_){
_start:
{
lean_object* v_res_601_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_594_, v_post_595_, v_e_596_, v_a_597_, v___y_598_, v___y_599_);
v_res_601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_601_, 0, _res.v0);
}
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v_a_597_);
return v_res_601_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(lean_object* v_00_u03b1_602_, lean_object* v_x_603_, lean_object* v___y_604_, lean_object* v___y_605_){
_start:
{
lean_object* v___x_607_; uint8_t v_tag_608_; 
v___x_607_ = lean_apply_1(v_x_603_, lean_box(0));
v_tag_608_ = 0;
struct lean_results_1 _res = {v___x_607_, v_tag_608_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0___boxed(lean_object* v_00_u03b1_609_, lean_object* v_x_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
lean_object* v_res_614_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(v_00_u03b1_609_, v_x_610_, v___y_611_, v___y_612_);
v_res_614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_614_, 0, _res.v0);
}
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
return v_res_614_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0(void){
_start:
{
lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_615_ = lean_box(0);
v___x_616_ = lean_unsigned_to_nat(16u);
v___x_617_ = lean_mk_array(v___x_616_, v___x_615_);
return v___x_617_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1(void){
_start:
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; 
v___x_618_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0, &l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0_once, _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0);
v___x_619_ = lean_unsigned_to_nat(0u);
v___x_620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_620_, 0, v___x_619_);
lean_ctor_set(v___x_620_, 1, v___x_618_);
return v___x_620_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2(void){
_start:
{
lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_621_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1, &l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1_once, _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1);
v___x_622_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_622_, 0, lean_box(0));
lean_closure_set(v___x_622_, 1, lean_box(0));
lean_closure_set(v___x_622_, 2, v___x_621_);
return v___x_622_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0(lean_object* v_input_623_, lean_object* v_pre_624_, lean_object* v_post_625_, lean_object* v___y_626_, lean_object* v___y_627_){
_start:
{
lean_object* v___x_629_; lean_object* v___y_630_; uint8_t v___y_631_; lean_object* v___y_632_; uint8_t v___y_633_; 
v___x_629_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2, &l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2_once, _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(lean_box(0), v___x_629_, v___y_626_, v___y_627_);
v___y_630_ = _res.v0;
v___y_631_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_624_, v_post_625_, v_input_623_, v___y_630_, v___y_626_, v___y_627_);
v___y_632_ = _res.v0;
v___y_633_ = _res.v1;
}
if (v___y_633_ == 0)
{
lean_object* v___x_634_; lean_object* v___y_635_; uint8_t v___y_636_; uint8_t v_tag_637_; 
v___x_634_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_634_, 0, lean_box(0));
lean_closure_set(v___x_634_, 1, lean_box(0));
lean_closure_set(v___x_634_, 2, v___y_630_);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(lean_box(0), v___x_634_, v___y_626_, v___y_627_);
v___y_635_ = _res.v0;
v___y_636_ = _res.v1;
}
lean_dec(v___y_635_);
v_tag_637_ = 0;
struct lean_results_1 _res = {v___y_632_, v_tag_637_};
return _res;
}
else
{
lean_dec(v___y_630_);
struct lean_results_1 _res = {v___y_632_, v___y_633_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___boxed(lean_object* v_input_638_, lean_object* v_pre_639_, lean_object* v_post_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_){
_start:
{
lean_object* v_res_644_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0(v_input_638_, v_pre_639_, v_post_640_, v___y_641_, v___y_642_);
v_res_644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_644_, 0, _res.v0);
}
lean_dec(v___y_642_);
lean_dec_ref(v___y_641_);
return v_res_644_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimOptParam(lean_object* v_type_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
lean_object* v___f_651_; lean_object* v___f_652_; 
v___f_651_ = ((lean_object*)(l_Lean_Meta_elimOptParam___closed__0));
v___f_652_ = ((lean_object*)(l_Lean_Meta_elimOptParam___closed__1));
return l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0(v_type_647_, v___f_651_, v___f_652_, v_a_648_, v_a_649_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___boxed(lean_object* v_type_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_){
_start:
{
lean_object* v_res_659_; 
{
struct lean_results_1 _res = l_Lean_Meta_elimOptParam(v_type_655_, v_a_656_, v_a_657_);
v_res_659_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_659_, 0, _res.v0);
}
lean_dec(v_a_657_);
lean_dec_ref(v_a_656_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_660_, lean_object* v_m_661_, lean_object* v_a_662_){
_start:
{
lean_object* v___x_663_; 
v___x_663_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(v_m_661_, v_a_662_);
return v___x_663_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_664_, lean_object* v_m_665_, lean_object* v_a_666_){
_start:
{
lean_object* v_res_667_; 
v_res_667_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1(v_00_u03b2_664_, v_m_665_, v_a_666_);
lean_dec_ref(v_a_666_);
lean_dec_ref(v_m_665_);
return v_res_667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_668_, lean_object* v_ref_669_, lean_object* v___y_670_, lean_object* v___y_671_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_669_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_675_, lean_object* v_ref_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_){
_start:
{
lean_object* v_res_680_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_675_, v_ref_676_, v___y_677_, v___y_678_);
v_res_680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_680_, 0, _res.v0);
}
lean_dec(v___y_678_);
lean_dec_ref(v___y_677_);
return v_res_680_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_681_, lean_object* v___y_682_, lean_object* v___y_683_){
_start:
{
return l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_){
_start:
{
lean_object* v_res_691_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_687_, v___y_688_, v___y_689_);
v_res_691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_691_, 0, _res.v0);
}
lean_dec(v___y_689_);
lean_dec_ref(v___y_688_);
return v_res_691_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_692_, lean_object* v_x_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_){
_start:
{
return l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(v_x_693_, v___y_694_, v___y_695_, v___y_696_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_700_, lean_object* v_x_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_){
_start:
{
lean_object* v_res_706_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4(v_00_u03b1_700_, v_x_701_, v___y_702_, v___y_703_, v___y_704_);
v_res_706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_706_, 0, _res.v0);
}
lean_dec(v___y_704_);
lean_dec_ref(v___y_703_);
lean_dec(v___y_702_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_707_, lean_object* v_m_708_, lean_object* v_a_709_, lean_object* v_b_710_){
_start:
{
lean_object* v___x_711_; 
v___x_711_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5___redArg(v_m_708_, v_a_709_, v_b_710_);
return v___x_711_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_712_, lean_object* v_a_713_, lean_object* v_x_714_){
_start:
{
lean_object* v___x_715_; 
v___x_715_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(v_a_713_, v_x_714_);
return v___x_715_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_716_, lean_object* v_a_717_, lean_object* v_x_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_716_, v_a_717_, v_x_718_);
lean_dec(v_x_718_);
lean_dec_ref(v_a_717_);
return v_res_719_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_720_, lean_object* v_a_721_, lean_object* v_x_722_){
_start:
{
uint8_t v___x_723_; 
v___x_723_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___redArg(v_a_721_, v_x_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_724_, lean_object* v_a_725_, lean_object* v_x_726_){
_start:
{
uint8_t v_res_727_; lean_object* v_r_728_; 
v_res_727_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_724_, v_a_725_, v_x_726_);
lean_dec(v_x_726_);
lean_dec_ref(v_a_725_);
v_r_728_ = lean_box(v_res_727_);
return v_r_728_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_729_, lean_object* v_data_730_){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10___redArg(v_data_730_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_732_, lean_object* v_a_733_, lean_object* v_b_734_, lean_object* v_x_735_){
_start:
{
lean_object* v___x_736_; 
v___x_736_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11___redArg(v_a_733_, v_b_734_, v_x_735_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_737_, lean_object* v_i_738_, lean_object* v_source_739_, lean_object* v_target_740_){
_start:
{
lean_object* v___x_741_; 
v___x_741_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_738_, v_source_739_, v_target_740_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_742_, lean_object* v_x_743_, lean_object* v_x_744_){
_start:
{
lean_object* v___x_745_; 
v___x_745_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_743_, v_x_744_);
return v___x_745_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0(uint8_t v_skipIfPropOrEq_746_, lean_object* v_as_747_, size_t v_sz_748_, size_t v_i_749_, lean_object* v_b_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_){
_start:
{
lean_object* v_a_757_; uint8_t v___x_762_; 
v___x_762_ = lean_usize_dec_lt(v_i_749_, v_sz_748_);
if (v___x_762_ == 0)
{
uint8_t v_tag_763_; 
v_tag_763_ = 0;
struct lean_results_1 _res = {v_b_750_, v_tag_763_};
return _res;
}
else
{
lean_object* v_snd_764_; lean_object* v_fst_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_816_; 
v_snd_764_ = lean_ctor_get(v_b_750_, 1);
v_fst_765_ = lean_ctor_get(v_b_750_, 0);
v_isSharedCheck_816_ = !lean_is_exclusive(v_b_750_);
if (v_isSharedCheck_816_ == 0)
{
v___x_767_ = v_b_750_;
v_isShared_768_ = v_isSharedCheck_816_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_snd_764_);
lean_inc(v_fst_765_);
lean_dec(v_b_750_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_816_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v_array_769_; lean_object* v_start_770_; lean_object* v_stop_771_; uint8_t v___x_772_; 
v_array_769_ = lean_ctor_get(v_snd_764_, 0);
v_start_770_ = lean_ctor_get(v_snd_764_, 1);
v_stop_771_ = lean_ctor_get(v_snd_764_, 2);
v___x_772_ = lean_nat_dec_lt(v_start_770_, v_stop_771_);
if (v___x_772_ == 0)
{
lean_object* v___x_774_; 
if (v_isShared_768_ == 0)
{
v___x_774_ = v___x_767_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v_fst_765_);
lean_ctor_set(v_reuseFailAlloc_776_, 1, v_snd_764_);
v___x_774_ = v_reuseFailAlloc_776_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
uint8_t v_tag_775_; 
v_tag_775_ = 0;
struct lean_results_1 _res = {v___x_774_, v_tag_775_};
return _res;
}
}
else
{
lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_812_; 
lean_inc(v_stop_771_);
lean_inc(v_start_770_);
lean_inc_ref(v_array_769_);
v_isSharedCheck_812_ = !lean_is_exclusive(v_snd_764_);
if (v_isSharedCheck_812_ == 0)
{
lean_object* v_unused_813_; lean_object* v_unused_814_; lean_object* v_unused_815_; 
v_unused_813_ = lean_ctor_get(v_snd_764_, 2);
lean_dec(v_unused_813_);
v_unused_814_ = lean_ctor_get(v_snd_764_, 1);
lean_dec(v_unused_814_);
v_unused_815_ = lean_ctor_get(v_snd_764_, 0);
lean_dec(v_unused_815_);
v___x_778_ = v_snd_764_;
v_isShared_779_ = v_isSharedCheck_812_;
goto v_resetjp_777_;
}
else
{
lean_dec(v_snd_764_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_812_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v_a_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_785_; 
v_a_780_ = lean_array_uget_borrowed(v_as_747_, v_i_749_);
v___x_781_ = lean_array_fget(v_array_769_, v_start_770_);
v___x_782_ = lean_unsigned_to_nat(1u);
v___x_783_ = lean_nat_add(v_start_770_, v___x_782_);
lean_dec(v_start_770_);
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 1, v___x_783_);
v___x_785_ = v___x_778_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v_array_769_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v___x_783_);
lean_ctor_set(v_reuseFailAlloc_811_, 2, v_stop_771_);
v___x_785_ = v_reuseFailAlloc_811_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
lean_object* v___x_786_; 
lean_inc(v_a_780_);
v___x_786_ = lean_infer_type(v_a_780_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
if (lean_ptr_tag(v___x_786_) == 0)
{
if (v_skipIfPropOrEq_746_ == 0)
{
lean_object* v___y_787_; uint8_t v___y_788_; 
lean_dec_ref_known(v___x_786_, 1);
lean_inc(v_a_780_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqHEq(v_a_780_, v___x_781_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
v___y_787_ = _res.v0;
v___y_788_ = _res.v1;
}
if (v___y_788_ == 0)
{
lean_object* v___x_789_; lean_object* v___x_791_; 
v___x_789_ = lean_array_push(v_fst_765_, v___y_787_);
if (v_isShared_768_ == 0)
{
lean_ctor_set(v___x_767_, 1, v___x_785_);
lean_ctor_set(v___x_767_, 0, v___x_789_);
v___x_791_ = v___x_767_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v___x_789_);
lean_ctor_set(v_reuseFailAlloc_792_, 1, v___x_785_);
v___x_791_ = v_reuseFailAlloc_792_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
v_a_757_ = v___x_791_;
goto v___jp_756_;
}
}
else
{
uint8_t v_tag_793_; 
lean_dec_ref(v___x_785_);
lean_del_object(v___x_767_);
lean_dec(v_fst_765_);
v_tag_793_ = 1;
struct lean_results_1 _res = {v___y_787_, v_tag_793_};
return _res;
}
}
else
{
lean_object* v_a_794_; lean_object* v___y_795_; uint8_t v___y_796_; 
v_a_794_ = lean_ctor_get(v___x_786_, 0);
lean_inc(v_a_794_);
lean_dec_ref_known(v___x_786_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_a_794_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
v___y_795_ = _res.v0;
v___y_796_ = _res.v1;
}
if (v___y_796_ == 0)
{
uint8_t v___x_801_; 
v___x_801_ = lean_unbox(v___y_795_);
lean_dec(v___y_795_);
if (v___x_801_ == 0)
{
uint8_t v___x_802_; 
v___x_802_ = lean_expr_eqv(v_a_780_, v___x_781_);
if (v___x_802_ == 0)
{
lean_object* v___y_803_; uint8_t v___y_804_; 
lean_del_object(v___x_767_);
lean_inc(v_a_780_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqHEq(v_a_780_, v___x_781_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
v___y_803_ = _res.v0;
v___y_804_ = _res.v1;
}
if (v___y_804_ == 0)
{
lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_805_ = lean_array_push(v_fst_765_, v___y_803_);
v___x_806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_806_, 0, v___x_805_);
lean_ctor_set(v___x_806_, 1, v___x_785_);
v_a_757_ = v___x_806_;
goto v___jp_756_;
}
else
{
uint8_t v_tag_807_; 
lean_dec_ref(v___x_785_);
lean_dec(v_fst_765_);
v_tag_807_ = 1;
struct lean_results_1 _res = {v___y_803_, v_tag_807_};
return _res;
}
}
else
{
lean_dec(v___x_781_);
goto v___jp_797_;
}
}
else
{
lean_dec(v___x_781_);
goto v___jp_797_;
}
v___jp_797_:
{
lean_object* v___x_799_; 
if (v_isShared_768_ == 0)
{
lean_ctor_set(v___x_767_, 1, v___x_785_);
v___x_799_ = v___x_767_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v_fst_765_);
lean_ctor_set(v_reuseFailAlloc_800_, 1, v___x_785_);
v___x_799_ = v_reuseFailAlloc_800_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
v_a_757_ = v___x_799_;
goto v___jp_756_;
}
}
}
else
{
uint8_t v_tag_808_; 
lean_dec_ref(v___x_785_);
lean_dec(v___x_781_);
lean_del_object(v___x_767_);
lean_dec(v_fst_765_);
v_tag_808_ = 1;
struct lean_results_1 _res = {v___y_795_, v_tag_808_};
return _res;
}
}
}
else
{
lean_object* v_a_809_; uint8_t v_tag_810_; 
lean_dec_ref(v___x_785_);
lean_dec(v___x_781_);
lean_del_object(v___x_767_);
lean_dec(v_fst_765_);
v_a_809_ = lean_ctor_get(v___x_786_, 0);
lean_inc(v_a_809_);
lean_dec_ref_known(v___x_786_, 1);
v_tag_810_ = 1;
struct lean_results_1 _res = {v_a_809_, v_tag_810_};
return _res;
}
}
}
}
}
}
v___jp_756_:
{
size_t v___x_758_; size_t v___x_759_; 
v___x_758_ = ((size_t)1ULL);
v___x_759_ = lean_usize_add(v_i_749_, v___x_758_);
v_i_749_ = v___x_759_;
v_b_750_ = v_a_757_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0___boxed(lean_object* v_skipIfPropOrEq_817_, lean_object* v_as_818_, lean_object* v_sz_819_, lean_object* v_i_820_, lean_object* v_b_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
uint8_t v_skipIfPropOrEq_boxed_827_; size_t v_sz_boxed_828_; size_t v_i_boxed_829_; lean_object* v_res_830_; 
v_skipIfPropOrEq_boxed_827_ = lean_unbox(v_skipIfPropOrEq_817_);
v_sz_boxed_828_ = lean_unbox_usize(v_sz_819_);
lean_dec(v_sz_819_);
v_i_boxed_829_ = lean_unbox_usize(v_i_820_);
lean_dec(v_i_820_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0(v_skipIfPropOrEq_boxed_827_, v_as_818_, v_sz_boxed_828_, v_i_boxed_829_, v_b_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
v_res_830_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_830_, 0, _res.v0);
}
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec_ref(v_as_818_);
return v_res_830_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(lean_object* v_args1_831_, lean_object* v_args2_832_, uint8_t v_skipIfPropOrEq_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_){
_start:
{
lean_object* v___x_839_; lean_object* v_eqs_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; size_t v_sz_844_; size_t v___x_845_; lean_object* v___y_846_; uint8_t v___y_847_; 
v___x_839_ = lean_unsigned_to_nat(0u);
v_eqs_840_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_841_ = lean_array_get_size(v_args2_832_);
v___x_842_ = l_Array_toSubarray___redArg(v_args2_832_, v___x_839_, v___x_841_);
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v_eqs_840_);
lean_ctor_set(v___x_843_, 1, v___x_842_);
v_sz_844_ = lean_array_size(v_args1_831_);
v___x_845_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0(v_skipIfPropOrEq_833_, v_args1_831_, v_sz_844_, v___x_845_, v___x_843_, v_a_834_, v_a_835_, v_a_836_, v_a_837_);
v___y_846_ = _res.v0;
v___y_847_ = _res.v1;
}
if (v___y_847_ == 0)
{
lean_object* v_fst_848_; uint8_t v_tag_849_; 
v_fst_848_ = lean_ctor_get(v___y_846_, 0);
lean_inc(v_fst_848_);
lean_dec(v___y_846_);
v_tag_849_ = 0;
struct lean_results_1 _res = {v_fst_848_, v_tag_849_};
return _res;
}
else
{
uint8_t v_tag_850_; 
v_tag_850_ = 1;
struct lean_results_1 _res = {v___y_846_, v_tag_850_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs___boxed(lean_object* v_args1_851_, lean_object* v_args2_852_, lean_object* v_skipIfPropOrEq_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_){
_start:
{
uint8_t v_skipIfPropOrEq_boxed_859_; lean_object* v_res_860_; 
v_skipIfPropOrEq_boxed_859_ = lean_unbox(v_skipIfPropOrEq_853_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v_args1_851_, v_args2_852_, v_skipIfPropOrEq_boxed_859_, v_a_854_, v_a_855_, v_a_856_, v_a_857_);
v_res_860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_860_, 0, _res.v0);
}
lean_dec(v_a_857_);
lean_dec_ref(v_a_856_);
lean_dec(v_a_855_);
lean_dec_ref(v_a_854_);
lean_dec_ref(v_args1_851_);
return v_res_860_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1(void){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; 
v___x_862_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__0));
v___x_863_ = l_Lean_stringToMessageData(v___x_862_);
return v___x_863_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3(void){
_start:
{
lean_object* v___x_865_; lean_object* v___x_866_; 
v___x_865_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__2));
v___x_866_ = l_Lean_stringToMessageData(v___x_865_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(lean_object* v_ctorName_867_){
_start:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; 
v___x_868_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1);
v___x_869_ = l_Lean_MessageData_ofName(v_ctorName_867_);
v___x_870_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_870_, 0, v___x_868_);
lean_ctor_set(v___x_870_, 1, v___x_869_);
v___x_871_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3);
v___x_872_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_872_, 0, v___x_870_);
lean_ctor_set(v___x_872_, 1, v___x_871_);
return v___x_872_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(lean_object* v_msgData_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_){
_start:
{
lean_object* v___x_879_; lean_object* v_env_880_; uint8_t v___x_881_; lean_object* v_env_882_; lean_object* v___x_883_; lean_object* v_toCold_884_; lean_object* v_mctx_885_; lean_object* v_lctx_886_; lean_object* v_options_887_; lean_object* v___x_888_; lean_object* v___x_889_; uint8_t v_tag_890_; 
v___x_879_ = lean_st_ref_get(v___y_877_);
v_env_880_ = lean_ctor_get(v___x_879_, 0);
lean_inc_ref(v_env_880_);
lean_dec(v___x_879_);
v___x_881_ = 0;
v_env_882_ = l_Lean_Environment_setRecordingDeps(v_env_880_, v___x_881_);
v___x_883_ = lean_st_ref_get(v___y_875_);
v_toCold_884_ = lean_ctor_get(v___y_876_, 0);
v_mctx_885_ = lean_ctor_get(v___x_883_, 0);
lean_inc_ref(v_mctx_885_);
lean_dec(v___x_883_);
v_lctx_886_ = lean_ctor_get(v___y_874_, 2);
v_options_887_ = lean_ctor_get(v_toCold_884_, 2);
lean_inc_ref(v_options_887_);
lean_inc_ref(v_lctx_886_);
v___x_888_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_888_, 0, v_env_882_);
lean_ctor_set(v___x_888_, 1, v_mctx_885_);
lean_ctor_set(v___x_888_, 2, v_lctx_886_);
lean_ctor_set(v___x_888_, 3, v_options_887_);
v___x_889_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_889_, 0, v___x_888_);
lean_ctor_set(v___x_889_, 1, v_msgData_873_);
v_tag_890_ = 0;
struct lean_results_1 _res = {v___x_889_, v_tag_890_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0___boxed(lean_object* v_msgData_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_){
_start:
{
lean_object* v_res_897_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msgData_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_);
v_res_897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_897_, 0, _res.v0);
}
lean_dec(v___y_895_);
lean_dec_ref(v___y_894_);
lean_dec(v___y_893_);
lean_dec_ref(v___y_892_);
return v_res_897_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(lean_object* v_msg_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_){
_start:
{
lean_object* v_ref_904_; lean_object* v___y_905_; uint8_t v___y_906_; lean_object* v___x_907_; uint8_t v_tag_908_; 
v_ref_904_ = lean_ctor_get(v___y_901_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msg_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_);
v___y_905_ = _res.v0;
v___y_906_ = _res.v1;
}
lean_inc(v_ref_904_);
v___x_907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_907_, 0, v_ref_904_);
lean_ctor_set(v___x_907_, 1, v___y_905_);
v_tag_908_ = 1;
struct lean_results_1 _res = {v___x_907_, v_tag_908_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg___boxed(lean_object* v_msg_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_){
_start:
{
lean_object* v_res_915_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v_msg_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v_res_915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_915_, 0, _res.v0);
}
lean_dec(v___y_913_);
lean_dec_ref(v___y_912_);
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
return v_res_915_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(lean_object* v_ctorName_916_, lean_object* v_mvarId_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_){
_start:
{
lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; 
v___x_923_ = l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(v_ctorName_916_);
v___x_924_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_924_, 0, v_mvarId_917_);
v___x_925_ = l_Lean_indentD(v___x_924_);
v___x_926_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_926_, 0, v___x_923_);
lean_ctor_set(v___x_926_, 1, v___x_925_);
return l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_926_, v_a_918_, v_a_919_, v_a_920_, v_a_921_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg___boxed(lean_object* v_ctorName_929_, lean_object* v_mvarId_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_){
_start:
{
lean_object* v_res_936_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(v_ctorName_929_, v_mvarId_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_);
v_res_936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_936_, 0, _res.v0);
}
lean_dec(v_a_934_);
lean_dec_ref(v_a_933_);
lean_dec(v_a_932_);
lean_dec_ref(v_a_931_);
return v_res_936_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure(lean_object* v_00_u03b1_937_, lean_object* v_ctorName_938_, lean_object* v_mvarId_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_){
_start:
{
return l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(v_ctorName_938_, v_mvarId_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___boxed(lean_object* v_00_u03b1_947_, lean_object* v_ctorName_948_, lean_object* v_mvarId_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_){
_start:
{
lean_object* v_res_955_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure(v_00_u03b1_947_, v_ctorName_948_, v_mvarId_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_);
v_res_955_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_955_, 0, _res.v0);
}
lean_dec(v_a_953_);
lean_dec_ref(v_a_952_);
lean_dec(v_a_951_);
lean_dec_ref(v_a_950_);
return v_res_955_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0(lean_object* v_00_u03b1_956_, lean_object* v_msg_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v_msg_957_, v___y_958_, v___y_959_, v___y_960_, v___y_961_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___boxed(lean_object* v_00_u03b1_965_, lean_object* v_msg_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
lean_object* v_res_972_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0(v_00_u03b1_965_, v_msg_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_);
v_res_972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_972_, 0, _res.v0);
}
lean_dec(v___y_970_);
lean_dec_ref(v___y_969_);
lean_dec(v___y_968_);
lean_dec_ref(v___y_967_);
return v_res_972_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0(lean_object* v_ctorName_973_, lean_object* v_as_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_){
_start:
{
if (!lean_is_scalar(v_as_974_))
{
lean_object* v_head_982_; lean_object* v_tail_983_; lean_object* v___y_984_; uint8_t v___y_985_; 
v_head_982_ = lean_ctor_get(v_as_974_, 0);
lean_inc_n(v_head_982_, 2);
v_tail_983_ = lean_ctor_get(v_as_974_, 1);
lean_inc(v_tail_983_);
lean_dec_ref_known(v_as_974_, 2);
{
struct lean_results_1 _res = l_Lean_MVarId_assumptionCore(v_head_982_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
v___y_984_ = _res.v0;
v___y_985_ = _res.v1;
}
if (v___y_985_ == 0)
{
uint8_t v___x_986_; 
v___x_986_ = lean_unbox(v___y_984_);
lean_dec(v___y_984_);
if (v___x_986_ == 0)
{
lean_dec(v_tail_983_);
return l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(v_ctorName_973_, v_head_982_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
}
else
{
lean_dec(v_head_982_);
v_as_974_ = v_tail_983_;
goto _start;
}
}
else
{
uint8_t v_tag_991_; 
lean_dec(v_tail_983_);
lean_dec(v_head_982_);
lean_dec(v_ctorName_973_);
v_tag_991_ = 1;
struct lean_results_1 _res = {v___y_984_, v_tag_991_};
return _res;
}
}
else
{
lean_object* v___x_980_; uint8_t v_tag_981_; 
lean_dec(v_ctorName_973_);
v___x_980_ = lean_box(0);
v_tag_981_ = 0;
struct lean_results_1 _res = {v___x_980_, v_tag_981_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0___boxed(lean_object* v_ctorName_992_, lean_object* v_as_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_){
_start:
{
lean_object* v_res_999_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0(v_ctorName_992_, v_as_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_);
v_res_999_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_999_, 0, _res.v0);
}
lean_dec(v___y_997_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
return v_res_999_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption(lean_object* v_mvarId_1000_, lean_object* v_ctorName_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_){
_start:
{
lean_object* v___y_1007_; uint8_t v___y_1008_; 
{
struct lean_results_1 _res = l_Lean_MVarId_splitAndCore(v_mvarId_1000_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_);
v___y_1007_ = _res.v0;
v___y_1008_ = _res.v1;
}
if (v___y_1008_ == 0)
{
return l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0(v_ctorName_1001_, v___y_1007_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_);
}
else
{
uint8_t v_tag_1011_; 
lean_dec(v_ctorName_1001_);
v_tag_1011_ = 1;
struct lean_results_1 _res = {v___y_1007_, v_tag_1011_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption___boxed(lean_object* v_mvarId_1012_, lean_object* v_ctorName_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_){
_start:
{
lean_object* v_res_1019_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption(v_mvarId_1012_, v_ctorName_1013_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v_res_1019_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1019_, 0, _res.v0);
}
lean_dec(v_a_1017_);
lean_dec_ref(v_a_1016_);
lean_dec(v_a_1015_);
lean_dec_ref(v_a_1014_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheoremNameFor(lean_object* v_ctorName_1023_){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1024_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheoremNameFor___closed__1));
v___x_1025_ = l_Lean_Name_append(v_ctorName_1023_, v___x_1024_);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveEqTheoremNameFor(lean_object* v_ctorName_1029_){
_start:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; 
v___x_1030_ = ((lean_object*)(l_Lean_Meta_mkInjectiveEqTheoremNameFor___closed__1));
v___x_1031_ = l_Lean_Name_append(v_ctorName_1029_, v___x_1030_);
return v___x_1031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0(lean_object* v_k_1032_, lean_object* v_b_1033_, lean_object* v_c_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_){
_start:
{
lean_object* v___x_1040_; 
lean_inc(v___y_1038_);
lean_inc_ref(v___y_1037_);
lean_inc(v___y_1036_);
lean_inc_ref(v___y_1035_);
v___x_1040_ = lean_apply_7(v_k_1032_, v_b_1033_, v_c_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1040_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1040_);
lean_dec_ref(v___x_1040_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed(lean_object* v_k_1041_, lean_object* v_b_1042_, lean_object* v_c_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v_res_1049_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0(v_k_1041_, v_b_1042_, v_c_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
v_res_1049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1049_, 0, _res.v0);
}
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
return v_res_1049_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(lean_object* v_type_1050_, lean_object* v_k_1051_, uint8_t v_cleanupAnnotations_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_){
_start:
{
lean_object* v___f_1058_; uint8_t v___x_1059_; lean_object* v___x_1060_; lean_object* v___y_1061_; uint8_t v___y_1062_; 
v___f_1058_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1058_, 0, v_k_1051_);
v___x_1059_ = 0;
v___x_1060_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_1059_, v___x_1060_, v_type_1050_, v___f_1058_, v_cleanupAnnotations_1052_, v___x_1059_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
v___y_1061_ = _res.v0;
v___y_1062_ = _res.v1;
}
if (v___y_1062_ == 0)
{
uint8_t v_tag_1063_; 
v_tag_1063_ = 0;
struct lean_results_1 _res = {v___y_1061_, v_tag_1063_};
return _res;
}
else
{
uint8_t v_tag_1064_; 
v_tag_1064_ = 1;
struct lean_results_1 _res = {v___y_1061_, v_tag_1064_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___boxed(lean_object* v_type_1065_, lean_object* v_k_1066_, lean_object* v_cleanupAnnotations_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1073_; lean_object* v_res_1074_; 
v_cleanupAnnotations_boxed_1073_ = lean_unbox(v_cleanupAnnotations_1067_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v_type_1065_, v_k_1066_, v_cleanupAnnotations_boxed_1073_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_);
v_res_1074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1074_, 0, _res.v0);
}
lean_dec(v___y_1071_);
lean_dec_ref(v___y_1070_);
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
return v_res_1074_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1(lean_object* v_00_u03b1_1075_, lean_object* v_type_1076_, lean_object* v_k_1077_, uint8_t v_cleanupAnnotations_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v_type_1076_, v_k_1077_, v_cleanupAnnotations_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___boxed(lean_object* v_00_u03b1_1086_, lean_object* v_type_1087_, lean_object* v_k_1088_, lean_object* v_cleanupAnnotations_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1095_; lean_object* v_res_1096_; 
v_cleanupAnnotations_boxed_1095_ = lean_unbox(v_cleanupAnnotations_1089_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1(v_00_u03b1_1086_, v_type_1087_, v_k_1088_, v_cleanupAnnotations_boxed_1095_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
v_res_1096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1096_, 0, _res.v0);
}
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
return v_res_1096_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1097_ = lean_unsigned_to_nat(32u);
v___x_1098_ = lean_mk_empty_array_with_capacity(v___x_1097_);
v___x_1099_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1098_);
return v___x_1099_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1(void){
_start:
{
size_t v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v___x_1100_ = ((size_t)5ULL);
v___x_1101_ = lean_unsigned_to_nat(0u);
v___x_1102_ = lean_unsigned_to_nat(32u);
v___x_1103_ = lean_mk_empty_array_with_capacity(v___x_1102_);
v___x_1104_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0);
v___x_1105_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1105_, 0, v___x_1104_);
lean_ctor_set(v___x_1105_, 1, v___x_1103_);
lean_ctor_set(v___x_1105_, 2, v___x_1101_);
lean_ctor_set(v___x_1105_, 3, v___x_1101_);
lean_ctor_set_usize(v___x_1105_, 4, v___x_1100_);
return v___x_1105_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(lean_object* v___y_1106_){
_start:
{
lean_object* v___x_1108_; lean_object* v_traceState_1109_; lean_object* v_traces_1110_; lean_object* v___x_1111_; lean_object* v_traceState_1112_; lean_object* v_env_1113_; lean_object* v_nextMacroScope_1114_; lean_object* v_ngen_1115_; lean_object* v_auxDeclNGen_1116_; lean_object* v_cache_1117_; lean_object* v_recordedDeps_1118_; lean_object* v_messages_1119_; lean_object* v_infoState_1120_; lean_object* v_snapshotTasks_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1140_; 
v___x_1108_ = lean_st_ref_get(v___y_1106_);
v_traceState_1109_ = lean_ctor_get(v___x_1108_, 4);
lean_inc_ref(v_traceState_1109_);
lean_dec(v___x_1108_);
v_traces_1110_ = lean_ctor_get(v_traceState_1109_, 0);
lean_inc_ref(v_traces_1110_);
lean_dec_ref(v_traceState_1109_);
v___x_1111_ = lean_st_ref_take(v___y_1106_);
v_traceState_1112_ = lean_ctor_get(v___x_1111_, 4);
v_env_1113_ = lean_ctor_get(v___x_1111_, 0);
v_nextMacroScope_1114_ = lean_ctor_get(v___x_1111_, 1);
v_ngen_1115_ = lean_ctor_get(v___x_1111_, 2);
v_auxDeclNGen_1116_ = lean_ctor_get(v___x_1111_, 3);
v_cache_1117_ = lean_ctor_get(v___x_1111_, 5);
v_recordedDeps_1118_ = lean_ctor_get(v___x_1111_, 6);
v_messages_1119_ = lean_ctor_get(v___x_1111_, 7);
v_infoState_1120_ = lean_ctor_get(v___x_1111_, 8);
v_snapshotTasks_1121_ = lean_ctor_get(v___x_1111_, 9);
v_isSharedCheck_1140_ = !lean_is_exclusive(v___x_1111_);
if (v_isSharedCheck_1140_ == 0)
{
v___x_1123_ = v___x_1111_;
v_isShared_1124_ = v_isSharedCheck_1140_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_snapshotTasks_1121_);
lean_inc(v_infoState_1120_);
lean_inc(v_messages_1119_);
lean_inc(v_recordedDeps_1118_);
lean_inc(v_cache_1117_);
lean_inc(v_traceState_1112_);
lean_inc(v_auxDeclNGen_1116_);
lean_inc(v_ngen_1115_);
lean_inc(v_nextMacroScope_1114_);
lean_inc(v_env_1113_);
lean_dec(v___x_1111_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1140_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
uint64_t v_tid_1125_; lean_object* v___x_1127_; uint8_t v_isShared_1128_; uint8_t v_isSharedCheck_1138_; 
v_tid_1125_ = lean_ctor_get_uint64(v_traceState_1112_, sizeof(void*)*1);
v_isSharedCheck_1138_ = !lean_is_exclusive(v_traceState_1112_);
if (v_isSharedCheck_1138_ == 0)
{
lean_object* v_unused_1139_; 
v_unused_1139_ = lean_ctor_get(v_traceState_1112_, 0);
lean_dec(v_unused_1139_);
v___x_1127_ = v_traceState_1112_;
v_isShared_1128_ = v_isSharedCheck_1138_;
goto v_resetjp_1126_;
}
else
{
lean_dec(v_traceState_1112_);
v___x_1127_ = lean_box(0);
v_isShared_1128_ = v_isSharedCheck_1138_;
goto v_resetjp_1126_;
}
v_resetjp_1126_:
{
lean_object* v___x_1129_; lean_object* v___x_1131_; 
v___x_1129_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1);
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 0, v___x_1129_);
v___x_1131_ = v___x_1127_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v___x_1129_);
lean_ctor_set_uint64(v_reuseFailAlloc_1137_, sizeof(void*)*1, v_tid_1125_);
v___x_1131_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
lean_object* v___x_1133_; 
if (v_isShared_1124_ == 0)
{
lean_ctor_set(v___x_1123_, 4, v___x_1131_);
v___x_1133_ = v___x_1123_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v_env_1113_);
lean_ctor_set(v_reuseFailAlloc_1136_, 1, v_nextMacroScope_1114_);
lean_ctor_set(v_reuseFailAlloc_1136_, 2, v_ngen_1115_);
lean_ctor_set(v_reuseFailAlloc_1136_, 3, v_auxDeclNGen_1116_);
lean_ctor_set(v_reuseFailAlloc_1136_, 4, v___x_1131_);
lean_ctor_set(v_reuseFailAlloc_1136_, 5, v_cache_1117_);
lean_ctor_set(v_reuseFailAlloc_1136_, 6, v_recordedDeps_1118_);
lean_ctor_set(v_reuseFailAlloc_1136_, 7, v_messages_1119_);
lean_ctor_set(v_reuseFailAlloc_1136_, 8, v_infoState_1120_);
lean_ctor_set(v_reuseFailAlloc_1136_, 9, v_snapshotTasks_1121_);
v___x_1133_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
lean_object* v___x_1134_; uint8_t v_tag_1135_; 
v___x_1134_ = lean_st_ref_put(v___y_1106_, v___x_1133_);
v_tag_1135_ = 0;
struct lean_results_1 _res = {v_traces_1110_, v_tag_1135_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___boxed(lean_object* v___y_1141_, lean_object* v___y_1142_){
_start:
{
lean_object* v_res_1143_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v___y_1141_);
v_res_1143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1143_, 0, _res.v0);
}
lean_dec(v___y_1141_);
return v_res_1143_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5(lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v___y_1147_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___boxed(lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_){
_start:
{
lean_object* v_res_1156_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5(v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_);
v_res_1156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1156_, 0, _res.v0);
}
lean_dec(v___y_1154_);
lean_dec_ref(v___y_1153_);
lean_dec(v___y_1152_);
lean_dec_ref(v___y_1151_);
return v_res_1156_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(lean_object* v_opts_1157_, lean_object* v_opt_1158_){
_start:
{
lean_object* v_name_1159_; lean_object* v_defValue_1160_; lean_object* v_map_1161_; lean_object* v___x_1162_; 
v_name_1159_ = lean_ctor_get(v_opt_1158_, 0);
v_defValue_1160_ = lean_ctor_get(v_opt_1158_, 1);
v_map_1161_ = lean_ctor_get(v_opts_1157_, 0);
v___x_1162_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1161_, v_name_1159_);
if (!lean_is_scalar(v___x_1162_))
{
lean_object* v_val_1164_; 
v_val_1164_ = lean_ctor_get(v___x_1162_, 0);
lean_inc(v_val_1164_);
lean_dec_ref_known(v___x_1162_, 1);
if (lean_obj_tag(v_val_1164_) == 1)
{
uint8_t v_v_1165_; 
v_v_1165_ = lean_ctor_get_uint8(v_val_1164_, 0);
lean_dec_ref_known(v_val_1164_, 0);
return v_v_1165_;
}
else
{
uint8_t v___x_1166_; 
lean_dec(v_val_1164_);
v___x_1166_ = lean_unbox(v_defValue_1160_);
return v___x_1166_;
}
}
else
{
uint8_t v___x_1163_; 
v___x_1163_ = lean_unbox(v_defValue_1160_);
return v___x_1163_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6___boxed(lean_object* v_opts_1167_, lean_object* v_opt_1168_){
_start:
{
uint8_t v_res_1169_; lean_object* v_r_1170_; 
v_res_1169_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_opts_1167_, v_opt_1168_);
lean_dec_ref(v_opt_1168_);
lean_dec_ref(v_opts_1167_);
v_r_1170_ = lean_box(v_res_1169_);
return v_r_1170_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0(lean_object* v_as_1177_, size_t v_sz_1178_, size_t v_i_1179_, lean_object* v_b_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_){
_start:
{
lean_object* v_a_1187_; uint8_t v___x_1192_; 
v___x_1192_ = lean_usize_dec_lt(v_i_1179_, v_sz_1178_);
if (v___x_1192_ == 0)
{
uint8_t v_tag_1193_; 
v_tag_1193_ = 0;
struct lean_results_1 _res = {v_b_1180_, v_tag_1193_};
return _res;
}
else
{
uint8_t v___x_1194_; lean_object* v_a_1195_; lean_object* v_proofs_1197_; lean_object* v___x_1199_; 
v___x_1194_ = 0;
v_a_1195_ = lean_array_uget_borrowed(v_as_1177_, v_i_1179_);
lean_inc(v_a_1195_);
v___x_1199_ = lean_infer_type(v_a_1195_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
if (lean_ptr_tag(v___x_1199_) == 0)
{
lean_object* v_a_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; uint8_t v___x_1203_; 
v_a_1200_ = lean_ctor_get(v___x_1199_, 0);
lean_inc(v_a_1200_);
lean_dec_ref_known(v___x_1199_, 1);
v___x_1201_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__1));
v___x_1202_ = lean_unsigned_to_nat(3u);
v___x_1203_ = l_Lean_Expr_isAppOfArity(v_a_1200_, v___x_1201_, v___x_1202_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; 
v___x_1204_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__3));
v___x_1205_ = lean_unsigned_to_nat(4u);
v___x_1206_ = l_Lean_Expr_isAppOfArity(v_a_1200_, v___x_1204_, v___x_1205_);
if (v___x_1206_ == 0)
{
lean_dec(v_a_1200_);
v_proofs_1197_ = v_b_1180_;
goto v___jp_1196_;
}
else
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; uint8_t v___x_1211_; 
v___x_1207_ = l_Lean_Expr_appFn_x21(v_a_1200_);
v___x_1208_ = l_Lean_Expr_appFn_x21(v___x_1207_);
v___x_1209_ = l_Lean_Expr_appArg_x21(v___x_1208_);
v___x_1210_ = l_Lean_Expr_appArg_x21(v_a_1200_);
lean_dec(v_a_1200_);
v___x_1211_ = lean_expr_eqv(v___x_1209_, v___x_1210_);
lean_dec_ref(v___x_1210_);
lean_dec_ref(v___x_1209_);
if (v___x_1211_ == 0)
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___y_1215_; uint8_t v___y_1216_; 
v___x_1212_ = l_Lean_Expr_appFn_x21(v___x_1208_);
lean_dec_ref(v___x_1208_);
v___x_1213_ = l_Lean_Expr_appArg_x21(v___x_1212_);
lean_dec_ref(v___x_1212_);
v___x_1214_ = l_Lean_Expr_appArg_x21(v___x_1207_);
lean_dec_ref(v___x_1207_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_1213_, v___x_1214_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
v___y_1215_ = _res.v0;
v___y_1216_ = _res.v1;
}
if (v___y_1216_ == 0)
{
uint8_t v___x_1217_; 
v___x_1217_ = lean_unbox(v___y_1215_);
lean_dec(v___y_1215_);
if (v___x_1217_ == 0)
{
v_proofs_1197_ = v_b_1180_;
goto v___jp_1196_;
}
else
{
lean_object* v___y_1218_; uint8_t v___y_1219_; 
lean_inc(v_a_1195_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v_a_1195_, v___x_1194_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
v___y_1218_ = _res.v0;
v___y_1219_ = _res.v1;
}
if (v___y_1219_ == 0)
{
lean_object* v___x_1220_; 
v___x_1220_ = lean_array_push(v_b_1180_, v___y_1218_);
v_a_1187_ = v___x_1220_;
goto v___jp_1186_;
}
else
{
uint8_t v_tag_1221_; 
lean_dec_ref(v_b_1180_);
v_tag_1221_ = 1;
struct lean_results_1 _res = {v___y_1218_, v_tag_1221_};
return _res;
}
}
}
else
{
uint8_t v_tag_1222_; 
lean_dec_ref(v_b_1180_);
v_tag_1222_ = 1;
struct lean_results_1 _res = {v___y_1215_, v_tag_1222_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1208_);
lean_dec_ref(v___x_1207_);
v_a_1187_ = v_b_1180_;
goto v___jp_1186_;
}
}
}
else
{
lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; uint8_t v___x_1226_; 
v___x_1223_ = l_Lean_Expr_appFn_x21(v_a_1200_);
v___x_1224_ = l_Lean_Expr_appArg_x21(v___x_1223_);
lean_dec_ref(v___x_1223_);
v___x_1225_ = l_Lean_Expr_appArg_x21(v_a_1200_);
lean_dec(v_a_1200_);
v___x_1226_ = lean_expr_eqv(v___x_1224_, v___x_1225_);
lean_dec_ref(v___x_1225_);
lean_dec_ref(v___x_1224_);
if (v___x_1226_ == 0)
{
v_proofs_1197_ = v_b_1180_;
goto v___jp_1196_;
}
else
{
v_a_1187_ = v_b_1180_;
goto v___jp_1186_;
}
}
}
else
{
lean_object* v_a_1227_; uint8_t v_tag_1228_; 
lean_dec_ref(v_b_1180_);
v_a_1227_ = lean_ctor_get(v___x_1199_, 0);
lean_inc(v_a_1227_);
lean_dec_ref_known(v___x_1199_, 1);
v_tag_1228_ = 1;
struct lean_results_1 _res = {v_a_1227_, v_tag_1228_};
return _res;
}
v___jp_1196_:
{
lean_object* v___x_1198_; 
lean_inc(v_a_1195_);
v___x_1198_ = lean_array_push(v_proofs_1197_, v_a_1195_);
v_a_1187_ = v___x_1198_;
goto v___jp_1186_;
}
}
v___jp_1186_:
{
size_t v___x_1188_; size_t v___x_1189_; 
v___x_1188_ = ((size_t)1ULL);
v___x_1189_ = lean_usize_add(v_i_1179_, v___x_1188_);
v_i_1179_ = v___x_1189_;
v_b_1180_ = v_a_1187_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___boxed(lean_object* v_as_1229_, lean_object* v_sz_1230_, lean_object* v_i_1231_, lean_object* v_b_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_){
_start:
{
size_t v_sz_boxed_1238_; size_t v_i_boxed_1239_; lean_object* v_res_1240_; 
v_sz_boxed_1238_ = lean_unbox_usize(v_sz_1230_);
lean_dec(v_sz_1230_);
v_i_boxed_1239_ = lean_unbox_usize(v_i_1231_);
lean_dec(v_i_1231_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0(v_as_1229_, v_sz_boxed_1238_, v_i_boxed_1239_, v_b_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_);
v_res_1240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1240_, 0, _res.v0);
}
lean_dec(v___y_1236_);
lean_dec_ref(v___y_1235_);
lean_dec(v___y_1234_);
lean_dec_ref(v___y_1233_);
lean_dec_ref(v_as_1229_);
return v_res_1240_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0(uint8_t v___x_1241_, uint8_t v___x_1242_, uint8_t v___x_1243_, lean_object* v_xs_1244_, lean_object* v_h_1245_, lean_object* v_a_1246_, lean_object* v_hs_1247_, lean_object* v_x_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_){
_start:
{
lean_object* v___x_1254_; size_t v_sz_1255_; size_t v___x_1256_; lean_object* v___y_1257_; uint8_t v___y_1258_; 
v___x_1254_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v_sz_1255_ = lean_array_size(v_hs_1247_);
v___x_1256_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0(v_hs_1247_, v_sz_1255_, v___x_1256_, v___x_1254_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
if (v___y_1258_ == 0)
{
lean_object* v___x_1259_; lean_object* v___y_1260_; uint8_t v___y_1261_; 
v___x_1259_ = lean_array_to_list(v___y_1257_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAndIntroN(v___x_1259_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
v___y_1260_ = _res.v0;
v___y_1261_ = _res.v1;
}
if (v___y_1261_ == 0)
{
lean_object* v___y_1262_; uint8_t v___y_1263_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_hs_1247_, v___y_1260_, v___x_1241_, v___x_1242_, v___x_1241_, v___x_1242_, v___x_1243_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
v___y_1262_ = _res.v0;
v___y_1263_ = _res.v1;
}
if (v___y_1263_ == 0)
{
lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___y_1266_; uint8_t v___y_1267_; 
v___x_1264_ = lean_array_push(v_xs_1244_, v_h_1245_);
v___x_1265_ = l_Lean_Expr_app___override(v_a_1246_, v___y_1262_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1264_, v___x_1265_, v___x_1241_, v___x_1242_, v___x_1241_, v___x_1242_, v___x_1243_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
v___y_1266_ = _res.v0;
v___y_1267_ = _res.v1;
}
lean_dec_ref(v___x_1264_);
struct lean_results_1 _res = {v___y_1266_, v___y_1267_};
return _res;
}
else
{
lean_dec(v_a_1246_);
lean_dec_ref(v_h_1245_);
lean_dec_ref(v_xs_1244_);
struct lean_results_1 _res = {v___y_1262_, v___y_1263_};
return _res;
}
}
else
{
lean_dec(v_a_1246_);
lean_dec_ref(v_h_1245_);
lean_dec_ref(v_xs_1244_);
struct lean_results_1 _res = {v___y_1260_, v___y_1261_};
return _res;
}
}
else
{
uint8_t v_tag_1268_; 
lean_dec(v_a_1246_);
lean_dec_ref(v_h_1245_);
lean_dec_ref(v_xs_1244_);
v_tag_1268_ = 1;
struct lean_results_1 _res = {v___y_1257_, v_tag_1268_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0___boxed(lean_object* v___x_1269_, lean_object* v___x_1270_, lean_object* v___x_1271_, lean_object* v_xs_1272_, lean_object* v_h_1273_, lean_object* v_a_1274_, lean_object* v_hs_1275_, lean_object* v_x_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
uint8_t v___x_13347__boxed_1282_; uint8_t v___x_13348__boxed_1283_; uint8_t v___x_13349__boxed_1284_; lean_object* v_res_1285_; 
v___x_13347__boxed_1282_ = lean_unbox(v___x_1269_);
v___x_13348__boxed_1283_ = lean_unbox(v___x_1270_);
v___x_13349__boxed_1284_ = lean_unbox(v___x_1271_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0(v___x_13347__boxed_1282_, v___x_13348__boxed_1283_, v___x_13349__boxed_1284_, v_xs_1272_, v_h_1273_, v_a_1274_, v_hs_1275_, v_x_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
v_res_1285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1285_, 0, _res.v0);
}
lean_dec(v___y_1280_);
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1278_);
lean_dec_ref(v___y_1277_);
lean_dec_ref(v_x_1276_);
lean_dec_ref(v_hs_1275_);
return v_res_1285_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1(uint8_t v___x_1286_, uint8_t v___x_1287_, uint8_t v___x_1288_, lean_object* v_xs_1289_, lean_object* v_andEqs_1290_, lean_object* v_h_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_){
_start:
{
lean_object* v___y_1298_; lean_object* v___x_1313_; uint8_t v_transparency_1314_; uint8_t v___x_1315_; uint8_t v___x_1316_; 
v___x_1313_ = l_Lean_Meta_Context_config(v___y_1292_);
v_transparency_1314_ = lean_ctor_get_uint8(v___x_1313_, 9);
lean_dec_ref(v___x_1313_);
v___x_1315_ = 1;
v___x_1316_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1314_, v___x_1315_);
if (v___x_1316_ == 0)
{
lean_object* v_keyedConfig_1317_; uint8_t v_trackZetaDelta_1318_; lean_object* v_zetaDeltaSet_1319_; lean_object* v_lctx_1320_; lean_object* v_localInstances_1321_; lean_object* v_defEqCtx_x3f_1322_; lean_object* v_synthPendingDepth_1323_; lean_object* v_customCanUnfoldPredicate_x3f_1324_; uint8_t v_univApprox_1325_; uint8_t v_inTypeClassResolution_1326_; uint8_t v_cacheInferType_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v_keyedConfig_1317_ = lean_ctor_get(v___y_1292_, 0);
v_trackZetaDelta_1318_ = lean_ctor_get_uint8(v___y_1292_, sizeof(void*)*7);
v_zetaDeltaSet_1319_ = lean_ctor_get(v___y_1292_, 1);
v_lctx_1320_ = lean_ctor_get(v___y_1292_, 2);
v_localInstances_1321_ = lean_ctor_get(v___y_1292_, 3);
v_defEqCtx_x3f_1322_ = lean_ctor_get(v___y_1292_, 4);
v_synthPendingDepth_1323_ = lean_ctor_get(v___y_1292_, 5);
v_customCanUnfoldPredicate_x3f_1324_ = lean_ctor_get(v___y_1292_, 6);
v_univApprox_1325_ = lean_ctor_get_uint8(v___y_1292_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1326_ = lean_ctor_get_uint8(v___y_1292_, sizeof(void*)*7 + 2);
v_cacheInferType_1327_ = lean_ctor_get_uint8(v___y_1292_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1317_);
v___x_1328_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1315_, v_keyedConfig_1317_);
lean_inc(v_customCanUnfoldPredicate_x3f_1324_);
lean_inc(v_synthPendingDepth_1323_);
lean_inc(v_defEqCtx_x3f_1322_);
lean_inc_ref(v_localInstances_1321_);
lean_inc_ref(v_lctx_1320_);
lean_inc(v_zetaDeltaSet_1319_);
v___x_1329_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1329_, 0, v___x_1328_);
lean_ctor_set(v___x_1329_, 1, v_zetaDeltaSet_1319_);
lean_ctor_set(v___x_1329_, 2, v_lctx_1320_);
lean_ctor_set(v___x_1329_, 3, v_localInstances_1321_);
lean_ctor_set(v___x_1329_, 4, v_defEqCtx_x3f_1322_);
lean_ctor_set(v___x_1329_, 5, v_synthPendingDepth_1323_);
lean_ctor_set(v___x_1329_, 6, v_customCanUnfoldPredicate_x3f_1324_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*7, v_trackZetaDelta_1318_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*7 + 1, v_univApprox_1325_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1326_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*7 + 3, v_cacheInferType_1327_);
lean_inc_ref(v_h_1291_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v_andEqs_1290_, v_h_1291_, v___x_1329_, v___y_1293_, v___y_1294_, v___y_1295_);
v___x_1330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1330_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1329_, 7);
v___y_1298_ = v___x_1330_;
goto v___jp_1297_;
}
else
{
lean_object* v___x_1331_; 
lean_inc_ref(v_h_1291_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v_andEqs_1290_, v_h_1291_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_);
v___x_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1331_, 0, _res.v0);
}
v___y_1298_ = v___x_1331_;
goto v___jp_1297_;
}
v___jp_1297_:
{
if (lean_ptr_tag(v___y_1298_) == 0)
{
lean_object* v_a_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___f_1303_; lean_object* v___x_1304_; 
v_a_1299_ = lean_ctor_get(v___y_1298_, 0);
lean_inc_n(v_a_1299_, 2);
lean_dec_ref_known(v___y_1298_, 1);
v___x_1300_ = lean_box(v___x_1286_);
v___x_1301_ = lean_box(v___x_1287_);
v___x_1302_ = lean_box(v___x_1288_);
v___f_1303_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0___boxed), 13, 6);
lean_closure_set(v___f_1303_, 0, v___x_1300_);
lean_closure_set(v___f_1303_, 1, v___x_1301_);
lean_closure_set(v___f_1303_, 2, v___x_1302_);
lean_closure_set(v___f_1303_, 3, v_xs_1289_);
lean_closure_set(v___f_1303_, 4, v_h_1291_);
lean_closure_set(v___f_1303_, 5, v_a_1299_);
v___x_1304_ = lean_infer_type(v_a_1299_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_);
if (lean_ptr_tag(v___x_1304_) == 0)
{
lean_object* v_a_1305_; lean_object* v___y_1306_; uint8_t v___y_1307_; 
v_a_1305_ = lean_ctor_get(v___x_1304_, 0);
lean_inc(v_a_1305_);
lean_dec_ref_known(v___x_1304_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_a_1305_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_);
v___y_1306_ = _res.v0;
v___y_1307_ = _res.v1;
}
if (v___y_1307_ == 0)
{
lean_object* v___x_1308_; 
v___x_1308_ = l_Lean_Expr_bindingDomain_x21(v___y_1306_);
lean_dec(v___y_1306_);
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v___x_1308_, v___f_1303_, v___x_1286_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_);
}
else
{
lean_dec_ref(v___f_1303_);
struct lean_results_1 _res = {v___y_1306_, v___y_1307_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1303_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1304_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1304_);
lean_dec_ref(v___x_1304_);
return _res;
}
}
else
{
lean_object* v_a_1311_; uint8_t v_tag_1312_; 
lean_dec_ref(v_h_1291_);
lean_dec_ref(v_xs_1289_);
v_a_1311_ = lean_ctor_get(v___y_1298_, 0);
lean_inc(v_a_1311_);
lean_dec_ref_known(v___y_1298_, 1);
v_tag_1312_ = 1;
struct lean_results_1 _res = {v_a_1311_, v_tag_1312_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1___boxed(lean_object* v___x_1332_, lean_object* v___x_1333_, lean_object* v___x_1334_, lean_object* v_xs_1335_, lean_object* v_andEqs_1336_, lean_object* v_h_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_){
_start:
{
uint8_t v___x_13411__boxed_1343_; uint8_t v___x_13412__boxed_1344_; uint8_t v___x_13413__boxed_1345_; lean_object* v_res_1346_; 
v___x_13411__boxed_1343_ = lean_unbox(v___x_1332_);
v___x_13412__boxed_1344_ = lean_unbox(v___x_1333_);
v___x_13413__boxed_1345_ = lean_unbox(v___x_1334_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1(v___x_13411__boxed_1343_, v___x_13412__boxed_1344_, v___x_13413__boxed_1345_, v_xs_1335_, v_andEqs_1336_, v_h_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_);
v_res_1346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1346_, 0, _res.v0);
}
lean_dec(v___y_1341_);
lean_dec_ref(v___y_1340_);
lean_dec(v___y_1339_);
lean_dec_ref(v___y_1338_);
return v_res_1346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0(lean_object* v_k_1347_, lean_object* v_b_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_){
_start:
{
lean_object* v___x_1354_; 
lean_inc(v___y_1352_);
lean_inc_ref(v___y_1351_);
lean_inc(v___y_1350_);
lean_inc_ref(v___y_1349_);
v___x_1354_ = lean_apply_6(v_k_1347_, v_b_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1354_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1354_);
lean_dec_ref(v___x_1354_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0___boxed(lean_object* v_k_1355_, lean_object* v_b_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
lean_object* v_res_1362_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0(v_k_1355_, v_b_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
v_res_1362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1362_, 0, _res.v0);
}
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
return v_res_1362_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(lean_object* v_name_1363_, uint8_t v_bi_1364_, lean_object* v_type_1365_, lean_object* v_k_1366_, uint8_t v_kind_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_){
_start:
{
lean_object* v___f_1373_; lean_object* v___y_1374_; uint8_t v___y_1375_; 
v___f_1373_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1373_, 0, v_k_1366_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1363_, v_bi_1364_, v_type_1365_, v___f_1373_, v_kind_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_);
v___y_1374_ = _res.v0;
v___y_1375_ = _res.v1;
}
if (v___y_1375_ == 0)
{
uint8_t v_tag_1376_; 
v_tag_1376_ = 0;
struct lean_results_1 _res = {v___y_1374_, v_tag_1376_};
return _res;
}
else
{
uint8_t v_tag_1377_; 
v_tag_1377_ = 1;
struct lean_results_1 _res = {v___y_1374_, v_tag_1377_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___boxed(lean_object* v_name_1378_, lean_object* v_bi_1379_, lean_object* v_type_1380_, lean_object* v_k_1381_, lean_object* v_kind_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
uint8_t v_bi_boxed_1388_; uint8_t v_kind_boxed_1389_; lean_object* v_res_1390_; 
v_bi_boxed_1388_ = lean_unbox(v_bi_1379_);
v_kind_boxed_1389_ = lean_unbox(v_kind_1382_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(v_name_1378_, v_bi_boxed_1388_, v_type_1380_, v_k_1381_, v_kind_boxed_1389_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_);
v_res_1390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1390_, 0, _res.v0);
}
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
lean_dec(v___y_1384_);
lean_dec_ref(v___y_1383_);
return v_res_1390_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(lean_object* v_name_1391_, lean_object* v_type_1392_, lean_object* v_k_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_){
_start:
{
uint8_t v___x_1399_; uint8_t v___x_1400_; 
v___x_1399_ = 0;
v___x_1400_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(v_name_1391_, v___x_1399_, v_type_1392_, v_k_1393_, v___x_1400_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg___boxed(lean_object* v_name_1403_, lean_object* v_type_1404_, lean_object* v_k_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_){
_start:
{
lean_object* v_res_1411_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v_name_1403_, v_type_1404_, v_k_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
v_res_1411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1411_, 0, _res.v0);
}
lean_dec(v___y_1409_);
lean_dec_ref(v___y_1408_);
lean_dec(v___y_1407_);
lean_dec_ref(v___y_1406_);
return v_res_1411_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(lean_object* v_cls_1415_, lean_object* v_msg_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v_ref_1422_; lean_object* v___y_1423_; uint8_t v___y_1424_; lean_object* v___x_1425_; lean_object* v_traceState_1426_; lean_object* v_env_1427_; lean_object* v_nextMacroScope_1428_; lean_object* v_ngen_1429_; lean_object* v_auxDeclNGen_1430_; lean_object* v_cache_1431_; lean_object* v_recordedDeps_1432_; lean_object* v_messages_1433_; lean_object* v_infoState_1434_; lean_object* v_snapshotTasks_1435_; lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1463_; 
v_ref_1422_ = lean_ctor_get(v___y_1419_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msg_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_);
v___y_1423_ = _res.v0;
v___y_1424_ = _res.v1;
}
v___x_1425_ = lean_st_ref_take(v___y_1420_);
v_traceState_1426_ = lean_ctor_get(v___x_1425_, 4);
v_env_1427_ = lean_ctor_get(v___x_1425_, 0);
v_nextMacroScope_1428_ = lean_ctor_get(v___x_1425_, 1);
v_ngen_1429_ = lean_ctor_get(v___x_1425_, 2);
v_auxDeclNGen_1430_ = lean_ctor_get(v___x_1425_, 3);
v_cache_1431_ = lean_ctor_get(v___x_1425_, 5);
v_recordedDeps_1432_ = lean_ctor_get(v___x_1425_, 6);
v_messages_1433_ = lean_ctor_get(v___x_1425_, 7);
v_infoState_1434_ = lean_ctor_get(v___x_1425_, 8);
v_snapshotTasks_1435_ = lean_ctor_get(v___x_1425_, 9);
v_isSharedCheck_1463_ = !lean_is_exclusive(v___x_1425_);
if (v_isSharedCheck_1463_ == 0)
{
v___x_1437_ = v___x_1425_;
v_isShared_1438_ = v_isSharedCheck_1463_;
goto v_resetjp_1436_;
}
else
{
lean_inc(v_snapshotTasks_1435_);
lean_inc(v_infoState_1434_);
lean_inc(v_messages_1433_);
lean_inc(v_recordedDeps_1432_);
lean_inc(v_cache_1431_);
lean_inc(v_traceState_1426_);
lean_inc(v_auxDeclNGen_1430_);
lean_inc(v_ngen_1429_);
lean_inc(v_nextMacroScope_1428_);
lean_inc(v_env_1427_);
lean_dec(v___x_1425_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1463_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
uint64_t v_tid_1439_; lean_object* v_traces_1440_; lean_object* v___x_1442_; uint8_t v_isShared_1443_; uint8_t v_isSharedCheck_1462_; 
v_tid_1439_ = lean_ctor_get_uint64(v_traceState_1426_, sizeof(void*)*1);
v_traces_1440_ = lean_ctor_get(v_traceState_1426_, 0);
v_isSharedCheck_1462_ = !lean_is_exclusive(v_traceState_1426_);
if (v_isSharedCheck_1462_ == 0)
{
v___x_1442_ = v_traceState_1426_;
v_isShared_1443_ = v_isSharedCheck_1462_;
goto v_resetjp_1441_;
}
else
{
lean_inc(v_traces_1440_);
lean_dec(v_traceState_1426_);
v___x_1442_ = lean_box(0);
v_isShared_1443_ = v_isSharedCheck_1462_;
goto v_resetjp_1441_;
}
v_resetjp_1441_:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; double v___x_1446_; uint8_t v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1455_; 
v___x_1444_ = lean_box(0);
v___x_1445_ = lean_box(0);
v___x_1446_ = lean_float_of_bits(0ULL);
v___x_1447_ = 0;
v___x_1448_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0));
v___x_1449_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1449_, 0, v_cls_1415_);
lean_ctor_set(v___x_1449_, 1, v___x_1445_);
lean_ctor_set(v___x_1449_, 2, v___x_1448_);
lean_ctor_set_float(v___x_1449_, sizeof(void*)*3, v___x_1446_);
lean_ctor_set_float(v___x_1449_, sizeof(void*)*3 + 8, v___x_1446_);
lean_ctor_set_uint8(v___x_1449_, sizeof(void*)*3 + 16, v___x_1447_);
v___x_1450_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1));
v___x_1451_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1449_);
lean_ctor_set(v___x_1451_, 1, v___y_1423_);
lean_ctor_set(v___x_1451_, 2, v___x_1450_);
lean_inc(v_ref_1422_);
v___x_1452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1452_, 0, v_ref_1422_);
lean_ctor_set(v___x_1452_, 1, v___x_1451_);
v___x_1453_ = l_Lean_PersistentArray_push___redArg(v_traces_1440_, v___x_1452_);
if (v_isShared_1443_ == 0)
{
lean_ctor_set(v___x_1442_, 0, v___x_1453_);
v___x_1455_ = v___x_1442_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v___x_1453_);
lean_ctor_set_uint64(v_reuseFailAlloc_1461_, sizeof(void*)*1, v_tid_1439_);
v___x_1455_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
lean_object* v___x_1457_; 
if (v_isShared_1438_ == 0)
{
lean_ctor_set(v___x_1437_, 4, v___x_1455_);
v___x_1457_ = v___x_1437_;
goto v_reusejp_1456_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v_env_1427_);
lean_ctor_set(v_reuseFailAlloc_1460_, 1, v_nextMacroScope_1428_);
lean_ctor_set(v_reuseFailAlloc_1460_, 2, v_ngen_1429_);
lean_ctor_set(v_reuseFailAlloc_1460_, 3, v_auxDeclNGen_1430_);
lean_ctor_set(v_reuseFailAlloc_1460_, 4, v___x_1455_);
lean_ctor_set(v_reuseFailAlloc_1460_, 5, v_cache_1431_);
lean_ctor_set(v_reuseFailAlloc_1460_, 6, v_recordedDeps_1432_);
lean_ctor_set(v_reuseFailAlloc_1460_, 7, v_messages_1433_);
lean_ctor_set(v_reuseFailAlloc_1460_, 8, v_infoState_1434_);
lean_ctor_set(v_reuseFailAlloc_1460_, 9, v_snapshotTasks_1435_);
v___x_1457_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1456_;
}
v_reusejp_1456_:
{
lean_object* v___x_1458_; uint8_t v_tag_1459_; 
v___x_1458_ = lean_st_ref_put(v___y_1420_, v___x_1457_);
v_tag_1459_ = 0;
struct lean_results_1 _res = {v___x_1444_, v_tag_1459_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___boxed(lean_object* v_cls_1464_, lean_object* v_msg_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
lean_object* v_res_1471_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_1464_, v_msg_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
v_res_1471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1471_, 0, _res.v0);
}
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec_ref(v___y_1466_);
return v_res_1471_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5(void){
_start:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1479_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__4));
v___x_1480_ = l_Lean_stringToMessageData(v___x_1479_);
return v___x_1480_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2(lean_object* v_eq_1481_, lean_object* v_andEqs_1482_, lean_object* v_xs_1483_, lean_object* v_name_1484_, lean_object* v_levelParams_1485_, lean_object* v_cls_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_){
_start:
{
lean_object* v___y_1492_; uint8_t v___y_1493_; 
lean_inc_ref(v_andEqs_1482_);
lean_inc_ref(v_eq_1481_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v_eq_1481_, v_andEqs_1482_, v___y_1489_, v___y_1490_);
v___y_1492_ = _res.v0;
v___y_1493_ = _res.v1;
}
if (v___y_1493_ == 0)
{
uint8_t v___x_1494_; uint8_t v___x_1495_; uint8_t v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___f_1500_; lean_object* v___y_1501_; uint8_t v___y_1502_; 
v___x_1494_ = 0;
v___x_1495_ = 1;
v___x_1496_ = 1;
v___x_1497_ = lean_box(v___x_1494_);
v___x_1498_ = lean_box(v___x_1495_);
v___x_1499_ = lean_box(v___x_1496_);
lean_inc_ref(v_xs_1483_);
v___f_1500_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1___boxed), 11, 5);
lean_closure_set(v___f_1500_, 0, v___x_1497_);
lean_closure_set(v___f_1500_, 1, v___x_1498_);
lean_closure_set(v___f_1500_, 2, v___x_1499_);
lean_closure_set(v___f_1500_, 3, v_xs_1483_);
lean_closure_set(v___f_1500_, 4, v_andEqs_1482_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_1483_, v___y_1492_, v___x_1494_, v___x_1495_, v___x_1495_, v___x_1496_, v___y_1487_, v___y_1488_, v___y_1489_, v___y_1490_);
v___y_1501_ = _res.v0;
v___y_1502_ = _res.v1;
}
lean_dec_ref(v_xs_1483_);
if (v___y_1502_ == 0)
{
lean_object* v___y_1504_; lean_object* v___y_1505_; lean_object* v___y_1506_; lean_object* v___y_1507_; lean_object* v_toCold_1522_; lean_object* v_options_1523_; uint8_t v_hasTrace_1524_; 
v_toCold_1522_ = lean_ctor_get(v___y_1489_, 0);
v_options_1523_ = lean_ctor_get(v_toCold_1522_, 2);
v_hasTrace_1524_ = lean_ctor_get_uint8(v_options_1523_, sizeof(void*)*1);
if (v_hasTrace_1524_ == 0)
{
lean_dec(v_cls_1486_);
v___y_1504_ = v___y_1487_;
v___y_1505_ = v___y_1488_;
v___y_1506_ = v___y_1489_;
v___y_1507_ = v___y_1490_;
goto v___jp_1503_;
}
else
{
lean_object* v_inheritedTraceOptions_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; uint8_t v___x_1528_; 
v_inheritedTraceOptions_1525_ = lean_ctor_get(v_toCold_1522_, 11);
v___x_1526_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__3));
lean_inc(v_cls_1486_);
v___x_1527_ = l_Lean_Name_append(v___x_1526_, v_cls_1486_);
v___x_1528_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1525_, v_options_1523_, v___x_1527_);
lean_dec(v___x_1527_);
if (v___x_1528_ == 0)
{
lean_dec(v_cls_1486_);
v___y_1504_ = v___y_1487_;
v___y_1505_ = v___y_1488_;
v___y_1506_ = v___y_1489_;
v___y_1507_ = v___y_1490_;
goto v___jp_1503_;
}
else
{
lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___y_1532_; uint8_t v___y_1533_; 
v___x_1529_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
lean_inc(v___y_1501_);
v___x_1530_ = l_Lean_MessageData_ofExpr(v___y_1501_);
v___x_1531_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1529_);
lean_ctor_set(v___x_1531_, 1, v___x_1530_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_1486_, v___x_1531_, v___y_1487_, v___y_1488_, v___y_1489_, v___y_1490_);
v___y_1532_ = _res.v0;
v___y_1533_ = _res.v1;
}
if (v___y_1533_ == 0)
{
lean_dec(v___y_1532_);
v___y_1504_ = v___y_1487_;
v___y_1505_ = v___y_1488_;
v___y_1506_ = v___y_1489_;
v___y_1507_ = v___y_1490_;
goto v___jp_1503_;
}
else
{
lean_dec(v___y_1501_);
lean_dec_ref(v___f_1500_);
lean_dec(v_levelParams_1485_);
lean_dec(v_name_1484_);
lean_dec_ref(v_eq_1481_);
struct lean_results_1 _res = {v___y_1532_, v___y_1533_};
return _res;
}
}
}
v___jp_1503_:
{
lean_object* v___x_1508_; lean_object* v___y_1509_; uint8_t v___y_1510_; 
v___x_1508_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1508_, v___y_1506_, v___y_1507_);
v___y_1509_ = _res.v0;
v___y_1510_ = _res.v1;
}
if (v___y_1510_ == 0)
{
lean_object* v___y_1511_; uint8_t v___y_1512_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v___y_1509_, v_eq_1481_, v___f_1500_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v___y_1511_ = _res.v0;
v___y_1512_ = _res.v1;
}
if (v___y_1512_ == 0)
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; 
lean_inc(v_name_1484_);
v___x_1513_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1513_, 0, v_name_1484_);
lean_ctor_set(v___x_1513_, 1, v_levelParams_1485_);
lean_ctor_set(v___x_1513_, 2, v___y_1501_);
v___x_1514_ = lean_box(0);
v___x_1515_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1515_, 0, v_name_1484_);
lean_ctor_set(v___x_1515_, 1, v___x_1514_);
v___x_1516_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1513_);
lean_ctor_set(v___x_1516_, 1, v___y_1511_);
lean_ctor_set(v___x_1516_, 2, v___x_1515_);
v___x_1517_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1516_);
return l_Lean_addDecl(v___x_1517_, v___x_1494_, v___y_1506_, v___y_1507_);
}
else
{
uint8_t v_tag_1520_; 
lean_dec(v___y_1501_);
lean_dec(v_levelParams_1485_);
lean_dec(v_name_1484_);
v_tag_1520_ = 1;
struct lean_results_1 _res = {v___y_1511_, v_tag_1520_};
return _res;
}
}
else
{
uint8_t v_tag_1521_; 
lean_dec(v___y_1501_);
lean_dec_ref(v___f_1500_);
lean_dec(v_levelParams_1485_);
lean_dec(v_name_1484_);
lean_dec_ref(v_eq_1481_);
v_tag_1521_ = 1;
struct lean_results_1 _res = {v___y_1509_, v_tag_1521_};
return _res;
}
}
}
else
{
uint8_t v_tag_1534_; 
lean_dec_ref(v___f_1500_);
lean_dec(v_cls_1486_);
lean_dec(v_levelParams_1485_);
lean_dec(v_name_1484_);
lean_dec_ref(v_eq_1481_);
v_tag_1534_ = 1;
struct lean_results_1 _res = {v___y_1501_, v_tag_1534_};
return _res;
}
}
else
{
uint8_t v_tag_1535_; 
lean_dec(v_cls_1486_);
lean_dec(v_levelParams_1485_);
lean_dec(v_name_1484_);
lean_dec_ref(v_xs_1483_);
lean_dec_ref(v_andEqs_1482_);
lean_dec_ref(v_eq_1481_);
v_tag_1535_ = 1;
struct lean_results_1 _res = {v___y_1492_, v_tag_1535_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___boxed(lean_object* v_eq_1536_, lean_object* v_andEqs_1537_, lean_object* v_xs_1538_, lean_object* v_name_1539_, lean_object* v_levelParams_1540_, lean_object* v_cls_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_){
_start:
{
lean_object* v_res_1547_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2(v_eq_1536_, v_andEqs_1537_, v_xs_1538_, v_name_1539_, v_levelParams_1540_, v_cls_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_);
v_res_1547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1547_, 0, _res.v0);
}
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1543_);
lean_dec_ref(v___y_1542_);
return v_res_1547_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; 
v___x_1549_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__0));
v___x_1550_ = l_Lean_stringToMessageData(v___x_1549_);
return v___x_1550_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3(void){
_start:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__2));
v___x_1553_ = l_Lean_stringToMessageData(v___x_1552_);
return v___x_1553_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3(lean_object* v_name_1554_, lean_object* v_x_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_){
_start:
{
lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; uint8_t v_tag_1566_; 
v___x_1561_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1);
v___x_1562_ = l_Lean_MessageData_ofName(v_name_1554_);
v___x_1563_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1561_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
v___x_1564_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_1565_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1565_, 0, v___x_1563_);
lean_ctor_set(v___x_1565_, 1, v___x_1564_);
v_tag_1566_ = 0;
struct lean_results_1 _res = {v___x_1565_, v_tag_1566_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___boxed(lean_object* v_name_1567_, lean_object* v_x_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_){
_start:
{
lean_object* v_res_1574_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3(v_name_1567_, v_x_1568_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_);
v_res_1574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1574_, 0, _res.v0);
}
lean_dec(v___y_1572_);
lean_dec_ref(v___y_1571_);
lean_dec(v___y_1570_);
lean_dec_ref(v___y_1569_);
lean_dec_ref(v_x_1568_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5(size_t v_sz_1575_, size_t v_i_1576_, lean_object* v_bs_1577_){
_start:
{
uint8_t v___x_1578_; 
v___x_1578_ = lean_usize_dec_lt(v_i_1576_, v_sz_1575_);
if (v___x_1578_ == 0)
{
return v_bs_1577_;
}
else
{
lean_object* v_v_1579_; lean_object* v___x_1580_; lean_object* v_bs_x27_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; size_t v___x_1586_; size_t v___x_1587_; lean_object* v___x_1588_; 
v_v_1579_ = lean_array_uget(v_bs_1577_, v_i_1576_);
v___x_1580_ = lean_unsigned_to_nat(0u);
v_bs_x27_1581_ = lean_array_uset(v_bs_1577_, v_i_1576_, v___x_1580_);
v___x_1582_ = l_Lean_Expr_fvarId_x21(v_v_1579_);
lean_dec(v_v_1579_);
v___x_1583_ = 1;
v___x_1584_ = lean_box(v___x_1583_);
v___x_1585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1582_);
lean_ctor_set(v___x_1585_, 1, v___x_1584_);
v___x_1586_ = ((size_t)1ULL);
v___x_1587_ = lean_usize_add(v_i_1576_, v___x_1586_);
v___x_1588_ = lean_array_uset(v_bs_x27_1581_, v_i_1576_, v___x_1585_);
v_i_1576_ = v___x_1587_;
v_bs_1577_ = v___x_1588_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5___boxed(lean_object* v_sz_1590_, lean_object* v_i_1591_, lean_object* v_bs_1592_){
_start:
{
size_t v_sz_boxed_1593_; size_t v_i_boxed_1594_; lean_object* v_res_1595_; 
v_sz_boxed_1593_ = lean_unbox_usize(v_sz_1590_);
lean_dec(v_sz_1590_);
v_i_boxed_1594_ = lean_unbox_usize(v_i_1591_);
lean_dec(v_i_1591_);
v_res_1595_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5(v_sz_boxed_1593_, v_i_boxed_1594_, v_bs_1592_);
return v_res_1595_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(lean_object* v_bs_1596_, lean_object* v_k_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_){
_start:
{
lean_object* v___y_1603_; uint8_t v___y_1604_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_box(0), v_bs_1596_, v_k_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_);
v___y_1603_ = _res.v0;
v___y_1604_ = _res.v1;
}
if (v___y_1604_ == 0)
{
uint8_t v_tag_1605_; 
v_tag_1605_ = 0;
struct lean_results_1 _res = {v___y_1603_, v_tag_1605_};
return _res;
}
else
{
uint8_t v_tag_1606_; 
v_tag_1606_ = 1;
struct lean_results_1 _res = {v___y_1603_, v_tag_1606_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg___boxed(lean_object* v_bs_1607_, lean_object* v_k_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_){
_start:
{
lean_object* v_res_1614_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(v_bs_1607_, v_k_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_);
v_res_1614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1614_, 0, _res.v0);
}
lean_dec(v___y_1612_);
lean_dec_ref(v___y_1611_);
lean_dec(v___y_1610_);
lean_dec_ref(v___y_1609_);
lean_dec_ref(v_bs_1607_);
return v_res_1614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(lean_object* v_bs_1615_, lean_object* v_k_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_){
_start:
{
size_t v_sz_1622_; size_t v___x_1623_; lean_object* v___x_1624_; lean_object* v___y_1625_; uint8_t v___y_1626_; 
v_sz_1622_ = lean_array_size(v_bs_1615_);
v___x_1623_ = ((size_t)0ULL);
v___x_1624_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5(v_sz_1622_, v___x_1623_, v_bs_1615_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(v___x_1624_, v_k_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_);
v___y_1625_ = _res.v0;
v___y_1626_ = _res.v1;
}
lean_dec_ref(v___x_1624_);
struct lean_results_1 _res = {v___y_1625_, v___y_1626_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg___boxed(lean_object* v_bs_1627_, lean_object* v_k_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_){
_start:
{
lean_object* v_res_1634_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_bs_1627_, v_k_1628_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_);
v_res_1634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1634_, 0, _res.v0);
}
lean_dec(v___y_1632_);
lean_dec_ref(v___y_1631_);
lean_dec(v___y_1630_);
lean_dec_ref(v___y_1629_);
return v_res_1634_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12(lean_object* v_e_1635_){
_start:
{
if (lean_ptr_tag(v_e_1635_) == 0)
{
uint8_t v___x_1636_; 
v___x_1636_ = 2;
return v___x_1636_;
}
else
{
uint8_t v___x_1637_; 
v___x_1637_ = 0;
return v___x_1637_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12___boxed(lean_object* v_e_1638_){
_start:
{
uint8_t v_res_1639_; lean_object* v_r_1640_; 
v_res_1639_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12(v_e_1638_);
lean_dec_ref(v_e_1638_);
v_r_1640_ = lean_box(v_res_1639_);
return v_r_1640_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11(size_t v_sz_1641_, size_t v_i_1642_, lean_object* v_bs_1643_){
_start:
{
uint8_t v___x_1644_; 
v___x_1644_ = lean_usize_dec_lt(v_i_1642_, v_sz_1641_);
if (v___x_1644_ == 0)
{
return v_bs_1643_;
}
else
{
lean_object* v_v_1645_; lean_object* v_msg_1646_; lean_object* v___x_1647_; lean_object* v_bs_x27_1648_; size_t v___x_1649_; size_t v___x_1650_; lean_object* v___x_1651_; 
v_v_1645_ = lean_array_uget_borrowed(v_bs_1643_, v_i_1642_);
v_msg_1646_ = lean_ctor_get(v_v_1645_, 1);
lean_inc_ref(v_msg_1646_);
v___x_1647_ = lean_unsigned_to_nat(0u);
v_bs_x27_1648_ = lean_array_uset(v_bs_1643_, v_i_1642_, v___x_1647_);
v___x_1649_ = ((size_t)1ULL);
v___x_1650_ = lean_usize_add(v_i_1642_, v___x_1649_);
v___x_1651_ = lean_array_uset(v_bs_x27_1648_, v_i_1642_, v_msg_1646_);
v_i_1642_ = v___x_1650_;
v_bs_1643_ = v___x_1651_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11___boxed(lean_object* v_sz_1653_, lean_object* v_i_1654_, lean_object* v_bs_1655_){
_start:
{
size_t v_sz_boxed_1656_; size_t v_i_boxed_1657_; lean_object* v_res_1658_; 
v_sz_boxed_1656_ = lean_unbox_usize(v_sz_1653_);
lean_dec(v_sz_1653_);
v_i_boxed_1657_ = lean_unbox_usize(v_i_1654_);
lean_dec(v_i_1654_);
v_res_1658_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11(v_sz_boxed_1656_, v_i_boxed_1657_, v_bs_1655_);
return v_res_1658_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10(lean_object* v_oldTraces_1659_, lean_object* v_data_1660_, lean_object* v_ref_1661_, lean_object* v_msg_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
lean_object* v_toCold_1668_; lean_object* v_currRecDepth_1669_; lean_object* v_ref_1670_; uint16_t v_optionFlags_1671_; uint8_t v_suppressElabErrors_1672_; uint8_t v_checkDeprecated_1673_; uint8_t v_isRecordingDeps_1674_; lean_object* v_ref_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v_traceState_1678_; lean_object* v_traces_1679_; lean_object* v___x_1680_; size_t v_sz_1681_; size_t v___x_1682_; lean_object* v___x_1683_; lean_object* v_msg_1684_; lean_object* v___y_1685_; uint8_t v___y_1686_; lean_object* v___x_1687_; lean_object* v_traceState_1688_; lean_object* v_env_1689_; lean_object* v_nextMacroScope_1690_; lean_object* v_ngen_1691_; lean_object* v_auxDeclNGen_1692_; lean_object* v_cache_1693_; lean_object* v_recordedDeps_1694_; lean_object* v_messages_1695_; lean_object* v_infoState_1696_; lean_object* v_snapshotTasks_1697_; lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1718_; 
v_toCold_1668_ = lean_ctor_get(v___y_1665_, 0);
v_currRecDepth_1669_ = lean_ctor_get(v___y_1665_, 1);
v_ref_1670_ = lean_ctor_get(v___y_1665_, 2);
v_optionFlags_1671_ = lean_ctor_get_uint16(v___y_1665_, sizeof(void*)*3);
v_suppressElabErrors_1672_ = lean_ctor_get_uint8(v___y_1665_, sizeof(void*)*3 + 2);
v_checkDeprecated_1673_ = lean_ctor_get_uint8(v___y_1665_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1674_ = lean_ctor_get_uint8(v___y_1665_, sizeof(void*)*3 + 4);
v_ref_1675_ = l_Lean_replaceRef(v_ref_1661_, v_ref_1670_);
lean_inc(v_currRecDepth_1669_);
lean_inc_ref(v_toCold_1668_);
v___x_1676_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1676_, 0, v_toCold_1668_);
lean_ctor_set(v___x_1676_, 1, v_currRecDepth_1669_);
lean_ctor_set(v___x_1676_, 2, v_ref_1675_);
lean_ctor_set_uint16(v___x_1676_, sizeof(void*)*3, v_optionFlags_1671_);
lean_ctor_set_uint8(v___x_1676_, sizeof(void*)*3 + 2, v_suppressElabErrors_1672_);
lean_ctor_set_uint8(v___x_1676_, sizeof(void*)*3 + 3, v_checkDeprecated_1673_);
lean_ctor_set_uint8(v___x_1676_, sizeof(void*)*3 + 4, v_isRecordingDeps_1674_);
v___x_1677_ = lean_st_ref_get(v___y_1666_);
v_traceState_1678_ = lean_ctor_get(v___x_1677_, 4);
lean_inc_ref(v_traceState_1678_);
lean_dec(v___x_1677_);
v_traces_1679_ = lean_ctor_get(v_traceState_1678_, 0);
lean_inc_ref(v_traces_1679_);
lean_dec_ref(v_traceState_1678_);
v___x_1680_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1679_);
lean_dec_ref(v_traces_1679_);
v_sz_1681_ = lean_array_size(v___x_1680_);
v___x_1682_ = ((size_t)0ULL);
v___x_1683_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11(v_sz_1681_, v___x_1682_, v___x_1680_);
v_msg_1684_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1684_, 0, v_data_1660_);
lean_ctor_set(v_msg_1684_, 1, v_msg_1662_);
lean_ctor_set(v_msg_1684_, 2, v___x_1683_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msg_1684_, v___y_1663_, v___y_1664_, v___x_1676_, v___y_1666_);
v___y_1685_ = _res.v0;
v___y_1686_ = _res.v1;
}
lean_dec_ref_known(v___x_1676_, 3);
v___x_1687_ = lean_st_ref_take(v___y_1666_);
v_traceState_1688_ = lean_ctor_get(v___x_1687_, 4);
v_env_1689_ = lean_ctor_get(v___x_1687_, 0);
v_nextMacroScope_1690_ = lean_ctor_get(v___x_1687_, 1);
v_ngen_1691_ = lean_ctor_get(v___x_1687_, 2);
v_auxDeclNGen_1692_ = lean_ctor_get(v___x_1687_, 3);
v_cache_1693_ = lean_ctor_get(v___x_1687_, 5);
v_recordedDeps_1694_ = lean_ctor_get(v___x_1687_, 6);
v_messages_1695_ = lean_ctor_get(v___x_1687_, 7);
v_infoState_1696_ = lean_ctor_get(v___x_1687_, 8);
v_snapshotTasks_1697_ = lean_ctor_get(v___x_1687_, 9);
v_isSharedCheck_1718_ = !lean_is_exclusive(v___x_1687_);
if (v_isSharedCheck_1718_ == 0)
{
v___x_1699_ = v___x_1687_;
v_isShared_1700_ = v_isSharedCheck_1718_;
goto v_resetjp_1698_;
}
else
{
lean_inc(v_snapshotTasks_1697_);
lean_inc(v_infoState_1696_);
lean_inc(v_messages_1695_);
lean_inc(v_recordedDeps_1694_);
lean_inc(v_cache_1693_);
lean_inc(v_traceState_1688_);
lean_inc(v_auxDeclNGen_1692_);
lean_inc(v_ngen_1691_);
lean_inc(v_nextMacroScope_1690_);
lean_inc(v_env_1689_);
lean_dec(v___x_1687_);
v___x_1699_ = lean_box(0);
v_isShared_1700_ = v_isSharedCheck_1718_;
goto v_resetjp_1698_;
}
v_resetjp_1698_:
{
uint64_t v_tid_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1716_; 
v_tid_1701_ = lean_ctor_get_uint64(v_traceState_1688_, sizeof(void*)*1);
v_isSharedCheck_1716_ = !lean_is_exclusive(v_traceState_1688_);
if (v_isSharedCheck_1716_ == 0)
{
lean_object* v_unused_1717_; 
v_unused_1717_ = lean_ctor_get(v_traceState_1688_, 0);
lean_dec(v_unused_1717_);
v___x_1703_ = v_traceState_1688_;
v_isShared_1704_ = v_isSharedCheck_1716_;
goto v_resetjp_1702_;
}
else
{
lean_dec(v_traceState_1688_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1716_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1709_; 
v___x_1705_ = lean_box(0);
v___x_1706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1706_, 0, v_ref_1661_);
lean_ctor_set(v___x_1706_, 1, v___y_1685_);
v___x_1707_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1659_, v___x_1706_);
if (v_isShared_1704_ == 0)
{
lean_ctor_set(v___x_1703_, 0, v___x_1707_);
v___x_1709_ = v___x_1703_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1715_; 
v_reuseFailAlloc_1715_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1715_, 0, v___x_1707_);
lean_ctor_set_uint64(v_reuseFailAlloc_1715_, sizeof(void*)*1, v_tid_1701_);
v___x_1709_ = v_reuseFailAlloc_1715_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
lean_object* v___x_1711_; 
if (v_isShared_1700_ == 0)
{
lean_ctor_set(v___x_1699_, 4, v___x_1709_);
v___x_1711_ = v___x_1699_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_env_1689_);
lean_ctor_set(v_reuseFailAlloc_1714_, 1, v_nextMacroScope_1690_);
lean_ctor_set(v_reuseFailAlloc_1714_, 2, v_ngen_1691_);
lean_ctor_set(v_reuseFailAlloc_1714_, 3, v_auxDeclNGen_1692_);
lean_ctor_set(v_reuseFailAlloc_1714_, 4, v___x_1709_);
lean_ctor_set(v_reuseFailAlloc_1714_, 5, v_cache_1693_);
lean_ctor_set(v_reuseFailAlloc_1714_, 6, v_recordedDeps_1694_);
lean_ctor_set(v_reuseFailAlloc_1714_, 7, v_messages_1695_);
lean_ctor_set(v_reuseFailAlloc_1714_, 8, v_infoState_1696_);
lean_ctor_set(v_reuseFailAlloc_1714_, 9, v_snapshotTasks_1697_);
v___x_1711_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
lean_object* v___x_1712_; uint8_t v_tag_1713_; 
v___x_1712_ = lean_st_ref_put(v___y_1666_, v___x_1711_);
v_tag_1713_ = 0;
struct lean_results_1 _res = {v___x_1705_, v_tag_1713_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10___boxed(lean_object* v_oldTraces_1719_, lean_object* v_data_1720_, lean_object* v_ref_1721_, lean_object* v_msg_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_){
_start:
{
lean_object* v_res_1728_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10(v_oldTraces_1719_, v_data_1720_, v_ref_1721_, v_msg_1722_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_);
v_res_1728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1728_, 0, _res.v0);
}
lean_dec(v___y_1726_);
lean_dec_ref(v___y_1725_);
lean_dec(v___y_1724_);
lean_dec_ref(v___y_1723_);
return v_res_1728_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(lean_object* v_x_1729_){
_start:
{
if (lean_ptr_tag(v_x_1729_) == 0)
{
lean_object* v_a_1731_; uint8_t v_tag_1732_; 
v_a_1731_ = lean_ctor_get(v_x_1729_, 0);
v_tag_1732_ = 1;
lean_inc(v_a_1731_);
struct lean_results_1 _res = {v_a_1731_, v_tag_1732_};
return _res;
}
else
{
lean_object* v_a_1733_; uint8_t v_tag_1734_; 
v_a_1733_ = lean_ctor_get(v_x_1729_, 0);
v_tag_1734_ = 0;
lean_inc(v_a_1733_);
struct lean_results_1 _res = {v_a_1733_, v_tag_1734_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg___boxed(lean_object* v_x_1735_, lean_object* v___y_1736_){
_start:
{
lean_object* v_res_1737_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_x_1735_);
v_res_1737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1737_, 0, _res.v0);
}
lean_dec_ref(v_x_1735_);
return v_res_1737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(lean_object* v_opts_1738_, lean_object* v_opt_1739_){
_start:
{
lean_object* v_name_1740_; lean_object* v_defValue_1741_; lean_object* v_map_1742_; lean_object* v___x_1743_; 
v_name_1740_ = lean_ctor_get(v_opt_1739_, 0);
v_defValue_1741_ = lean_ctor_get(v_opt_1739_, 1);
v_map_1742_ = lean_ctor_get(v_opts_1738_, 0);
v___x_1743_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1742_, v_name_1740_);
if (!lean_is_scalar(v___x_1743_))
{
lean_object* v_val_1744_; 
v_val_1744_ = lean_ctor_get(v___x_1743_, 0);
lean_inc(v_val_1744_);
lean_dec_ref_known(v___x_1743_, 1);
if (lean_obj_tag(v_val_1744_) == 3)
{
lean_object* v_v_1745_; 
v_v_1745_ = lean_ctor_get(v_val_1744_, 0);
lean_inc(v_v_1745_);
lean_dec_ref_known(v_val_1744_, 1);
return v_v_1745_;
}
else
{
lean_dec(v_val_1744_);
lean_inc(v_defValue_1741_);
return v_defValue_1741_;
}
}
else
{
lean_inc(v_defValue_1741_);
return v_defValue_1741_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13___boxed(lean_object* v_opts_1746_, lean_object* v_opt_1747_){
_start:
{
lean_object* v_res_1748_; 
v_res_1748_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(v_opts_1746_, v_opt_1747_);
lean_dec_ref(v_opt_1747_);
lean_dec_ref(v_opts_1746_);
return v_res_1748_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1(void){
_start:
{
lean_object* v___x_1750_; lean_object* v___x_1751_; 
v___x_1750_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__0));
v___x_1751_ = l_Lean_stringToMessageData(v___x_1750_);
return v___x_1751_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(lean_object* v_cls_1752_, uint8_t v_collapsed_1753_, lean_object* v_tag_1754_, lean_object* v_opts_1755_, uint8_t v_clsEnabled_1756_, lean_object* v_oldTraces_1757_, lean_object* v_msg_1758_, lean_object* v_resStartStop_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_){
_start:
{
lean_object* v_fst_1765_; lean_object* v_snd_1766_; lean_object* v___y_1768_; lean_object* v___y_1769_; lean_object* v_data_1770_; lean_object* v_fst_1775_; lean_object* v_snd_1776_; lean_object* v___x_1777_; uint8_t v___x_1778_; lean_object* v___y_1780_; lean_object* v_a_1781_; uint8_t v___y_1796_; double v___y_1829_; 
v_fst_1765_ = lean_ctor_get(v_resStartStop_1759_, 0);
lean_inc(v_fst_1765_);
v_snd_1766_ = lean_ctor_get(v_resStartStop_1759_, 1);
lean_inc(v_snd_1766_);
lean_dec_ref(v_resStartStop_1759_);
v_fst_1775_ = lean_ctor_get(v_snd_1766_, 0);
lean_inc(v_fst_1775_);
v_snd_1776_ = lean_ctor_get(v_snd_1766_, 1);
lean_inc(v_snd_1776_);
lean_dec(v_snd_1766_);
v___x_1777_ = l_Lean_trace_profiler;
v___x_1778_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_opts_1755_, v___x_1777_);
if (v___x_1778_ == 0)
{
v___y_1796_ = v___x_1778_;
goto v___jp_1795_;
}
else
{
lean_object* v___x_1834_; uint8_t v___x_1835_; 
v___x_1834_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1835_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_opts_1755_, v___x_1834_);
if (v___x_1835_ == 0)
{
lean_object* v___x_1836_; lean_object* v___x_1837_; double v___x_1838_; double v___x_1839_; double v___x_1840_; 
v___x_1836_ = l_Lean_trace_profiler_threshold;
v___x_1837_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(v_opts_1755_, v___x_1836_);
v___x_1838_ = lean_float_of_nat(v___x_1837_);
lean_dec(v___x_1837_);
v___x_1839_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1840_ = lean_float_div(v___x_1838_, v___x_1839_);
v___y_1829_ = v___x_1840_;
goto v___jp_1828_;
}
else
{
lean_object* v___x_1841_; lean_object* v___x_1842_; double v___x_1843_; 
v___x_1841_ = l_Lean_trace_profiler_threshold;
v___x_1842_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(v_opts_1755_, v___x_1841_);
v___x_1843_ = lean_float_of_nat(v___x_1842_);
lean_dec(v___x_1842_);
v___y_1829_ = v___x_1843_;
goto v___jp_1828_;
}
}
v___jp_1767_:
{
lean_object* v___y_1771_; uint8_t v___y_1772_; 
lean_inc(v___y_1768_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10(v_oldTraces_1757_, v_data_1770_, v___y_1768_, v___y_1769_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_);
v___y_1771_ = _res.v0;
v___y_1772_ = _res.v1;
}
if (v___y_1772_ == 0)
{
lean_object* v___y_1773_; uint8_t v___y_1774_; 
lean_dec(v___y_1771_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_fst_1765_);
v___y_1773_ = _res.v0;
v___y_1774_ = _res.v1;
}
lean_dec(v_fst_1765_);
struct lean_results_1 _res = {v___y_1773_, v___y_1774_};
return _res;
}
else
{
lean_dec(v_fst_1765_);
struct lean_results_1 _res = {v___y_1771_, v___y_1772_};
return _res;
}
}
v___jp_1779_:
{
uint8_t v_result_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; double v___x_1785_; lean_object* v_data_1786_; 
v_result_1782_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12(v_fst_1765_);
v___x_1783_ = lean_box(v_result_1782_);
v___x_1784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1784_, 0, v___x_1783_);
v___x_1785_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1754_);
lean_inc_ref(v___x_1784_);
lean_inc(v_cls_1752_);
v_data_1786_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1786_, 0, v_cls_1752_);
lean_ctor_set(v_data_1786_, 1, v___x_1784_);
lean_ctor_set(v_data_1786_, 2, v_tag_1754_);
lean_ctor_set_float(v_data_1786_, sizeof(void*)*3, v___x_1785_);
lean_ctor_set_float(v_data_1786_, sizeof(void*)*3 + 8, v___x_1785_);
lean_ctor_set_uint8(v_data_1786_, sizeof(void*)*3 + 16, v_collapsed_1753_);
if (v___x_1778_ == 0)
{
lean_dec_ref_known(v___x_1784_, 1);
lean_dec(v_snd_1776_);
lean_dec(v_fst_1775_);
lean_dec_ref(v_tag_1754_);
lean_dec(v_cls_1752_);
v___y_1768_ = v___y_1780_;
v___y_1769_ = v_a_1781_;
v_data_1770_ = v_data_1786_;
goto v___jp_1767_;
}
else
{
lean_object* v_data_1787_; double v___x_1788_; double v___x_1789_; 
lean_dec_ref_known(v_data_1786_, 3);
v_data_1787_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1787_, 0, v_cls_1752_);
lean_ctor_set(v_data_1787_, 1, v___x_1784_);
lean_ctor_set(v_data_1787_, 2, v_tag_1754_);
v___x_1788_ = lean_unbox_float(v_fst_1775_);
lean_dec(v_fst_1775_);
lean_ctor_set_float(v_data_1787_, sizeof(void*)*3, v___x_1788_);
v___x_1789_ = lean_unbox_float(v_snd_1776_);
lean_dec(v_snd_1776_);
lean_ctor_set_float(v_data_1787_, sizeof(void*)*3 + 8, v___x_1789_);
lean_ctor_set_uint8(v_data_1787_, sizeof(void*)*3 + 16, v_collapsed_1753_);
v___y_1768_ = v___y_1780_;
v___y_1769_ = v_a_1781_;
v_data_1770_ = v_data_1787_;
goto v___jp_1767_;
}
}
v___jp_1790_:
{
lean_object* v_ref_1791_; lean_object* v___x_1792_; 
v_ref_1791_ = lean_ctor_get(v___y_1762_, 2);
lean_inc(v___y_1763_);
lean_inc_ref(v___y_1762_);
lean_inc(v___y_1761_);
lean_inc_ref(v___y_1760_);
lean_inc(v_fst_1765_);
v___x_1792_ = lean_apply_6(v_msg_1758_, v_fst_1765_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, lean_box(0));
if (lean_ptr_tag(v___x_1792_) == 0)
{
lean_object* v_a_1793_; 
v_a_1793_ = lean_ctor_get(v___x_1792_, 0);
lean_inc(v_a_1793_);
lean_dec_ref_known(v___x_1792_, 1);
v___y_1780_ = v_ref_1791_;
v_a_1781_ = v_a_1793_;
goto v___jp_1779_;
}
else
{
lean_object* v___x_1794_; 
lean_dec_ref_known(v___x_1792_, 1);
v___x_1794_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1);
v___y_1780_ = v_ref_1791_;
v_a_1781_ = v___x_1794_;
goto v___jp_1779_;
}
}
v___jp_1795_:
{
if (v_clsEnabled_1756_ == 0)
{
if (v___y_1796_ == 0)
{
lean_object* v___x_1797_; lean_object* v_traceState_1798_; lean_object* v_env_1799_; lean_object* v_nextMacroScope_1800_; lean_object* v_ngen_1801_; lean_object* v_auxDeclNGen_1802_; lean_object* v_cache_1803_; lean_object* v_recordedDeps_1804_; lean_object* v_messages_1805_; lean_object* v_infoState_1806_; lean_object* v_snapshotTasks_1807_; lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1827_; 
lean_dec(v_snd_1776_);
lean_dec(v_fst_1775_);
lean_dec_ref(v_msg_1758_);
lean_dec_ref(v_tag_1754_);
lean_dec(v_cls_1752_);
v___x_1797_ = lean_st_ref_take(v___y_1763_);
v_traceState_1798_ = lean_ctor_get(v___x_1797_, 4);
v_env_1799_ = lean_ctor_get(v___x_1797_, 0);
v_nextMacroScope_1800_ = lean_ctor_get(v___x_1797_, 1);
v_ngen_1801_ = lean_ctor_get(v___x_1797_, 2);
v_auxDeclNGen_1802_ = lean_ctor_get(v___x_1797_, 3);
v_cache_1803_ = lean_ctor_get(v___x_1797_, 5);
v_recordedDeps_1804_ = lean_ctor_get(v___x_1797_, 6);
v_messages_1805_ = lean_ctor_get(v___x_1797_, 7);
v_infoState_1806_ = lean_ctor_get(v___x_1797_, 8);
v_snapshotTasks_1807_ = lean_ctor_get(v___x_1797_, 9);
v_isSharedCheck_1827_ = !lean_is_exclusive(v___x_1797_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1809_ = v___x_1797_;
v_isShared_1810_ = v_isSharedCheck_1827_;
goto v_resetjp_1808_;
}
else
{
lean_inc(v_snapshotTasks_1807_);
lean_inc(v_infoState_1806_);
lean_inc(v_messages_1805_);
lean_inc(v_recordedDeps_1804_);
lean_inc(v_cache_1803_);
lean_inc(v_traceState_1798_);
lean_inc(v_auxDeclNGen_1802_);
lean_inc(v_ngen_1801_);
lean_inc(v_nextMacroScope_1800_);
lean_inc(v_env_1799_);
lean_dec(v___x_1797_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1827_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
uint64_t v_tid_1811_; lean_object* v_traces_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1826_; 
v_tid_1811_ = lean_ctor_get_uint64(v_traceState_1798_, sizeof(void*)*1);
v_traces_1812_ = lean_ctor_get(v_traceState_1798_, 0);
v_isSharedCheck_1826_ = !lean_is_exclusive(v_traceState_1798_);
if (v_isSharedCheck_1826_ == 0)
{
v___x_1814_ = v_traceState_1798_;
v_isShared_1815_ = v_isSharedCheck_1826_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_traces_1812_);
lean_dec(v_traceState_1798_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1826_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___x_1816_; lean_object* v___x_1818_; 
v___x_1816_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1757_, v_traces_1812_);
lean_dec_ref(v_traces_1812_);
if (v_isShared_1815_ == 0)
{
lean_ctor_set(v___x_1814_, 0, v___x_1816_);
v___x_1818_ = v___x_1814_;
goto v_reusejp_1817_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v___x_1816_);
lean_ctor_set_uint64(v_reuseFailAlloc_1825_, sizeof(void*)*1, v_tid_1811_);
v___x_1818_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1817_;
}
v_reusejp_1817_:
{
lean_object* v___x_1820_; 
if (v_isShared_1810_ == 0)
{
lean_ctor_set(v___x_1809_, 4, v___x_1818_);
v___x_1820_ = v___x_1809_;
goto v_reusejp_1819_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v_env_1799_);
lean_ctor_set(v_reuseFailAlloc_1824_, 1, v_nextMacroScope_1800_);
lean_ctor_set(v_reuseFailAlloc_1824_, 2, v_ngen_1801_);
lean_ctor_set(v_reuseFailAlloc_1824_, 3, v_auxDeclNGen_1802_);
lean_ctor_set(v_reuseFailAlloc_1824_, 4, v___x_1818_);
lean_ctor_set(v_reuseFailAlloc_1824_, 5, v_cache_1803_);
lean_ctor_set(v_reuseFailAlloc_1824_, 6, v_recordedDeps_1804_);
lean_ctor_set(v_reuseFailAlloc_1824_, 7, v_messages_1805_);
lean_ctor_set(v_reuseFailAlloc_1824_, 8, v_infoState_1806_);
lean_ctor_set(v_reuseFailAlloc_1824_, 9, v_snapshotTasks_1807_);
v___x_1820_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1819_;
}
v_reusejp_1819_:
{
lean_object* v___x_1821_; lean_object* v___y_1822_; uint8_t v___y_1823_; 
v___x_1821_ = lean_st_ref_put(v___y_1763_, v___x_1820_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_fst_1765_);
v___y_1822_ = _res.v0;
v___y_1823_ = _res.v1;
}
lean_dec(v_fst_1765_);
struct lean_results_1 _res = {v___y_1822_, v___y_1823_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1790_;
}
}
else
{
goto v___jp_1790_;
}
}
v___jp_1828_:
{
double v___x_1830_; double v___x_1831_; double v___x_1832_; uint8_t v___x_1833_; 
v___x_1830_ = lean_unbox_float(v_snd_1776_);
v___x_1831_ = lean_unbox_float(v_fst_1775_);
v___x_1832_ = lean_float_sub(v___x_1830_, v___x_1831_);
v___x_1833_ = lean_float_decLt(v___y_1829_, v___x_1832_);
v___y_1796_ = v___x_1833_;
goto v___jp_1795_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___boxed(lean_object* v_cls_1844_, lean_object* v_collapsed_1845_, lean_object* v_tag_1846_, lean_object* v_opts_1847_, lean_object* v_clsEnabled_1848_, lean_object* v_oldTraces_1849_, lean_object* v_msg_1850_, lean_object* v_resStartStop_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_){
_start:
{
uint8_t v_collapsed_boxed_1857_; uint8_t v_clsEnabled_boxed_1858_; lean_object* v_res_1859_; 
v_collapsed_boxed_1857_ = lean_unbox(v_collapsed_1845_);
v_clsEnabled_boxed_1858_ = lean_unbox(v_clsEnabled_1848_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_1844_, v_collapsed_boxed_1857_, v_tag_1846_, v_opts_1847_, v_clsEnabled_boxed_1858_, v_oldTraces_1849_, v_msg_1850_, v_resStartStop_1851_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_);
v_res_1859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1859_, 0, _res.v0);
}
lean_dec(v___y_1855_);
lean_dec_ref(v___y_1854_);
lean_dec(v___y_1853_);
lean_dec_ref(v___y_1852_);
lean_dec_ref(v_opts_1847_);
return v_res_1859_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3(void){
_start:
{
lean_object* v_cls_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; 
v_cls_1865_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_1866_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__3));
v___x_1867_ = l_Lean_Name_append(v___x_1866_, v_cls_1865_);
return v___x_1867_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem(lean_object* v_ctorVal_1868_, lean_object* v_xs_1869_, lean_object* v_eq_1870_, lean_object* v_andEqs_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_){
_start:
{
lean_object* v_toConstantVal_1877_; lean_object* v_toCold_1878_; lean_object* v_options_1879_; lean_object* v_name_1880_; lean_object* v_levelParams_1881_; lean_object* v_inheritedTraceOptions_1882_; uint8_t v_hasTrace_1883_; lean_object* v_name_1884_; lean_object* v_cls_1885_; lean_object* v___f_1886_; 
v_toConstantVal_1877_ = lean_ctor_get(v_ctorVal_1868_, 0);
lean_inc_ref(v_toConstantVal_1877_);
lean_dec_ref(v_ctorVal_1868_);
v_toCold_1878_ = lean_ctor_get(v_a_1874_, 0);
v_options_1879_ = lean_ctor_get(v_toCold_1878_, 2);
v_name_1880_ = lean_ctor_get(v_toConstantVal_1877_, 0);
lean_inc(v_name_1880_);
v_levelParams_1881_ = lean_ctor_get(v_toConstantVal_1877_, 1);
lean_inc(v_levelParams_1881_);
lean_dec_ref(v_toConstantVal_1877_);
v_inheritedTraceOptions_1882_ = lean_ctor_get(v_toCold_1878_, 11);
v_hasTrace_1883_ = lean_ctor_get_uint8(v_options_1879_, sizeof(void*)*1);
v_name_1884_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_1880_);
v_cls_1885_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
lean_inc(v_name_1884_);
lean_inc_ref(v_xs_1869_);
v___f_1886_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___boxed), 11, 6);
lean_closure_set(v___f_1886_, 0, v_eq_1870_);
lean_closure_set(v___f_1886_, 1, v_andEqs_1871_);
lean_closure_set(v___f_1886_, 2, v_xs_1869_);
lean_closure_set(v___f_1886_, 3, v_name_1884_);
lean_closure_set(v___f_1886_, 4, v_levelParams_1881_);
lean_closure_set(v___f_1886_, 5, v_cls_1885_);
if (v_hasTrace_1883_ == 0)
{
lean_dec(v_name_1884_);
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_1869_, v___f_1886_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_);
}
else
{
lean_object* v___f_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; uint8_t v___x_1892_; lean_object* v___y_1894_; lean_object* v___y_1895_; lean_object* v_a_1896_; lean_object* v___y_1910_; lean_object* v___y_1911_; lean_object* v_a_1912_; 
v___f_1889_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___boxed), 7, 1);
lean_closure_set(v___f_1889_, 0, v_name_1884_);
v___x_1890_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0));
v___x_1891_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3);
v___x_1892_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1882_, v_options_1879_, v___x_1891_);
if (v___x_1892_ == 0)
{
lean_object* v___x_1937_; uint8_t v___x_1938_; 
v___x_1937_ = l_Lean_trace_profiler;
v___x_1938_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_1879_, v___x_1937_);
if (v___x_1938_ == 0)
{
lean_dec_ref(v___f_1889_);
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_1869_, v___f_1886_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_);
}
else
{
goto v___jp_1922_;
}
}
else
{
goto v___jp_1922_;
}
v___jp_1893_:
{
lean_object* v___x_1897_; double v___x_1898_; double v___x_1899_; double v___x_1900_; double v___x_1901_; double v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; 
v___x_1897_ = lean_io_mono_nanos_now();
v___x_1898_ = lean_float_of_nat(v___y_1894_);
lean_dec(v___y_1894_);
v___x_1899_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1900_ = lean_float_div(v___x_1898_, v___x_1899_);
v___x_1901_ = lean_float_of_nat(v___x_1897_);
lean_dec(v___x_1897_);
v___x_1902_ = lean_float_div(v___x_1901_, v___x_1899_);
v___x_1903_ = lean_box_float(v___x_1900_);
v___x_1904_ = lean_box_float(v___x_1902_);
v___x_1905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1905_, 0, v___x_1903_);
lean_ctor_set(v___x_1905_, 1, v___x_1904_);
v___x_1906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1906_, 0, v_a_1896_);
lean_ctor_set(v___x_1906_, 1, v___x_1905_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_1885_, v_hasTrace_1883_, v___x_1890_, v_options_1879_, v___x_1892_, v___y_1895_, v___f_1889_, v___x_1906_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_);
}
v___jp_1909_:
{
lean_object* v___x_1913_; double v___x_1914_; double v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
v___x_1913_ = lean_io_get_num_heartbeats();
v___x_1914_ = lean_float_of_nat(v___y_1911_);
lean_dec(v___y_1911_);
v___x_1915_ = lean_float_of_nat(v___x_1913_);
lean_dec(v___x_1913_);
v___x_1916_ = lean_box_float(v___x_1914_);
v___x_1917_ = lean_box_float(v___x_1915_);
v___x_1918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1916_);
lean_ctor_set(v___x_1918_, 1, v___x_1917_);
v___x_1919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1919_, 0, v_a_1912_);
lean_ctor_set(v___x_1919_, 1, v___x_1918_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_1885_, v_hasTrace_1883_, v___x_1890_, v_options_1879_, v___x_1892_, v___y_1910_, v___f_1889_, v___x_1919_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_);
}
v___jp_1922_:
{
lean_object* v___y_1923_; uint8_t v___y_1924_; lean_object* v___x_1925_; uint8_t v___x_1926_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v_a_1875_);
v___y_1923_ = _res.v0;
v___y_1924_ = _res.v1;
}
v___x_1925_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1926_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_1879_, v___x_1925_);
if (v___x_1926_ == 0)
{
lean_object* v___x_1927_; lean_object* v___y_1928_; uint8_t v___y_1929_; 
v___x_1927_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_1869_, v___f_1886_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_);
v___y_1928_ = _res.v0;
v___y_1929_ = _res.v1;
}
if (v___y_1929_ == 0)
{
lean_object* v___x_1930_; 
v___x_1930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1930_, 0, v___y_1928_);
v___y_1894_ = v___x_1927_;
v___y_1895_ = v___y_1923_;
v_a_1896_ = v___x_1930_;
goto v___jp_1893_;
}
else
{
lean_object* v___x_1931_; 
v___x_1931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1931_, 0, v___y_1928_);
v___y_1894_ = v___x_1927_;
v___y_1895_ = v___y_1923_;
v_a_1896_ = v___x_1931_;
goto v___jp_1893_;
}
}
else
{
lean_object* v___x_1932_; lean_object* v___y_1933_; uint8_t v___y_1934_; 
v___x_1932_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_1869_, v___f_1886_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_);
v___y_1933_ = _res.v0;
v___y_1934_ = _res.v1;
}
if (v___y_1934_ == 0)
{
lean_object* v___x_1935_; 
v___x_1935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1935_, 0, v___y_1933_);
v___y_1910_ = v___y_1923_;
v___y_1911_ = v___x_1932_;
v_a_1912_ = v___x_1935_;
goto v___jp_1909_;
}
else
{
lean_object* v___x_1936_; 
v___x_1936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1936_, 0, v___y_1933_);
v___y_1910_ = v___y_1923_;
v___y_1911_ = v___x_1932_;
v_a_1912_ = v___x_1936_;
goto v___jp_1909_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___boxed(lean_object* v_ctorVal_1941_, lean_object* v_xs_1942_, lean_object* v_eq_1943_, lean_object* v_andEqs_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_){
_start:
{
lean_object* v_res_1950_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem(v_ctorVal_1941_, v_xs_1942_, v_eq_1943_, v_andEqs_1944_, v_a_1945_, v_a_1946_, v_a_1947_, v_a_1948_);
v_res_1950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1950_, 0, _res.v0);
}
lean_dec(v_a_1948_);
lean_dec_ref(v_a_1947_);
lean_dec(v_a_1946_);
lean_dec_ref(v_a_1945_);
return v_res_1950_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2(lean_object* v_00_u03b1_1951_, lean_object* v_name_1952_, uint8_t v_bi_1953_, lean_object* v_type_1954_, lean_object* v_k_1955_, uint8_t v_kind_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(v_name_1952_, v_bi_1953_, v_type_1954_, v_k_1955_, v_kind_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___boxed(lean_object* v_00_u03b1_1964_, lean_object* v_name_1965_, lean_object* v_bi_1966_, lean_object* v_type_1967_, lean_object* v_k_1968_, lean_object* v_kind_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_){
_start:
{
uint8_t v_bi_boxed_1975_; uint8_t v_kind_boxed_1976_; lean_object* v_res_1977_; 
v_bi_boxed_1975_ = lean_unbox(v_bi_1966_);
v_kind_boxed_1976_ = lean_unbox(v_kind_1969_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2(v_00_u03b1_1964_, v_name_1965_, v_bi_boxed_1975_, v_type_1967_, v_k_1968_, v_kind_boxed_1976_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_);
v_res_1977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1977_, 0, _res.v0);
}
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
lean_dec(v___y_1971_);
lean_dec_ref(v___y_1970_);
return v_res_1977_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2(lean_object* v_00_u03b1_1978_, lean_object* v_name_1979_, lean_object* v_type_1980_, lean_object* v_k_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v_name_1979_, v_type_1980_, v_k_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___boxed(lean_object* v_00_u03b1_1989_, lean_object* v_name_1990_, lean_object* v_type_1991_, lean_object* v_k_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_){
_start:
{
lean_object* v_res_1998_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2(v_00_u03b1_1989_, v_name_1990_, v_type_1991_, v_k_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v_res_1998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1998_, 0, _res.v0);
}
lean_dec(v___y_1996_);
lean_dec_ref(v___y_1995_);
lean_dec(v___y_1994_);
lean_dec_ref(v___y_1993_);
return v_res_1998_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6(lean_object* v_00_u03b1_1999_, lean_object* v_bs_2000_, lean_object* v_k_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_){
_start:
{
return l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(v_bs_2000_, v_k_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___boxed(lean_object* v_00_u03b1_2009_, lean_object* v_bs_2010_, lean_object* v_k_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_){
_start:
{
lean_object* v_res_2017_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6(v_00_u03b1_2009_, v_bs_2010_, v_k_2011_, v___y_2012_, v___y_2013_, v___y_2014_, v___y_2015_);
v_res_2017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2017_, 0, _res.v0);
}
lean_dec(v___y_2015_);
lean_dec_ref(v___y_2014_);
lean_dec(v___y_2013_);
lean_dec_ref(v___y_2012_);
lean_dec_ref(v_bs_2010_);
return v_res_2017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4(lean_object* v_00_u03b1_2018_, lean_object* v_bs_2019_, lean_object* v_k_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_){
_start:
{
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_bs_2019_, v_k_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___boxed(lean_object* v_00_u03b1_2028_, lean_object* v_bs_2029_, lean_object* v_k_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_){
_start:
{
lean_object* v_res_2036_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4(v_00_u03b1_2028_, v_bs_2029_, v_k_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_);
v_res_2036_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2036_, 0, _res.v0);
}
lean_dec(v___y_2034_);
lean_dec_ref(v___y_2033_);
lean_dec(v___y_2032_);
lean_dec_ref(v___y_2031_);
return v_res_2036_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11(lean_object* v_00_u03b1_2037_, lean_object* v_x_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_x_2038_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___boxed(lean_object* v_00_u03b1_2046_, lean_object* v_x_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_){
_start:
{
lean_object* v_res_2053_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11(v_00_u03b1_2046_, v_x_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_);
v_res_2053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2053_, 0, _res.v0);
}
lean_dec(v___y_2051_);
lean_dec_ref(v___y_2050_);
lean_dec(v___y_2049_);
lean_dec_ref(v___y_2048_);
lean_dec_ref(v_x_2047_);
return v_res_2053_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(lean_object* v_range_2054_, lean_object* v_b_2055_, lean_object* v_i_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_){
_start:
{
lean_object* v_stop_2062_; lean_object* v_step_2063_; uint8_t v___x_2064_; 
v_stop_2062_ = lean_ctor_get(v_range_2054_, 1);
v_step_2063_ = lean_ctor_get(v_range_2054_, 2);
v___x_2064_ = lean_nat_dec_lt(v_i_2056_, v_stop_2062_);
if (v___x_2064_ == 0)
{
uint8_t v_tag_2065_; 
lean_dec(v_i_2056_);
v_tag_2065_ = 0;
struct lean_results_1 _res = {v_b_2055_, v_tag_2065_};
return _res;
}
else
{
lean_object* v_fst_2066_; lean_object* v_snd_2067_; lean_object* v___x_2069_; uint8_t v_isShared_2070_; uint8_t v_isSharedCheck_2085_; 
v_fst_2066_ = lean_ctor_get(v_b_2055_, 0);
v_snd_2067_ = lean_ctor_get(v_b_2055_, 1);
v_isSharedCheck_2085_ = !lean_is_exclusive(v_b_2055_);
if (v_isSharedCheck_2085_ == 0)
{
v___x_2069_ = v_b_2055_;
v_isShared_2070_ = v_isSharedCheck_2085_;
goto v_resetjp_2068_;
}
else
{
lean_inc(v_snd_2067_);
lean_inc(v_fst_2066_);
lean_dec(v_b_2055_);
v___x_2069_ = lean_box(0);
v_isShared_2070_ = v_isSharedCheck_2085_;
goto v_resetjp_2068_;
}
v_resetjp_2068_:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___y_2075_; uint8_t v___y_2076_; 
v___x_2071_ = lean_unsigned_to_nat(0u);
v___x_2072_ = lean_unsigned_to_nat(1u);
v___x_2073_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__1));
lean_inc(v_snd_2067_);
v___x_2074_ = l_Lean_mkProj(v___x_2073_, v___x_2071_, v_snd_2067_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongr(v_fst_2066_, v___x_2074_, v___y_2057_, v___y_2058_, v___y_2059_, v___y_2060_);
v___y_2075_ = _res.v0;
v___y_2076_ = _res.v1;
}
if (v___y_2076_ == 0)
{
lean_object* v___x_2077_; lean_object* v___x_2079_; 
v___x_2077_ = l_Lean_mkProj(v___x_2073_, v___x_2072_, v_snd_2067_);
if (v_isShared_2070_ == 0)
{
lean_ctor_set(v___x_2069_, 1, v___x_2077_);
lean_ctor_set(v___x_2069_, 0, v___y_2075_);
v___x_2079_ = v___x_2069_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2083_; 
v_reuseFailAlloc_2083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2083_, 0, v___y_2075_);
lean_ctor_set(v_reuseFailAlloc_2083_, 1, v___x_2077_);
v___x_2079_ = v_reuseFailAlloc_2083_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
lean_object* v___x_2080_; 
v___x_2080_ = lean_nat_add(v_i_2056_, v_step_2063_);
lean_dec(v_i_2056_);
v_b_2055_ = v___x_2079_;
v_i_2056_ = v___x_2080_;
goto _start;
}
}
else
{
uint8_t v_tag_2084_; 
lean_del_object(v___x_2069_);
lean_dec(v_snd_2067_);
lean_dec(v_i_2056_);
v_tag_2084_ = 1;
struct lean_results_1 _res = {v___y_2075_, v_tag_2084_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg___boxed(lean_object* v_range_2086_, lean_object* v_b_2087_, lean_object* v_i_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_){
_start:
{
lean_object* v_res_2094_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(v_range_2086_, v_b_2087_, v_i_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_);
v_res_2094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2094_, 0, _res.v0);
}
lean_dec(v___y_2092_);
lean_dec_ref(v___y_2091_);
lean_dec(v___y_2090_);
lean_dec_ref(v___y_2089_);
lean_dec_ref(v_range_2086_);
return v_res_2094_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0(lean_object* v_ctor_2095_, lean_object* v_numFields_2096_, lean_object* v_h_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_){
_start:
{
lean_object* v___y_2103_; uint8_t v___y_2104_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_ctor_2095_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_);
v___y_2103_ = _res.v0;
v___y_2104_ = _res.v1;
}
if (v___y_2104_ == 0)
{
lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___y_2110_; uint8_t v___y_2111_; 
v___x_2105_ = lean_unsigned_to_nat(0u);
v___x_2106_ = lean_unsigned_to_nat(1u);
v___x_2107_ = lean_nat_sub(v_numFields_2096_, v___x_2106_);
v___x_2108_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2105_);
lean_ctor_set(v___x_2108_, 1, v___x_2107_);
lean_ctor_set(v___x_2108_, 2, v___x_2106_);
lean_inc_ref(v_h_2097_);
v___x_2109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___y_2103_);
lean_ctor_set(v___x_2109_, 1, v_h_2097_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(v___x_2108_, v___x_2109_, v___x_2105_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_);
v___y_2110_ = _res.v0;
v___y_2111_ = _res.v1;
}
lean_dec_ref_known(v___x_2108_, 3);
if (v___y_2111_ == 0)
{
lean_object* v_fst_2112_; lean_object* v_snd_2113_; lean_object* v___y_2114_; uint8_t v___y_2115_; 
v_fst_2112_ = lean_ctor_get(v___y_2110_, 0);
lean_inc(v_fst_2112_);
v_snd_2113_ = lean_ctor_get(v___y_2110_, 1);
lean_inc(v_snd_2113_);
lean_dec(v___y_2110_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongr(v_fst_2112_, v_snd_2113_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_);
v___y_2114_ = _res.v0;
v___y_2115_ = _res.v1;
}
if (v___y_2115_ == 0)
{
lean_object* v___x_2116_; lean_object* v___x_2117_; uint8_t v___x_2118_; uint8_t v___x_2119_; uint8_t v___x_2120_; lean_object* v___y_2121_; uint8_t v___y_2122_; 
v___x_2116_ = lean_mk_empty_array_with_capacity(v___x_2106_);
v___x_2117_ = lean_array_push(v___x_2116_, v_h_2097_);
v___x_2118_ = 0;
v___x_2119_ = 1;
v___x_2120_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2117_, v___y_2114_, v___x_2118_, v___x_2119_, v___x_2118_, v___x_2119_, v___x_2120_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_);
v___y_2121_ = _res.v0;
v___y_2122_ = _res.v1;
}
lean_dec_ref(v___x_2117_);
struct lean_results_1 _res = {v___y_2121_, v___y_2122_};
return _res;
}
else
{
lean_dec_ref(v_h_2097_);
struct lean_results_1 _res = {v___y_2114_, v___y_2115_};
return _res;
}
}
else
{
uint8_t v_tag_2123_; 
lean_dec_ref(v_h_2097_);
v_tag_2123_ = 1;
struct lean_results_1 _res = {v___y_2110_, v_tag_2123_};
return _res;
}
}
else
{
lean_dec_ref(v_h_2097_);
struct lean_results_1 _res = {v___y_2103_, v___y_2104_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0___boxed(lean_object* v_ctor_2124_, lean_object* v_numFields_2125_, lean_object* v_h_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_){
_start:
{
lean_object* v_res_2132_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0(v_ctor_2124_, v_numFields_2125_, v_h_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_);
v_res_2132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2132_, 0, _res.v0);
}
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec_ref(v___y_2127_);
lean_dec(v_numFields_2125_);
return v_res_2132_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(lean_object* v_ctor_2136_, lean_object* v_andEqs_2137_, lean_object* v_numFields_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_){
_start:
{
lean_object* v___f_2144_; lean_object* v___x_2145_; 
v___f_2144_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2144_, 0, v_ctor_2136_);
lean_closure_set(v___f_2144_, 1, v_numFields_2138_);
v___x_2145_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v___x_2145_, v_andEqs_2137_, v___f_2144_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___boxed(lean_object* v_ctor_2148_, lean_object* v_andEqs_2149_, lean_object* v_numFields_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_, lean_object* v_a_2155_){
_start:
{
lean_object* v_res_2156_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2148_, v_andEqs_2149_, v_numFields_2150_, v_a_2151_, v_a_2152_, v_a_2153_, v_a_2154_);
v_res_2156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2156_, 0, _res.v0);
}
lean_dec(v_a_2154_);
lean_dec_ref(v_a_2153_);
lean_dec(v_a_2152_);
lean_dec_ref(v_a_2151_);
return v_res_2156_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0(lean_object* v_range_2157_, lean_object* v_b_2158_, lean_object* v_i_2159_, lean_object* v_hs_2160_, lean_object* v_hl_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(v_range_2157_, v_b_2158_, v_i_2159_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___boxed(lean_object* v_range_2169_, lean_object* v_b_2170_, lean_object* v_i_2171_, lean_object* v_hs_2172_, lean_object* v_hl_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
lean_object* v_res_2179_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0(v_range_2169_, v_b_2170_, v_i_2171_, v_hs_2172_, v_hl_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_);
v_res_2179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2179_, 0, _res.v0);
}
lean_dec(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec_ref(v___y_2174_);
lean_dec_ref(v_range_2169_);
return v_res_2179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(lean_object* v_e_2180_, lean_object* v___y_2181_){
_start:
{
uint8_t v___x_2183_; 
v___x_2183_ = l_Lean_Expr_hasMVar(v_e_2180_);
if (v___x_2183_ == 0)
{
uint8_t v_tag_2184_; 
v_tag_2184_ = 0;
struct lean_results_1 _res = {v_e_2180_, v_tag_2184_};
return _res;
}
else
{
lean_object* v___x_2185_; lean_object* v_mctx_2186_; lean_object* v___x_2187_; lean_object* v_fst_2188_; lean_object* v_snd_2189_; lean_object* v___x_2190_; lean_object* v_cache_2191_; lean_object* v_zetaDeltaFVarIds_2192_; lean_object* v_postponed_2193_; lean_object* v_diag_2194_; lean_object* v___x_2196_; uint8_t v_isShared_2197_; uint8_t v_isSharedCheck_2203_; 
v___x_2185_ = lean_st_ref_get(v___y_2181_);
v_mctx_2186_ = lean_ctor_get(v___x_2185_, 0);
lean_inc_ref(v_mctx_2186_);
lean_dec(v___x_2185_);
v___x_2187_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2180_, v_mctx_2186_);
v_fst_2188_ = lean_ctor_get(v___x_2187_, 0);
lean_inc(v_fst_2188_);
v_snd_2189_ = lean_ctor_get(v___x_2187_, 1);
lean_inc(v_snd_2189_);
lean_dec_ref(v___x_2187_);
v___x_2190_ = lean_st_ref_take(v___y_2181_);
v_cache_2191_ = lean_ctor_get(v___x_2190_, 1);
v_zetaDeltaFVarIds_2192_ = lean_ctor_get(v___x_2190_, 2);
v_postponed_2193_ = lean_ctor_get(v___x_2190_, 3);
v_diag_2194_ = lean_ctor_get(v___x_2190_, 4);
v_isSharedCheck_2203_ = !lean_is_exclusive(v___x_2190_);
if (v_isSharedCheck_2203_ == 0)
{
lean_object* v_unused_2204_; 
v_unused_2204_ = lean_ctor_get(v___x_2190_, 0);
lean_dec(v_unused_2204_);
v___x_2196_ = v___x_2190_;
v_isShared_2197_ = v_isSharedCheck_2203_;
goto v_resetjp_2195_;
}
else
{
lean_inc(v_diag_2194_);
lean_inc(v_postponed_2193_);
lean_inc(v_zetaDeltaFVarIds_2192_);
lean_inc(v_cache_2191_);
lean_dec(v___x_2190_);
v___x_2196_ = lean_box(0);
v_isShared_2197_ = v_isSharedCheck_2203_;
goto v_resetjp_2195_;
}
v_resetjp_2195_:
{
lean_object* v___x_2199_; 
if (v_isShared_2197_ == 0)
{
lean_ctor_set(v___x_2196_, 0, v_snd_2189_);
v___x_2199_ = v___x_2196_;
goto v_reusejp_2198_;
}
else
{
lean_object* v_reuseFailAlloc_2202_; 
v_reuseFailAlloc_2202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2202_, 0, v_snd_2189_);
lean_ctor_set(v_reuseFailAlloc_2202_, 1, v_cache_2191_);
lean_ctor_set(v_reuseFailAlloc_2202_, 2, v_zetaDeltaFVarIds_2192_);
lean_ctor_set(v_reuseFailAlloc_2202_, 3, v_postponed_2193_);
lean_ctor_set(v_reuseFailAlloc_2202_, 4, v_diag_2194_);
v___x_2199_ = v_reuseFailAlloc_2202_;
goto v_reusejp_2198_;
}
v_reusejp_2198_:
{
lean_object* v___x_2200_; uint8_t v_tag_2201_; 
v___x_2200_ = lean_st_ref_put(v___y_2181_, v___x_2199_);
v_tag_2201_ = 0;
struct lean_results_1 _res = {v_fst_2188_, v_tag_2201_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg___boxed(lean_object* v_e_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_){
_start:
{
lean_object* v_res_2208_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v_e_2205_, v___y_2206_);
v_res_2208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2208_, 0, _res.v0);
}
lean_dec(v___y_2206_);
return v_res_2208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1(lean_object* v_e_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v_e_2209_, v___y_2211_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___boxed(lean_object* v_e_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_){
_start:
{
lean_object* v_res_2223_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1(v_e_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_);
v_res_2223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2223_, 0, _res.v0);
}
lean_dec(v___y_2221_);
lean_dec_ref(v___y_2220_);
lean_dec(v___y_2219_);
lean_dec_ref(v___y_2218_);
return v_res_2223_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0(uint8_t v___x_2224_, lean_object* v_____r_2225_, lean_object* v_goal_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_){
_start:
{
lean_object* v___y_2232_; uint8_t v___y_2233_; 
{
struct lean_results_1 _res = l_Lean_Meta_introSubstEq(v_goal_2226_, v___x_2224_, v___y_2227_, v___y_2228_, v___y_2229_, v___y_2230_);
v___y_2232_ = _res.v0;
v___y_2233_ = _res.v1;
}
if (v___y_2233_ == 0)
{
lean_object* v_snd_2234_; lean_object* v___x_2235_; uint8_t v_tag_2236_; 
v_snd_2234_ = lean_ctor_get(v___y_2232_, 1);
lean_inc(v_snd_2234_);
lean_dec(v___y_2232_);
v___x_2235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2235_, 0, v_snd_2234_);
v_tag_2236_ = 0;
struct lean_results_1 _res = {v___x_2235_, v_tag_2236_};
return _res;
}
else
{
uint8_t v_tag_2237_; 
v_tag_2237_ = 1;
struct lean_results_1 _res = {v___y_2232_, v_tag_2237_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0___boxed(lean_object* v___x_2238_, lean_object* v_____r_2239_, lean_object* v_goal_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_){
_start:
{
uint8_t v___x_3631__boxed_2246_; lean_object* v_res_2247_; 
v___x_3631__boxed_2246_ = lean_unbox(v___x_2238_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0(v___x_3631__boxed_2246_, v_____r_2239_, v_goal_2240_, v___y_2241_, v___y_2242_, v___y_2243_, v___y_2244_);
v_res_2247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2247_, 0, _res.v0);
}
lean_dec(v___y_2244_);
lean_dec_ref(v___y_2243_);
lean_dec(v___y_2242_);
lean_dec_ref(v___y_2241_);
return v_res_2247_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(lean_object* v_ctorName_2248_, lean_object* v___f_2249_, lean_object* v_a_2250_, lean_object* v_x_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_){
_start:
{
lean_object* v___x_2257_; lean_object* v___y_2258_; uint8_t v___y_2259_; 
v___x_2257_ = l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(v_ctorName_2248_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_2257_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_);
v___y_2258_ = _res.v0;
v___y_2259_ = _res.v1;
}
if (v___y_2259_ == 0)
{
lean_object* v___x_2260_; 
lean_inc(v___y_2255_);
lean_inc_ref(v___y_2254_);
lean_inc(v___y_2253_);
lean_inc_ref(v___y_2252_);
v___x_2260_ = lean_apply_7(v___f_2249_, v___y_2258_, v_a_2250_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2260_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2260_);
lean_dec_ref(v___x_2260_);
return _res;
}
else
{
uint8_t v_tag_2261_; 
lean_dec(v_a_2250_);
lean_dec_ref(v___f_2249_);
v_tag_2261_ = 1;
struct lean_results_1 _res = {v___y_2258_, v_tag_2261_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2___boxed(lean_object* v_ctorName_2262_, lean_object* v___f_2263_, lean_object* v_a_2264_, lean_object* v_x_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_){
_start:
{
lean_object* v_res_2271_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(v_ctorName_2262_, v___f_2263_, v_a_2264_, v_x_2265_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_);
v_res_2271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2271_, 0, _res.v0);
}
lean_dec(v___y_2269_);
lean_dec_ref(v___y_2268_);
lean_dec(v___y_2267_);
lean_dec_ref(v___y_2266_);
lean_dec(v_x_2265_);
return v_res_2271_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(lean_object* v___f_2272_, lean_object* v_a_2273_, lean_object* v_x_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_){
_start:
{
lean_object* v___x_2280_; lean_object* v___x_2281_; 
v___x_2280_ = lean_box(0);
lean_inc(v___y_2278_);
lean_inc_ref(v___y_2277_);
lean_inc(v___y_2276_);
lean_inc_ref(v___y_2275_);
v___x_2281_ = lean_apply_7(v___f_2272_, v___x_2280_, v_a_2273_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2281_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2281_);
lean_dec_ref(v___x_2281_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1___boxed(lean_object* v___f_2282_, lean_object* v_a_2283_, lean_object* v_x_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_){
_start:
{
lean_object* v_res_2290_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2282_, v_a_2283_, v_x_2284_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_);
v_res_2290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2290_, 0, _res.v0);
}
lean_dec(v___y_2288_);
lean_dec_ref(v___y_2287_);
lean_dec(v___y_2286_);
lean_dec_ref(v___y_2285_);
return v_res_2290_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; 
v___x_2296_ = lean_box(0);
v___x_2297_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__2));
v___x_2298_ = l_Lean_mkConst(v___x_2297_, v___x_2296_);
return v___x_2298_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(lean_object* v_ctorName_2299_, lean_object* v_a_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_){
_start:
{
lean_object* v___y_2307_; uint8_t v___x_2316_; lean_object* v___y_2317_; uint8_t v___y_2318_; 
v___x_2316_ = 1;
lean_inc(v_a_2300_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v___y_2317_ = _res.v0;
v___y_2318_ = _res.v1;
}
if (v___y_2318_ == 0)
{
if (lean_obj_tag(v___y_2317_) == 7)
{
lean_object* v_binderType_2319_; lean_object* v_body_2320_; uint8_t v___x_2321_; 
v_binderType_2319_ = lean_ctor_get(v___y_2317_, 1);
lean_inc_ref(v_binderType_2319_);
v_body_2320_ = lean_ctor_get(v___y_2317_, 2);
lean_inc_ref(v_body_2320_);
lean_dec_ref_known(v___y_2317_, 3);
v___x_2321_ = l_Lean_Expr_hasLooseBVars(v_body_2320_);
if (v___x_2321_ == 0)
{
lean_object* v___x_2322_; lean_object* v___f_2323_; lean_object* v___y_2324_; uint8_t v___y_2325_; 
v___x_2322_ = lean_box(v___x_2321_);
v___f_2323_ = lean_alloc_closure((void*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2323_, 0, v___x_2322_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_binderType_2319_, v___y_2302_);
v___y_2324_ = _res.v0;
v___y_2325_ = _res.v1;
}
if (v___y_2325_ == 0)
{
lean_object* v___x_2326_; uint8_t v___x_2327_; 
v___x_2326_ = l_Lean_Expr_cleanupAnnotations(v___y_2324_);
lean_dec(v___y_2324_);
v___x_2327_ = l_Lean_Expr_isApp(v___x_2326_);
if (v___x_2327_ == 0)
{
lean_object* v___x_2328_; lean_object* v___x_2329_; 
lean_dec_ref(v___x_2326_);
lean_dec_ref(v_body_2320_);
v___x_2328_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2323_, v_a_2300_, v___x_2328_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v___x_2329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2329_, 0, _res.v0);
}
v___y_2307_ = v___x_2329_;
goto v___jp_2306_;
}
else
{
lean_object* v___x_2330_; uint8_t v___x_2331_; 
v___x_2330_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2326_);
v___x_2331_ = l_Lean_Expr_isApp(v___x_2330_);
if (v___x_2331_ == 0)
{
lean_object* v___x_2332_; lean_object* v___x_2333_; 
lean_dec_ref(v___x_2330_);
lean_dec_ref(v___x_2326_);
lean_dec_ref(v_body_2320_);
v___x_2332_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2323_, v_a_2300_, v___x_2332_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v___x_2333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2333_, 0, _res.v0);
}
v___y_2307_ = v___x_2333_;
goto v___jp_2306_;
}
else
{
lean_object* v___x_2334_; lean_object* v___x_2335_; uint8_t v___x_2336_; 
v___x_2334_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2330_);
v___x_2335_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__1));
v___x_2336_ = l_Lean_Expr_isConstOf(v___x_2334_, v___x_2335_);
lean_dec_ref(v___x_2334_);
if (v___x_2336_ == 0)
{
lean_object* v___x_2337_; lean_object* v___x_2338_; 
lean_dec_ref(v___x_2330_);
lean_dec_ref(v___x_2326_);
lean_dec_ref(v_body_2320_);
v___x_2337_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2323_, v_a_2300_, v___x_2337_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v___x_2338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2338_, 0, _res.v0);
}
v___y_2307_ = v___x_2338_;
goto v___jp_2306_;
}
else
{
lean_object* v_arg_2339_; lean_object* v_arg_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___y_2344_; uint8_t v___y_2345_; 
v_arg_2339_ = lean_ctor_get(v___x_2326_, 1);
lean_inc_ref(v_arg_2339_);
lean_dec_ref(v___x_2326_);
v_arg_2340_ = lean_ctor_get(v___x_2330_, 1);
lean_inc_ref(v_arg_2340_);
lean_dec_ref(v___x_2330_);
v___x_2341_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3);
v___x_2342_ = l_Lean_mkApp3(v___x_2341_, v_arg_2340_, v_arg_2339_, v_body_2320_);
v___x_2343_ = lean_unsigned_to_nat(1u);
lean_inc(v_a_2300_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyN(v_a_2300_, v___x_2342_, v___x_2343_, v___x_2316_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v___y_2344_ = _res.v0;
v___y_2345_ = _res.v1;
}
if (v___y_2345_ == 0)
{
if (lean_obj_tag(v___y_2344_) == 1)
{
lean_object* v_tail_2346_; 
v_tail_2346_ = lean_ctor_get(v___y_2344_, 1);
if (lean_obj_tag(v_tail_2346_) == 0)
{
lean_object* v_head_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; 
lean_dec_ref(v___f_2323_);
lean_dec(v_a_2300_);
v_head_2347_ = lean_ctor_get(v___y_2344_, 0);
lean_inc(v_head_2347_);
lean_dec_ref_known(v___y_2344_, 2);
v___x_2348_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0(v___x_2321_, v___x_2348_, v_head_2347_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v___x_2349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2349_, 0, _res.v0);
}
v___y_2307_ = v___x_2349_;
goto v___jp_2306_;
}
else
{
lean_object* v___x_2350_; 
lean_inc(v_ctorName_2299_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(v_ctorName_2299_, v___f_2323_, v_a_2300_, v___y_2344_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v___x_2350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2350_, 0, _res.v0);
}
lean_dec_ref_known(v___y_2344_, 2);
v___y_2307_ = v___x_2350_;
goto v___jp_2306_;
}
}
else
{
lean_object* v___x_2351_; 
lean_inc(v_ctorName_2299_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(v_ctorName_2299_, v___f_2323_, v_a_2300_, v___y_2344_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v___x_2351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2351_, 0, _res.v0);
}
lean_dec(v___y_2344_);
v___y_2307_ = v___x_2351_;
goto v___jp_2306_;
}
}
else
{
uint8_t v_tag_2352_; 
lean_dec_ref(v___f_2323_);
lean_dec(v_a_2300_);
lean_dec(v_ctorName_2299_);
v_tag_2352_ = 1;
struct lean_results_1 _res = {v___y_2344_, v_tag_2352_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2353_; 
lean_dec_ref(v___f_2323_);
lean_dec_ref(v_body_2320_);
lean_dec(v_a_2300_);
lean_dec(v_ctorName_2299_);
v_tag_2353_ = 1;
struct lean_results_1 _res = {v___y_2324_, v_tag_2353_};
return _res;
}
}
else
{
uint8_t v_tag_2354_; 
lean_dec_ref(v_body_2320_);
lean_dec_ref(v_binderType_2319_);
lean_dec(v_ctorName_2299_);
v_tag_2354_ = 0;
struct lean_results_1 _res = {v_a_2300_, v_tag_2354_};
return _res;
}
}
else
{
uint8_t v_tag_2355_; 
lean_dec(v___y_2317_);
lean_dec(v_ctorName_2299_);
v_tag_2355_ = 0;
struct lean_results_1 _res = {v_a_2300_, v_tag_2355_};
return _res;
}
}
else
{
uint8_t v_tag_2356_; 
lean_dec(v_a_2300_);
lean_dec(v_ctorName_2299_);
v_tag_2356_ = 1;
struct lean_results_1 _res = {v___y_2317_, v_tag_2356_};
return _res;
}
v___jp_2306_:
{
if (lean_ptr_tag(v___y_2307_) == 0)
{
lean_object* v_a_2308_; 
v_a_2308_ = lean_ctor_get(v___y_2307_, 0);
lean_inc(v_a_2308_);
lean_dec_ref_known(v___y_2307_, 1);
if (lean_obj_tag(v_a_2308_) == 0)
{
lean_object* v_a_2309_; uint8_t v_tag_2310_; 
lean_dec(v_ctorName_2299_);
v_a_2309_ = lean_ctor_get(v_a_2308_, 0);
lean_inc(v_a_2309_);
lean_dec_ref_known(v_a_2308_, 1);
v_tag_2310_ = 0;
struct lean_results_1 _res = {v_a_2309_, v_tag_2310_};
return _res;
}
else
{
lean_object* v_a_2311_; 
v_a_2311_ = lean_ctor_get(v_a_2308_, 0);
lean_inc(v_a_2311_);
lean_dec_ref_known(v_a_2308_, 1);
v_a_2300_ = v_a_2311_;
goto _start;
}
}
else
{
lean_object* v_a_2314_; uint8_t v_tag_2315_; 
lean_dec(v_ctorName_2299_);
v_a_2314_ = lean_ctor_get(v___y_2307_, 0);
lean_inc(v_a_2314_);
lean_dec_ref_known(v___y_2307_, 1);
v_tag_2315_ = 1;
struct lean_results_1 _res = {v_a_2314_, v_tag_2315_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___boxed(lean_object* v_ctorName_2357_, lean_object* v_a_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_){
_start:
{
lean_object* v_res_2364_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(v_ctorName_2357_, v_a_2358_, v___y_2359_, v___y_2360_, v___y_2361_, v___y_2362_);
v_res_2364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2364_, 0, _res.v0);
}
lean_dec(v___y_2362_);
lean_dec_ref(v___y_2361_);
lean_dec(v___y_2360_);
lean_dec_ref(v___y_2359_);
return v_res_2364_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(lean_object* v_ctorName_2365_, lean_object* v_eq_2366_, lean_object* v_andEqs_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_){
_start:
{
lean_object* v___y_2373_; uint8_t v___y_2374_; 
{
struct lean_results_1 _res = l_Lean_mkArrow(v_andEqs_2367_, v_eq_2366_, v_a_2370_, v_a_2371_);
v___y_2373_ = _res.v0;
v___y_2374_ = _res.v1;
}
if (v___y_2374_ == 0)
{
lean_object* v___x_2375_; lean_object* v___y_2376_; uint8_t v___y_2377_; 
v___x_2375_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_2373_, v___x_2375_, v_a_2368_, v_a_2369_, v_a_2370_, v_a_2371_);
v___y_2376_ = _res.v0;
v___y_2377_ = _res.v1;
}
if (v___y_2377_ == 0)
{
lean_object* v___x_2378_; lean_object* v___y_2379_; uint8_t v___y_2380_; 
v___x_2378_ = l_Lean_Expr_mvarId_x21(v___y_2376_);
lean_inc(v_ctorName_2365_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(v_ctorName_2365_, v___x_2378_, v_a_2368_, v_a_2369_, v_a_2370_, v_a_2371_);
v___y_2379_ = _res.v0;
v___y_2380_ = _res.v1;
}
if (v___y_2380_ == 0)
{
uint8_t v___x_2381_; lean_object* v___y_2382_; uint8_t v___y_2383_; 
v___x_2381_ = 1;
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v___y_2379_, v___x_2381_, v_a_2368_, v_a_2369_, v_a_2370_, v_a_2371_);
v___y_2382_ = _res.v0;
v___y_2383_ = _res.v1;
}
if (v___y_2383_ == 0)
{
lean_dec(v___y_2382_);
lean_dec(v_ctorName_2365_);
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v___y_2376_, v_a_2369_);
}
else
{
uint8_t v___x_2386_; 
lean_dec(v___y_2376_);
v___x_2386_ = l_Lean_Exception_isInterrupt(v___y_2382_);
if (v___x_2386_ == 0)
{
uint8_t v___x_2387_; 
lean_inc(v___y_2382_);
v___x_2387_ = l_Lean_Exception_isRuntime(v___y_2382_);
if (v___x_2387_ == 0)
{
lean_object* v___x_2388_; lean_object* v___y_2389_; uint8_t v___y_2390_; uint8_t v_tag_2391_; 
lean_dec(v___y_2382_);
v___x_2388_ = l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(v_ctorName_2365_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_2388_, v_a_2368_, v_a_2369_, v_a_2370_, v_a_2371_);
v___y_2389_ = _res.v0;
v___y_2390_ = _res.v1;
}
v_tag_2391_ = 1;
struct lean_results_1 _res = {v___y_2389_, v_tag_2391_};
return _res;
}
else
{
uint8_t v_tag_2392_; 
lean_dec(v_ctorName_2365_);
v_tag_2392_ = 1;
struct lean_results_1 _res = {v___y_2382_, v_tag_2392_};
return _res;
}
}
else
{
uint8_t v_tag_2393_; 
lean_dec(v_ctorName_2365_);
v_tag_2393_ = 1;
struct lean_results_1 _res = {v___y_2382_, v_tag_2393_};
return _res;
}
}
}
else
{
uint8_t v_tag_2394_; 
lean_dec(v___y_2376_);
lean_dec(v_ctorName_2365_);
v_tag_2394_ = 1;
struct lean_results_1 _res = {v___y_2379_, v_tag_2394_};
return _res;
}
}
else
{
lean_dec(v_ctorName_2365_);
struct lean_results_1 _res = {v___y_2376_, v___y_2377_};
return _res;
}
}
else
{
lean_dec(v_ctorName_2365_);
struct lean_results_1 _res = {v___y_2373_, v___y_2374_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst___boxed(lean_object* v_ctorName_2395_, lean_object* v_eq_2396_, lean_object* v_andEqs_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_){
_start:
{
lean_object* v_res_2403_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_ctorName_2395_, v_eq_2396_, v_andEqs_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_);
v_res_2403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2403_, 0, _res.v0);
}
lean_dec(v_a_2401_);
lean_dec_ref(v_a_2400_);
lean_dec(v_a_2399_);
lean_dec_ref(v_a_2398_);
return v_res_2403_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0(lean_object* v_ctorName_2404_, lean_object* v_inst_2405_, lean_object* v_a_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(v_ctorName_2404_, v_a_2406_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___boxed(lean_object* v_ctorName_2414_, lean_object* v_inst_2415_, lean_object* v_a_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_){
_start:
{
lean_object* v_res_2422_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0(v_ctorName_2414_, v_inst_2415_, v_a_2416_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_);
v_res_2422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2422_, 0, _res.v0);
}
lean_dec(v___y_2420_);
lean_dec_ref(v___y_2419_);
lean_dec(v___y_2418_);
lean_dec_ref(v___y_2417_);
return v_res_2422_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(lean_object* v_a_2423_, lean_object* v_a_2424_){
_start:
{
if (!lean_is_scalar(v_a_2423_))
{
lean_object* v_head_2426_; lean_object* v_tail_2427_; lean_object* v___x_2429_; uint8_t v_isShared_2430_; uint8_t v_isSharedCheck_2436_; 
v_head_2426_ = lean_ctor_get(v_a_2423_, 0);
v_tail_2427_ = lean_ctor_get(v_a_2423_, 1);
v_isSharedCheck_2436_ = !lean_is_exclusive(v_a_2423_);
if (v_isSharedCheck_2436_ == 0)
{
v___x_2429_ = v_a_2423_;
v_isShared_2430_ = v_isSharedCheck_2436_;
goto v_resetjp_2428_;
}
else
{
lean_inc(v_tail_2427_);
lean_inc(v_head_2426_);
lean_dec(v_a_2423_);
v___x_2429_ = lean_box(0);
v_isShared_2430_ = v_isSharedCheck_2436_;
goto v_resetjp_2428_;
}
v_resetjp_2428_:
{
lean_object* v___x_2431_; lean_object* v___x_2433_; 
v___x_2431_ = l_Lean_mkLevelParam(v_head_2426_);
if (v_isShared_2430_ == 0)
{
lean_ctor_set(v___x_2429_, 1, v_a_2424_);
lean_ctor_set(v___x_2429_, 0, v___x_2431_);
v___x_2433_ = v___x_2429_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2435_; 
v_reuseFailAlloc_2435_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2435_, 0, v___x_2431_);
lean_ctor_set(v_reuseFailAlloc_2435_, 1, v_a_2424_);
v___x_2433_ = v_reuseFailAlloc_2435_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
v_a_2423_ = v_tail_2427_;
v_a_2424_ = v___x_2433_;
goto _start;
}
}
}
else
{
lean_object* v___x_2425_; 
v___x_2425_ = l_List_reverse___redArg(v_a_2424_);
return v___x_2425_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2(void){
_start:
{
lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; 
v___x_2441_ = lean_box(0);
v___x_2442_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1));
v___x_2443_ = l_Lean_mkConst(v___x_2442_, v___x_2441_);
return v___x_2443_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(lean_object* v_name_2444_, lean_object* v_levelParams_2445_, lean_object* v_xs_2446_, lean_object* v_eq_2447_, lean_object* v_andEqs_2448_, uint8_t v___x_2449_, uint8_t v_hasTrace_2450_, uint8_t v___x_2451_, lean_object* v_name_2452_, lean_object* v_a_2453_, uint8_t v_useCongr_2454_, lean_object* v_ctor_2455_, lean_object* v_numFields_2456_, lean_object* v_____r_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_){
_start:
{
lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v_rev_2468_; 
lean_inc(v_name_2444_);
v___x_2463_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2444_);
v___x_2464_ = lean_box(0);
lean_inc(v_levelParams_2445_);
v___x_2465_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2445_, v___x_2464_);
v___x_2466_ = l_Lean_mkConst(v___x_2463_, v___x_2465_);
if (v_useCongr_2454_ == 0)
{
lean_object* v___y_2486_; uint8_t v___y_2487_; 
lean_dec(v_numFields_2456_);
lean_dec_ref(v_ctor_2455_);
lean_inc_ref(v_andEqs_2448_);
lean_inc_ref(v_eq_2447_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2444_, v_eq_2447_, v_andEqs_2448_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_);
v___y_2486_ = _res.v0;
v___y_2487_ = _res.v1;
}
if (v___y_2487_ == 0)
{
v_rev_2468_ = v___y_2486_;
goto v___jp_2467_;
}
else
{
uint8_t v_tag_2488_; 
lean_dec_ref(v___x_2466_);
lean_dec_ref(v_a_2453_);
lean_dec(v_name_2452_);
lean_dec_ref(v_andEqs_2448_);
lean_dec_ref(v_eq_2447_);
lean_dec(v_levelParams_2445_);
v_tag_2488_ = 1;
struct lean_results_1 _res = {v___y_2486_, v_tag_2488_};
return _res;
}
}
else
{
lean_object* v___y_2489_; uint8_t v___y_2490_; 
lean_dec(v_name_2444_);
lean_inc_ref(v_andEqs_2448_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2455_, v_andEqs_2448_, v_numFields_2456_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_);
v___y_2489_ = _res.v0;
v___y_2490_ = _res.v1;
}
if (v___y_2490_ == 0)
{
v_rev_2468_ = v___y_2489_;
goto v___jp_2467_;
}
else
{
uint8_t v_tag_2491_; 
lean_dec_ref(v___x_2466_);
lean_dec_ref(v_a_2453_);
lean_dec(v_name_2452_);
lean_dec_ref(v_andEqs_2448_);
lean_dec_ref(v_eq_2447_);
lean_dec(v_levelParams_2445_);
v_tag_2491_ = 1;
struct lean_results_1 _res = {v___y_2489_, v_tag_2491_};
return _res;
}
}
v___jp_2467_:
{
lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___y_2472_; uint8_t v___y_2473_; 
v___x_2469_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2);
v___x_2470_ = l_Lean_mkAppN(v___x_2466_, v_xs_2446_);
v___x_2471_ = l_Lean_mkApp4(v___x_2469_, v_eq_2447_, v_andEqs_2448_, v___x_2470_, v_rev_2468_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2446_, v___x_2471_, v___x_2449_, v_hasTrace_2450_, v___x_2449_, v_hasTrace_2450_, v___x_2451_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_);
v___y_2472_ = _res.v0;
v___y_2473_ = _res.v1;
}
if (v___y_2473_ == 0)
{
lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___y_2478_; uint8_t v___y_2479_; 
lean_inc_n(v_name_2452_, 2);
v___x_2474_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2474_, 0, v_name_2452_);
lean_ctor_set(v___x_2474_, 1, v_levelParams_2445_);
lean_ctor_set(v___x_2474_, 2, v_a_2453_);
v___x_2475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2475_, 0, v_name_2452_);
lean_ctor_set(v___x_2475_, 1, v___x_2464_);
v___x_2476_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2476_, 0, v___x_2474_);
lean_ctor_set(v___x_2476_, 1, v___y_2472_);
lean_ctor_set(v___x_2476_, 2, v___x_2475_);
v___x_2477_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2477_, 0, v___x_2476_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2477_, v___x_2449_, v___y_2460_, v___y_2461_);
v___y_2478_ = _res.v0;
v___y_2479_ = _res.v1;
}
if (v___y_2479_ == 0)
{
lean_object* v___x_2480_; uint8_t v___x_2481_; lean_object* v___x_2482_; 
lean_dec(v___y_2478_);
v___x_2480_ = l_Lean_Meta_simpExtension;
v___x_2481_ = 0;
v___x_2482_ = lean_unsigned_to_nat(1000u);
return l_Lean_Meta_addSimpTheorem(v___x_2480_, v_name_2452_, v_hasTrace_2450_, v___x_2449_, v___x_2481_, v___x_2482_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_);
}
else
{
lean_dec(v_name_2452_);
struct lean_results_1 _res = {v___y_2478_, v___y_2479_};
return _res;
}
}
else
{
uint8_t v_tag_2485_; 
lean_dec_ref(v_a_2453_);
lean_dec(v_name_2452_);
lean_dec(v_levelParams_2445_);
v_tag_2485_ = 1;
struct lean_results_1 _res = {v___y_2472_, v_tag_2485_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___boxed(lean_object** _args){
lean_object* v_name_2492_ = _args[0];
lean_object* v_levelParams_2493_ = _args[1];
lean_object* v_xs_2494_ = _args[2];
lean_object* v_eq_2495_ = _args[3];
lean_object* v_andEqs_2496_ = _args[4];
lean_object* v___x_2497_ = _args[5];
lean_object* v_hasTrace_2498_ = _args[6];
lean_object* v___x_2499_ = _args[7];
lean_object* v_name_2500_ = _args[8];
lean_object* v_a_2501_ = _args[9];
lean_object* v_useCongr_2502_ = _args[10];
lean_object* v_ctor_2503_ = _args[11];
lean_object* v_numFields_2504_ = _args[12];
lean_object* v_____r_2505_ = _args[13];
lean_object* v___y_2506_ = _args[14];
lean_object* v___y_2507_ = _args[15];
lean_object* v___y_2508_ = _args[16];
lean_object* v___y_2509_ = _args[17];
lean_object* v___y_2510_ = _args[18];
_start:
{
uint8_t v___x_9359__boxed_2511_; uint8_t v_hasTrace_boxed_2512_; uint8_t v___x_9360__boxed_2513_; uint8_t v_useCongr_boxed_2514_; lean_object* v_res_2515_; 
v___x_9359__boxed_2511_ = lean_unbox(v___x_2497_);
v_hasTrace_boxed_2512_ = lean_unbox(v_hasTrace_2498_);
v___x_9360__boxed_2513_ = lean_unbox(v___x_2499_);
v_useCongr_boxed_2514_ = lean_unbox(v_useCongr_2502_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(v_name_2492_, v_levelParams_2493_, v_xs_2494_, v_eq_2495_, v_andEqs_2496_, v___x_9359__boxed_2511_, v_hasTrace_boxed_2512_, v___x_9360__boxed_2513_, v_name_2500_, v_a_2501_, v_useCongr_boxed_2514_, v_ctor_2503_, v_numFields_2504_, v_____r_2505_, v___y_2506_, v___y_2507_, v___y_2508_, v___y_2509_);
v_res_2515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2515_, 0, _res.v0);
}
lean_dec(v___y_2509_);
lean_dec_ref(v___y_2508_);
lean_dec(v___y_2507_);
lean_dec_ref(v___y_2506_);
lean_dec_ref(v_xs_2494_);
return v_res_2515_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(lean_object* v_name_2516_, lean_object* v_levelParams_2517_, lean_object* v_xs_2518_, lean_object* v_eq_2519_, lean_object* v_andEqs_2520_, uint8_t v___x_2521_, uint8_t v___x_2522_, uint8_t v___x_2523_, lean_object* v_name_2524_, lean_object* v_a_2525_, uint8_t v_useCongr_2526_, lean_object* v_ctor_2527_, lean_object* v_numFields_2528_, lean_object* v_____r_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_){
_start:
{
lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v_rev_2540_; 
lean_inc(v_name_2516_);
v___x_2535_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2516_);
v___x_2536_ = lean_box(0);
lean_inc(v_levelParams_2517_);
v___x_2537_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2517_, v___x_2536_);
v___x_2538_ = l_Lean_mkConst(v___x_2535_, v___x_2537_);
if (v_useCongr_2526_ == 0)
{
lean_object* v___y_2558_; uint8_t v___y_2559_; 
lean_dec(v_numFields_2528_);
lean_dec_ref(v_ctor_2527_);
lean_inc_ref(v_andEqs_2520_);
lean_inc_ref(v_eq_2519_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2516_, v_eq_2519_, v_andEqs_2520_, v___y_2530_, v___y_2531_, v___y_2532_, v___y_2533_);
v___y_2558_ = _res.v0;
v___y_2559_ = _res.v1;
}
if (v___y_2559_ == 0)
{
v_rev_2540_ = v___y_2558_;
goto v___jp_2539_;
}
else
{
uint8_t v_tag_2560_; 
lean_dec_ref(v___x_2538_);
lean_dec_ref(v_a_2525_);
lean_dec(v_name_2524_);
lean_dec_ref(v_andEqs_2520_);
lean_dec_ref(v_eq_2519_);
lean_dec(v_levelParams_2517_);
v_tag_2560_ = 1;
struct lean_results_1 _res = {v___y_2558_, v_tag_2560_};
return _res;
}
}
else
{
lean_object* v___y_2561_; uint8_t v___y_2562_; 
lean_dec(v_name_2516_);
lean_inc_ref(v_andEqs_2520_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2527_, v_andEqs_2520_, v_numFields_2528_, v___y_2530_, v___y_2531_, v___y_2532_, v___y_2533_);
v___y_2561_ = _res.v0;
v___y_2562_ = _res.v1;
}
if (v___y_2562_ == 0)
{
v_rev_2540_ = v___y_2561_;
goto v___jp_2539_;
}
else
{
uint8_t v_tag_2563_; 
lean_dec_ref(v___x_2538_);
lean_dec_ref(v_a_2525_);
lean_dec(v_name_2524_);
lean_dec_ref(v_andEqs_2520_);
lean_dec_ref(v_eq_2519_);
lean_dec(v_levelParams_2517_);
v_tag_2563_ = 1;
struct lean_results_1 _res = {v___y_2561_, v_tag_2563_};
return _res;
}
}
v___jp_2539_:
{
lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___y_2544_; uint8_t v___y_2545_; 
v___x_2541_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2);
v___x_2542_ = l_Lean_mkAppN(v___x_2538_, v_xs_2518_);
v___x_2543_ = l_Lean_mkApp4(v___x_2541_, v_eq_2519_, v_andEqs_2520_, v___x_2542_, v_rev_2540_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2518_, v___x_2543_, v___x_2521_, v___x_2522_, v___x_2521_, v___x_2522_, v___x_2523_, v___y_2530_, v___y_2531_, v___y_2532_, v___y_2533_);
v___y_2544_ = _res.v0;
v___y_2545_ = _res.v1;
}
if (v___y_2545_ == 0)
{
lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___y_2550_; uint8_t v___y_2551_; 
lean_inc_n(v_name_2524_, 2);
v___x_2546_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2546_, 0, v_name_2524_);
lean_ctor_set(v___x_2546_, 1, v_levelParams_2517_);
lean_ctor_set(v___x_2546_, 2, v_a_2525_);
v___x_2547_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2547_, 0, v_name_2524_);
lean_ctor_set(v___x_2547_, 1, v___x_2536_);
v___x_2548_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2548_, 0, v___x_2546_);
lean_ctor_set(v___x_2548_, 1, v___y_2544_);
lean_ctor_set(v___x_2548_, 2, v___x_2547_);
v___x_2549_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2549_, 0, v___x_2548_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2549_, v___x_2521_, v___y_2532_, v___y_2533_);
v___y_2550_ = _res.v0;
v___y_2551_ = _res.v1;
}
if (v___y_2551_ == 0)
{
lean_object* v___x_2552_; uint8_t v___x_2553_; lean_object* v___x_2554_; 
lean_dec(v___y_2550_);
v___x_2552_ = l_Lean_Meta_simpExtension;
v___x_2553_ = 0;
v___x_2554_ = lean_unsigned_to_nat(1000u);
return l_Lean_Meta_addSimpTheorem(v___x_2552_, v_name_2524_, v___x_2522_, v___x_2521_, v___x_2553_, v___x_2554_, v___y_2530_, v___y_2531_, v___y_2532_, v___y_2533_);
}
else
{
lean_dec(v_name_2524_);
struct lean_results_1 _res = {v___y_2550_, v___y_2551_};
return _res;
}
}
else
{
uint8_t v_tag_2557_; 
lean_dec_ref(v_a_2525_);
lean_dec(v_name_2524_);
lean_dec(v_levelParams_2517_);
v_tag_2557_ = 1;
struct lean_results_1 _res = {v___y_2544_, v_tag_2557_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0___boxed(lean_object** _args){
lean_object* v_name_2564_ = _args[0];
lean_object* v_levelParams_2565_ = _args[1];
lean_object* v_xs_2566_ = _args[2];
lean_object* v_eq_2567_ = _args[3];
lean_object* v_andEqs_2568_ = _args[4];
lean_object* v___x_2569_ = _args[5];
lean_object* v___x_2570_ = _args[6];
lean_object* v___x_2571_ = _args[7];
lean_object* v_name_2572_ = _args[8];
lean_object* v_a_2573_ = _args[9];
lean_object* v_useCongr_2574_ = _args[10];
lean_object* v_ctor_2575_ = _args[11];
lean_object* v_numFields_2576_ = _args[12];
lean_object* v_____r_2577_ = _args[13];
lean_object* v___y_2578_ = _args[14];
lean_object* v___y_2579_ = _args[15];
lean_object* v___y_2580_ = _args[16];
lean_object* v___y_2581_ = _args[17];
lean_object* v___y_2582_ = _args[18];
_start:
{
uint8_t v___x_9470__boxed_2583_; uint8_t v___x_9471__boxed_2584_; uint8_t v___x_9472__boxed_2585_; uint8_t v_useCongr_boxed_2586_; lean_object* v_res_2587_; 
v___x_9470__boxed_2583_ = lean_unbox(v___x_2569_);
v___x_9471__boxed_2584_ = lean_unbox(v___x_2570_);
v___x_9472__boxed_2585_ = lean_unbox(v___x_2571_);
v_useCongr_boxed_2586_ = lean_unbox(v_useCongr_2574_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(v_name_2564_, v_levelParams_2565_, v_xs_2566_, v_eq_2567_, v_andEqs_2568_, v___x_9470__boxed_2583_, v___x_9471__boxed_2584_, v___x_9472__boxed_2585_, v_name_2572_, v_a_2573_, v_useCongr_boxed_2586_, v_ctor_2575_, v_numFields_2576_, v_____r_2577_, v___y_2578_, v___y_2579_, v___y_2580_, v___y_2581_);
v_res_2587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2587_, 0, _res.v0);
}
lean_dec(v___y_2581_);
lean_dec_ref(v___y_2580_);
lean_dec(v___y_2579_);
lean_dec_ref(v___y_2578_);
lean_dec_ref(v_xs_2566_);
return v_res_2587_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(lean_object* v_ctorVal_2588_, lean_object* v_xs_2589_, lean_object* v_ctor_2590_, lean_object* v_eq_2591_, lean_object* v_andEqs_2592_, uint8_t v_useCongr_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_, lean_object* v_a_2597_){
_start:
{
lean_object* v_toConstantVal_2599_; lean_object* v_toCold_2600_; lean_object* v_options_2601_; lean_object* v_numFields_2602_; lean_object* v_name_2603_; lean_object* v_levelParams_2604_; lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2816_; 
v_toConstantVal_2599_ = lean_ctor_get(v_ctorVal_2588_, 0);
lean_inc_ref(v_toConstantVal_2599_);
v_toCold_2600_ = lean_ctor_get(v_a_2596_, 0);
v_options_2601_ = lean_ctor_get(v_toCold_2600_, 2);
v_numFields_2602_ = lean_ctor_get(v_ctorVal_2588_, 4);
lean_inc(v_numFields_2602_);
lean_dec_ref(v_ctorVal_2588_);
v_name_2603_ = lean_ctor_get(v_toConstantVal_2599_, 0);
v_levelParams_2604_ = lean_ctor_get(v_toConstantVal_2599_, 1);
v_isSharedCheck_2816_ = !lean_is_exclusive(v_toConstantVal_2599_);
if (v_isSharedCheck_2816_ == 0)
{
lean_object* v_unused_2817_; 
v_unused_2817_ = lean_ctor_get(v_toConstantVal_2599_, 2);
lean_dec(v_unused_2817_);
v___x_2606_ = v_toConstantVal_2599_;
v_isShared_2607_ = v_isSharedCheck_2816_;
goto v_resetjp_2605_;
}
else
{
lean_inc(v_levelParams_2604_);
lean_inc(v_name_2603_);
lean_dec(v_toConstantVal_2599_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2816_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
lean_object* v_inheritedTraceOptions_2608_; uint8_t v_hasTrace_2609_; lean_object* v_name_2610_; 
v_inheritedTraceOptions_2608_ = lean_ctor_get(v_toCold_2600_, 11);
v_hasTrace_2609_ = lean_ctor_get_uint8(v_options_2601_, sizeof(void*)*1);
lean_inc(v_name_2603_);
v_name_2610_ = l_Lean_Meta_mkInjectiveEqTheoremNameFor(v_name_2603_);
if (v_hasTrace_2609_ == 0)
{
lean_object* v___y_2611_; uint8_t v___y_2612_; 
lean_inc_ref(v_andEqs_2592_);
lean_inc_ref(v_eq_2591_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_eq_2591_, v_andEqs_2592_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2611_ = _res.v0;
v___y_2612_ = _res.v1;
}
if (v___y_2612_ == 0)
{
uint8_t v___x_2613_; uint8_t v___x_2614_; lean_object* v___y_2615_; uint8_t v___y_2616_; 
v___x_2613_ = 1;
v___x_2614_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_2589_, v___y_2611_, v_hasTrace_2609_, v___x_2613_, v___x_2613_, v___x_2614_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2615_ = _res.v0;
v___y_2616_ = _res.v1;
}
if (v___y_2616_ == 0)
{
lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v_rev_2622_; lean_object* v___y_2623_; lean_object* v___y_2624_; lean_object* v___y_2625_; lean_object* v___y_2626_; 
lean_inc(v_name_2603_);
v___x_2617_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2603_);
v___x_2618_ = lean_box(0);
lean_inc(v_levelParams_2604_);
v___x_2619_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2604_, v___x_2618_);
v___x_2620_ = l_Lean_mkConst(v___x_2617_, v___x_2619_);
if (v_useCongr_2593_ == 0)
{
lean_object* v___y_2646_; uint8_t v___y_2647_; 
lean_dec(v_numFields_2602_);
lean_dec_ref(v_ctor_2590_);
lean_inc_ref(v_andEqs_2592_);
lean_inc_ref(v_eq_2591_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2603_, v_eq_2591_, v_andEqs_2592_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2646_ = _res.v0;
v___y_2647_ = _res.v1;
}
if (v___y_2647_ == 0)
{
v_rev_2622_ = v___y_2646_;
v___y_2623_ = v_a_2594_;
v___y_2624_ = v_a_2595_;
v___y_2625_ = v_a_2596_;
v___y_2626_ = v_a_2597_;
goto v___jp_2621_;
}
else
{
uint8_t v_tag_2648_; 
lean_dec_ref(v___x_2620_);
lean_dec(v___y_2615_);
lean_dec(v_name_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_levelParams_2604_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
v_tag_2648_ = 1;
struct lean_results_1 _res = {v___y_2646_, v_tag_2648_};
return _res;
}
}
else
{
lean_object* v___y_2649_; uint8_t v___y_2650_; 
lean_dec(v_name_2603_);
lean_inc_ref(v_andEqs_2592_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2590_, v_andEqs_2592_, v_numFields_2602_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2649_ = _res.v0;
v___y_2650_ = _res.v1;
}
if (v___y_2650_ == 0)
{
v_rev_2622_ = v___y_2649_;
v___y_2623_ = v_a_2594_;
v___y_2624_ = v_a_2595_;
v___y_2625_ = v_a_2596_;
v___y_2626_ = v_a_2597_;
goto v___jp_2621_;
}
else
{
uint8_t v_tag_2651_; 
lean_dec_ref(v___x_2620_);
lean_dec(v___y_2615_);
lean_dec(v_name_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_levelParams_2604_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
v_tag_2651_ = 1;
struct lean_results_1 _res = {v___y_2649_, v_tag_2651_};
return _res;
}
}
v___jp_2621_:
{
lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___y_2630_; uint8_t v___y_2631_; 
v___x_2627_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2);
v___x_2628_ = l_Lean_mkAppN(v___x_2620_, v_xs_2589_);
v___x_2629_ = l_Lean_mkApp4(v___x_2627_, v_eq_2591_, v_andEqs_2592_, v___x_2628_, v_rev_2622_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2589_, v___x_2629_, v_hasTrace_2609_, v___x_2613_, v_hasTrace_2609_, v___x_2613_, v___x_2614_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_);
v___y_2630_ = _res.v0;
v___y_2631_ = _res.v1;
}
if (v___y_2631_ == 0)
{
lean_object* v___x_2633_; 
lean_inc(v_name_2610_);
if (v_isShared_2607_ == 0)
{
lean_ctor_set(v___x_2606_, 2, v___y_2615_);
lean_ctor_set(v___x_2606_, 0, v_name_2610_);
v___x_2633_ = v___x_2606_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2644_; 
v_reuseFailAlloc_2644_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2644_, 0, v_name_2610_);
lean_ctor_set(v_reuseFailAlloc_2644_, 1, v_levelParams_2604_);
lean_ctor_set(v_reuseFailAlloc_2644_, 2, v___y_2615_);
v___x_2633_ = v_reuseFailAlloc_2644_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___y_2637_; uint8_t v___y_2638_; 
lean_inc(v_name_2610_);
v___x_2634_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2634_, 0, v_name_2610_);
lean_ctor_set(v___x_2634_, 1, v___x_2618_);
v___x_2635_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2635_, 0, v___x_2633_);
lean_ctor_set(v___x_2635_, 1, v___y_2630_);
lean_ctor_set(v___x_2635_, 2, v___x_2634_);
v___x_2636_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2636_, 0, v___x_2635_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2636_, v_hasTrace_2609_, v___y_2625_, v___y_2626_);
v___y_2637_ = _res.v0;
v___y_2638_ = _res.v1;
}
if (v___y_2638_ == 0)
{
lean_object* v___x_2639_; uint8_t v___x_2640_; lean_object* v___x_2641_; 
lean_dec(v___y_2637_);
v___x_2639_ = l_Lean_Meta_simpExtension;
v___x_2640_ = 0;
v___x_2641_ = lean_unsigned_to_nat(1000u);
return l_Lean_Meta_addSimpTheorem(v___x_2639_, v_name_2610_, v___x_2613_, v_hasTrace_2609_, v___x_2640_, v___x_2641_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_);
}
else
{
lean_dec(v_name_2610_);
struct lean_results_1 _res = {v___y_2637_, v___y_2638_};
return _res;
}
}
}
else
{
uint8_t v_tag_2645_; 
lean_dec(v___y_2615_);
lean_dec(v_name_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_levelParams_2604_);
v_tag_2645_ = 1;
struct lean_results_1 _res = {v___y_2630_, v_tag_2645_};
return _res;
}
}
}
else
{
uint8_t v_tag_2652_; 
lean_dec(v_name_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_levelParams_2604_);
lean_dec(v_name_2603_);
lean_dec(v_numFields_2602_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
lean_dec_ref(v_ctor_2590_);
v_tag_2652_ = 1;
struct lean_results_1 _res = {v___y_2615_, v_tag_2652_};
return _res;
}
}
else
{
uint8_t v_tag_2653_; 
lean_dec(v_name_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_levelParams_2604_);
lean_dec(v_name_2603_);
lean_dec(v_numFields_2602_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
lean_dec_ref(v_ctor_2590_);
v_tag_2653_ = 1;
struct lean_results_1 _res = {v___y_2611_, v_tag_2653_};
return _res;
}
}
else
{
lean_object* v___f_2654_; lean_object* v_cls_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; uint8_t v___x_2658_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v_a_2662_; lean_object* v___y_2673_; lean_object* v___y_2674_; lean_object* v_a_2675_; lean_object* v___y_2678_; lean_object* v___y_2679_; lean_object* v___y_2680_; lean_object* v___y_2691_; lean_object* v___y_2692_; lean_object* v_a_2693_; lean_object* v___y_2707_; lean_object* v___y_2708_; lean_object* v_a_2709_; lean_object* v___y_2712_; lean_object* v___y_2713_; lean_object* v___y_2714_; 
lean_inc(v_name_2610_);
v___f_2654_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___boxed), 7, 1);
lean_closure_set(v___f_2654_, 0, v_name_2610_);
v_cls_2655_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_2656_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0));
v___x_2657_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3);
v___x_2658_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2608_, v_options_2601_, v___x_2657_);
if (v___x_2658_ == 0)
{
lean_object* v___x_2758_; uint8_t v___x_2759_; 
v___x_2758_ = l_Lean_trace_profiler;
v___x_2759_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_2601_, v___x_2758_);
if (v___x_2759_ == 0)
{
lean_object* v___y_2760_; uint8_t v___y_2761_; 
lean_dec_ref(v___f_2654_);
lean_inc_ref(v_andEqs_2592_);
lean_inc_ref(v_eq_2591_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_eq_2591_, v_andEqs_2592_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2760_ = _res.v0;
v___y_2761_ = _res.v1;
}
if (v___y_2761_ == 0)
{
uint8_t v___x_2762_; lean_object* v___y_2763_; uint8_t v___y_2764_; 
v___x_2762_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_2589_, v___y_2760_, v___x_2759_, v_hasTrace_2609_, v_hasTrace_2609_, v___x_2762_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2763_ = _res.v0;
v___y_2764_ = _res.v1;
}
if (v___y_2764_ == 0)
{
lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v_rev_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; lean_object* v___y_2771_; lean_object* v___y_2772_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v___y_2797_; lean_object* v___y_2798_; 
if (v___x_2658_ == 0)
{
v___y_2795_ = v_a_2594_;
v___y_2796_ = v_a_2595_;
v___y_2797_ = v_a_2596_;
v___y_2798_ = v_a_2597_;
goto v___jp_2794_;
}
else
{
lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___y_2812_; uint8_t v___y_2813_; 
v___x_2809_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
lean_inc(v___y_2763_);
v___x_2810_ = l_Lean_MessageData_ofExpr(v___y_2763_);
v___x_2811_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2811_, 0, v___x_2809_);
lean_ctor_set(v___x_2811_, 1, v___x_2810_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_2655_, v___x_2811_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2812_ = _res.v0;
v___y_2813_ = _res.v1;
}
if (v___y_2813_ == 0)
{
lean_dec(v___y_2812_);
v___y_2795_ = v_a_2594_;
v___y_2796_ = v_a_2595_;
v___y_2797_ = v_a_2596_;
v___y_2798_ = v_a_2597_;
goto v___jp_2794_;
}
else
{
lean_dec(v___y_2763_);
lean_dec(v_name_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_levelParams_2604_);
lean_dec(v_name_2603_);
lean_dec(v_numFields_2602_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
lean_dec_ref(v_ctor_2590_);
struct lean_results_1 _res = {v___y_2812_, v___y_2813_};
return _res;
}
}
v___jp_2765_:
{
lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___y_2777_; uint8_t v___y_2778_; 
v___x_2773_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1));
v___x_2774_ = l_Lean_mkConst(v___x_2773_, v___y_2766_);
v___x_2775_ = l_Lean_mkAppN(v___y_2767_, v_xs_2589_);
v___x_2776_ = l_Lean_mkApp4(v___x_2774_, v_eq_2591_, v_andEqs_2592_, v___x_2775_, v_rev_2768_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2589_, v___x_2776_, v___x_2759_, v_hasTrace_2609_, v___x_2759_, v_hasTrace_2609_, v___x_2762_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_);
v___y_2777_ = _res.v0;
v___y_2778_ = _res.v1;
}
if (v___y_2778_ == 0)
{
lean_object* v___x_2780_; 
lean_inc(v_name_2610_);
if (v_isShared_2607_ == 0)
{
lean_ctor_set(v___x_2606_, 2, v___y_2763_);
lean_ctor_set(v___x_2606_, 0, v_name_2610_);
v___x_2780_ = v___x_2606_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2792_; 
v_reuseFailAlloc_2792_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2792_, 0, v_name_2610_);
lean_ctor_set(v_reuseFailAlloc_2792_, 1, v_levelParams_2604_);
lean_ctor_set(v_reuseFailAlloc_2792_, 2, v___y_2763_);
v___x_2780_ = v_reuseFailAlloc_2792_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___y_2785_; uint8_t v___y_2786_; 
v___x_2781_ = lean_box(0);
lean_inc(v_name_2610_);
v___x_2782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2782_, 0, v_name_2610_);
lean_ctor_set(v___x_2782_, 1, v___x_2781_);
v___x_2783_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2783_, 0, v___x_2780_);
lean_ctor_set(v___x_2783_, 1, v___y_2777_);
lean_ctor_set(v___x_2783_, 2, v___x_2782_);
v___x_2784_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2784_, 0, v___x_2783_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2784_, v___x_2759_, v___y_2771_, v___y_2772_);
v___y_2785_ = _res.v0;
v___y_2786_ = _res.v1;
}
if (v___y_2786_ == 0)
{
lean_object* v___x_2787_; uint8_t v___x_2788_; lean_object* v___x_2789_; 
lean_dec(v___y_2785_);
v___x_2787_ = l_Lean_Meta_simpExtension;
v___x_2788_ = 0;
v___x_2789_ = lean_unsigned_to_nat(1000u);
return l_Lean_Meta_addSimpTheorem(v___x_2787_, v_name_2610_, v_hasTrace_2609_, v___x_2759_, v___x_2788_, v___x_2789_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_);
}
else
{
lean_dec(v_name_2610_);
struct lean_results_1 _res = {v___y_2785_, v___y_2786_};
return _res;
}
}
}
else
{
uint8_t v_tag_2793_; 
lean_dec(v___y_2763_);
lean_dec(v_name_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_levelParams_2604_);
v_tag_2793_ = 1;
struct lean_results_1 _res = {v___y_2777_, v_tag_2793_};
return _res;
}
}
v___jp_2794_:
{
lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; 
lean_inc(v_name_2603_);
v___x_2799_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2603_);
v___x_2800_ = lean_box(0);
lean_inc(v_levelParams_2604_);
v___x_2801_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2604_, v___x_2800_);
v___x_2802_ = l_Lean_mkConst(v___x_2799_, v___x_2801_);
if (v_useCongr_2593_ == 0)
{
lean_object* v___y_2803_; uint8_t v___y_2804_; 
lean_dec(v_numFields_2602_);
lean_dec_ref(v_ctor_2590_);
lean_inc_ref(v_andEqs_2592_);
lean_inc_ref(v_eq_2591_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2603_, v_eq_2591_, v_andEqs_2592_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2803_ = _res.v0;
v___y_2804_ = _res.v1;
}
if (v___y_2804_ == 0)
{
v___y_2766_ = v___x_2800_;
v___y_2767_ = v___x_2802_;
v_rev_2768_ = v___y_2803_;
v___y_2769_ = v___y_2795_;
v___y_2770_ = v___y_2796_;
v___y_2771_ = v___y_2797_;
v___y_2772_ = v___y_2798_;
goto v___jp_2765_;
}
else
{
uint8_t v_tag_2805_; 
lean_dec_ref(v___x_2802_);
lean_dec(v___y_2763_);
lean_dec(v_name_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_levelParams_2604_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
v_tag_2805_ = 1;
struct lean_results_1 _res = {v___y_2803_, v_tag_2805_};
return _res;
}
}
else
{
lean_object* v___y_2806_; uint8_t v___y_2807_; 
lean_dec(v_name_2603_);
lean_inc_ref(v_andEqs_2592_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2590_, v_andEqs_2592_, v_numFields_2602_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2806_ = _res.v0;
v___y_2807_ = _res.v1;
}
if (v___y_2807_ == 0)
{
v___y_2766_ = v___x_2800_;
v___y_2767_ = v___x_2802_;
v_rev_2768_ = v___y_2806_;
v___y_2769_ = v___y_2795_;
v___y_2770_ = v___y_2796_;
v___y_2771_ = v___y_2797_;
v___y_2772_ = v___y_2798_;
goto v___jp_2765_;
}
else
{
uint8_t v_tag_2808_; 
lean_dec_ref(v___x_2802_);
lean_dec(v___y_2763_);
lean_dec(v_name_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_levelParams_2604_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
v_tag_2808_ = 1;
struct lean_results_1 _res = {v___y_2806_, v_tag_2808_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2814_; 
lean_dec(v_name_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_levelParams_2604_);
lean_dec(v_name_2603_);
lean_dec(v_numFields_2602_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
lean_dec_ref(v_ctor_2590_);
v_tag_2814_ = 1;
struct lean_results_1 _res = {v___y_2763_, v_tag_2814_};
return _res;
}
}
else
{
uint8_t v_tag_2815_; 
lean_dec(v_name_2610_);
lean_del_object(v___x_2606_);
lean_dec(v_levelParams_2604_);
lean_dec(v_name_2603_);
lean_dec(v_numFields_2602_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
lean_dec_ref(v_ctor_2590_);
v_tag_2815_ = 1;
struct lean_results_1 _res = {v___y_2760_, v_tag_2815_};
return _res;
}
}
else
{
lean_del_object(v___x_2606_);
goto v___jp_2724_;
}
}
else
{
lean_del_object(v___x_2606_);
goto v___jp_2724_;
}
v___jp_2659_:
{
lean_object* v___x_2663_; double v___x_2664_; double v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; 
v___x_2663_ = lean_io_get_num_heartbeats();
v___x_2664_ = lean_float_of_nat(v___y_2661_);
lean_dec(v___y_2661_);
v___x_2665_ = lean_float_of_nat(v___x_2663_);
lean_dec(v___x_2663_);
v___x_2666_ = lean_box_float(v___x_2664_);
v___x_2667_ = lean_box_float(v___x_2665_);
v___x_2668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2668_, 0, v___x_2666_);
lean_ctor_set(v___x_2668_, 1, v___x_2667_);
v___x_2669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2669_, 0, v_a_2662_);
lean_ctor_set(v___x_2669_, 1, v___x_2668_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_2655_, v_hasTrace_2609_, v___x_2656_, v_options_2601_, v___x_2658_, v___y_2660_, v___f_2654_, v___x_2669_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
}
v___jp_2672_:
{
lean_object* v___x_2676_; 
v___x_2676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2676_, 0, v_a_2675_);
v___y_2660_ = v___y_2674_;
v___y_2661_ = v___y_2673_;
v_a_2662_ = v___x_2676_;
goto v___jp_2659_;
}
v___jp_2677_:
{
if (lean_ptr_tag(v___y_2680_) == 0)
{
lean_object* v_a_2681_; lean_object* v___x_2683_; uint8_t v_isShared_2684_; uint8_t v_isSharedCheck_2688_; 
v_a_2681_ = lean_ctor_get(v___y_2680_, 0);
v_isSharedCheck_2688_ = !lean_is_exclusive(v___y_2680_);
if (v_isSharedCheck_2688_ == 0)
{
v___x_2683_ = v___y_2680_;
v_isShared_2684_ = v_isSharedCheck_2688_;
goto v_resetjp_2682_;
}
else
{
lean_inc(v_a_2681_);
lean_dec(v___y_2680_);
v___x_2683_ = lean_box(0);
v_isShared_2684_ = v_isSharedCheck_2688_;
goto v_resetjp_2682_;
}
v_resetjp_2682_:
{
lean_object* v___x_2686_; 
if (v_isShared_2684_ == 0)
{
lean_ctor_set_tag(v___x_2683_, 1);
v___x_2686_ = v___x_2683_;
goto v_reusejp_2685_;
}
else
{
lean_object* v_reuseFailAlloc_2687_; 
v_reuseFailAlloc_2687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2687_, 0, v_a_2681_);
v___x_2686_ = v_reuseFailAlloc_2687_;
goto v_reusejp_2685_;
}
v_reusejp_2685_:
{
v___y_2660_ = v___y_2679_;
v___y_2661_ = v___y_2678_;
v_a_2662_ = v___x_2686_;
goto v___jp_2659_;
}
}
}
else
{
lean_object* v_a_2689_; 
v_a_2689_ = lean_ctor_get(v___y_2680_, 0);
lean_inc(v_a_2689_);
lean_dec_ref_known(v___y_2680_, 1);
v___y_2673_ = v___y_2678_;
v___y_2674_ = v___y_2679_;
v_a_2675_ = v_a_2689_;
goto v___jp_2672_;
}
}
v___jp_2690_:
{
lean_object* v___x_2694_; double v___x_2695_; double v___x_2696_; double v___x_2697_; double v___x_2698_; double v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; 
v___x_2694_ = lean_io_mono_nanos_now();
v___x_2695_ = lean_float_of_nat(v___y_2691_);
lean_dec(v___y_2691_);
v___x_2696_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2697_ = lean_float_div(v___x_2695_, v___x_2696_);
v___x_2698_ = lean_float_of_nat(v___x_2694_);
lean_dec(v___x_2694_);
v___x_2699_ = lean_float_div(v___x_2698_, v___x_2696_);
v___x_2700_ = lean_box_float(v___x_2697_);
v___x_2701_ = lean_box_float(v___x_2699_);
v___x_2702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2702_, 0, v___x_2700_);
lean_ctor_set(v___x_2702_, 1, v___x_2701_);
v___x_2703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2703_, 0, v_a_2693_);
lean_ctor_set(v___x_2703_, 1, v___x_2702_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_2655_, v_hasTrace_2609_, v___x_2656_, v_options_2601_, v___x_2658_, v___y_2692_, v___f_2654_, v___x_2703_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
}
v___jp_2706_:
{
lean_object* v___x_2710_; 
v___x_2710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2710_, 0, v_a_2709_);
v___y_2691_ = v___y_2707_;
v___y_2692_ = v___y_2708_;
v_a_2693_ = v___x_2710_;
goto v___jp_2690_;
}
v___jp_2711_:
{
if (lean_ptr_tag(v___y_2714_) == 0)
{
lean_object* v_a_2715_; lean_object* v___x_2717_; uint8_t v_isShared_2718_; uint8_t v_isSharedCheck_2722_; 
v_a_2715_ = lean_ctor_get(v___y_2714_, 0);
v_isSharedCheck_2722_ = !lean_is_exclusive(v___y_2714_);
if (v_isSharedCheck_2722_ == 0)
{
v___x_2717_ = v___y_2714_;
v_isShared_2718_ = v_isSharedCheck_2722_;
goto v_resetjp_2716_;
}
else
{
lean_inc(v_a_2715_);
lean_dec(v___y_2714_);
v___x_2717_ = lean_box(0);
v_isShared_2718_ = v_isSharedCheck_2722_;
goto v_resetjp_2716_;
}
v_resetjp_2716_:
{
lean_object* v___x_2720_; 
if (v_isShared_2718_ == 0)
{
lean_ctor_set_tag(v___x_2717_, 1);
v___x_2720_ = v___x_2717_;
goto v_reusejp_2719_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v_a_2715_);
v___x_2720_ = v_reuseFailAlloc_2721_;
goto v_reusejp_2719_;
}
v_reusejp_2719_:
{
v___y_2691_ = v___y_2712_;
v___y_2692_ = v___y_2713_;
v_a_2693_ = v___x_2720_;
goto v___jp_2690_;
}
}
}
else
{
lean_object* v_a_2723_; 
v_a_2723_ = lean_ctor_get(v___y_2714_, 0);
lean_inc(v_a_2723_);
lean_dec_ref_known(v___y_2714_, 1);
v___y_2707_ = v___y_2712_;
v___y_2708_ = v___y_2713_;
v_a_2709_ = v_a_2723_;
goto v___jp_2706_;
}
}
v___jp_2724_:
{
lean_object* v___y_2725_; uint8_t v___y_2726_; lean_object* v___x_2727_; uint8_t v___x_2728_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v_a_2597_);
v___y_2725_ = _res.v0;
v___y_2726_ = _res.v1;
}
v___x_2727_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2728_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_2601_, v___x_2727_);
if (v___x_2728_ == 0)
{
lean_object* v___x_2729_; lean_object* v___y_2730_; uint8_t v___y_2731_; 
v___x_2729_ = lean_io_mono_nanos_now();
lean_inc_ref(v_andEqs_2592_);
lean_inc_ref(v_eq_2591_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_eq_2591_, v_andEqs_2592_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2730_ = _res.v0;
v___y_2731_ = _res.v1;
}
if (v___y_2731_ == 0)
{
uint8_t v___x_2732_; lean_object* v___y_2733_; uint8_t v___y_2734_; 
v___x_2732_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_2589_, v___y_2730_, v___x_2728_, v_hasTrace_2609_, v_hasTrace_2609_, v___x_2732_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2733_ = _res.v0;
v___y_2734_ = _res.v1;
}
if (v___y_2734_ == 0)
{
if (v___x_2658_ == 0)
{
lean_object* v___x_2735_; lean_object* v___x_2736_; 
v___x_2735_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(v_name_2603_, v_levelParams_2604_, v_xs_2589_, v_eq_2591_, v_andEqs_2592_, v___x_2728_, v_hasTrace_2609_, v___x_2732_, v_name_2610_, v___y_2733_, v_useCongr_2593_, v_ctor_2590_, v_numFields_2602_, v___x_2735_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___x_2736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2736_, 0, _res.v0);
}
v___y_2712_ = v___x_2729_;
v___y_2713_ = v___y_2725_;
v___y_2714_ = v___x_2736_;
goto v___jp_2711_;
}
else
{
lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___y_2740_; uint8_t v___y_2741_; 
v___x_2737_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
lean_inc(v___y_2733_);
v___x_2738_ = l_Lean_MessageData_ofExpr(v___y_2733_);
v___x_2739_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2739_, 0, v___x_2737_);
lean_ctor_set(v___x_2739_, 1, v___x_2738_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_2655_, v___x_2739_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2740_ = _res.v0;
v___y_2741_ = _res.v1;
}
if (v___y_2741_ == 0)
{
lean_object* v___x_2742_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(v_name_2603_, v_levelParams_2604_, v_xs_2589_, v_eq_2591_, v_andEqs_2592_, v___x_2728_, v_hasTrace_2609_, v___x_2732_, v_name_2610_, v___y_2733_, v_useCongr_2593_, v_ctor_2590_, v_numFields_2602_, v___y_2740_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___x_2742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2742_, 0, _res.v0);
}
v___y_2712_ = v___x_2729_;
v___y_2713_ = v___y_2725_;
v___y_2714_ = v___x_2742_;
goto v___jp_2711_;
}
else
{
lean_dec(v___y_2733_);
lean_dec(v_name_2610_);
lean_dec(v_levelParams_2604_);
lean_dec(v_name_2603_);
lean_dec(v_numFields_2602_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
lean_dec_ref(v_ctor_2590_);
v___y_2707_ = v___x_2729_;
v___y_2708_ = v___y_2725_;
v_a_2709_ = v___y_2740_;
goto v___jp_2706_;
}
}
}
else
{
lean_dec(v_name_2610_);
lean_dec(v_levelParams_2604_);
lean_dec(v_name_2603_);
lean_dec(v_numFields_2602_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
lean_dec_ref(v_ctor_2590_);
v___y_2707_ = v___x_2729_;
v___y_2708_ = v___y_2725_;
v_a_2709_ = v___y_2733_;
goto v___jp_2706_;
}
}
else
{
lean_dec(v_name_2610_);
lean_dec(v_levelParams_2604_);
lean_dec(v_name_2603_);
lean_dec(v_numFields_2602_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
lean_dec_ref(v_ctor_2590_);
v___y_2707_ = v___x_2729_;
v___y_2708_ = v___y_2725_;
v_a_2709_ = v___y_2730_;
goto v___jp_2706_;
}
}
else
{
lean_object* v___x_2743_; lean_object* v___y_2744_; uint8_t v___y_2745_; 
v___x_2743_ = lean_io_get_num_heartbeats();
lean_inc_ref(v_andEqs_2592_);
lean_inc_ref(v_eq_2591_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_eq_2591_, v_andEqs_2592_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2744_ = _res.v0;
v___y_2745_ = _res.v1;
}
if (v___y_2745_ == 0)
{
uint8_t v___x_2746_; uint8_t v___x_2747_; lean_object* v___y_2748_; uint8_t v___y_2749_; 
v___x_2746_ = 0;
v___x_2747_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_xs_2589_, v___y_2744_, v___x_2746_, v___x_2728_, v___x_2728_, v___x_2747_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2748_ = _res.v0;
v___y_2749_ = _res.v1;
}
if (v___y_2749_ == 0)
{
if (v___x_2658_ == 0)
{
lean_object* v___x_2750_; lean_object* v___x_2751_; 
v___x_2750_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(v_name_2603_, v_levelParams_2604_, v_xs_2589_, v_eq_2591_, v_andEqs_2592_, v___x_2746_, v___x_2728_, v___x_2747_, v_name_2610_, v___y_2748_, v_useCongr_2593_, v_ctor_2590_, v_numFields_2602_, v___x_2750_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___x_2751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2751_, 0, _res.v0);
}
v___y_2678_ = v___x_2743_;
v___y_2679_ = v___y_2725_;
v___y_2680_ = v___x_2751_;
goto v___jp_2677_;
}
else
{
lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___y_2755_; uint8_t v___y_2756_; 
v___x_2752_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
lean_inc(v___y_2748_);
v___x_2753_ = l_Lean_MessageData_ofExpr(v___y_2748_);
v___x_2754_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2754_, 0, v___x_2752_);
lean_ctor_set(v___x_2754_, 1, v___x_2753_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_2655_, v___x_2754_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___y_2755_ = _res.v0;
v___y_2756_ = _res.v1;
}
if (v___y_2756_ == 0)
{
lean_object* v___x_2757_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(v_name_2603_, v_levelParams_2604_, v_xs_2589_, v_eq_2591_, v_andEqs_2592_, v___x_2746_, v___x_2728_, v___x_2747_, v_name_2610_, v___y_2748_, v_useCongr_2593_, v_ctor_2590_, v_numFields_2602_, v___y_2755_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
v___x_2757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2757_, 0, _res.v0);
}
v___y_2678_ = v___x_2743_;
v___y_2679_ = v___y_2725_;
v___y_2680_ = v___x_2757_;
goto v___jp_2677_;
}
else
{
lean_dec(v___y_2748_);
lean_dec(v_name_2610_);
lean_dec(v_levelParams_2604_);
lean_dec(v_name_2603_);
lean_dec(v_numFields_2602_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
lean_dec_ref(v_ctor_2590_);
v___y_2673_ = v___x_2743_;
v___y_2674_ = v___y_2725_;
v_a_2675_ = v___y_2755_;
goto v___jp_2672_;
}
}
}
else
{
lean_dec(v_name_2610_);
lean_dec(v_levelParams_2604_);
lean_dec(v_name_2603_);
lean_dec(v_numFields_2602_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
lean_dec_ref(v_ctor_2590_);
v___y_2673_ = v___x_2743_;
v___y_2674_ = v___y_2725_;
v_a_2675_ = v___y_2748_;
goto v___jp_2672_;
}
}
else
{
lean_dec(v_name_2610_);
lean_dec(v_levelParams_2604_);
lean_dec(v_name_2603_);
lean_dec(v_numFields_2602_);
lean_dec_ref(v_andEqs_2592_);
lean_dec_ref(v_eq_2591_);
lean_dec_ref(v_ctor_2590_);
v___y_2673_ = v___x_2743_;
v___y_2674_ = v___y_2725_;
v_a_2675_ = v___y_2744_;
goto v___jp_2672_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___boxed(lean_object* v_ctorVal_2818_, lean_object* v_xs_2819_, lean_object* v_ctor_2820_, lean_object* v_eq_2821_, lean_object* v_andEqs_2822_, lean_object* v_useCongr_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_, lean_object* v_a_2828_){
_start:
{
uint8_t v_useCongr_boxed_2829_; lean_object* v_res_2830_; 
v_useCongr_boxed_2829_ = lean_unbox(v_useCongr_2823_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(v_ctorVal_2818_, v_xs_2819_, v_ctor_2820_, v_eq_2821_, v_andEqs_2822_, v_useCongr_boxed_2829_, v_a_2824_, v_a_2825_, v_a_2826_, v_a_2827_);
v_res_2830_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2830_, 0, _res.v0);
}
lean_dec(v_a_2827_);
lean_dec_ref(v_a_2826_);
lean_dec(v_a_2825_);
lean_dec_ref(v_a_2824_);
lean_dec_ref(v_xs_2819_);
return v_res_2830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0___boxed(lean_object** _args){
lean_object* v_i_2831_ = _args[0];
lean_object* v_body_2832_ = _args[1];
lean_object* v_args2_2833_ = _args[2];
lean_object* v_args2New_2834_ = _args[3];
lean_object* v_nondep_2835_ = _args[4];
lean_object* v_ctorVal_2836_ = _args[5];
lean_object* v_us_2837_ = _args[6];
lean_object* v_params_2838_ = _args[7];
lean_object* v_args1_2839_ = _args[8];
lean_object* v_resultType_2840_ = _args[9];
lean_object* v___x_2841_ = _args[10];
lean_object* v_type_2842_ = _args[11];
lean_object* v_arg2_2843_ = _args[12];
lean_object* v___y_2844_ = _args[13];
lean_object* v___y_2845_ = _args[14];
lean_object* v___y_2846_ = _args[15];
lean_object* v___y_2847_ = _args[16];
lean_object* v___y_2848_ = _args[17];
_start:
{
uint8_t v_nondep_boxed_2849_; uint8_t v___x_1071__boxed_2850_; lean_object* v_res_2851_; 
v_nondep_boxed_2849_ = lean_unbox(v_nondep_2835_);
v___x_1071__boxed_2850_ = lean_unbox(v___x_2841_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0(v_i_2831_, v_body_2832_, v_args2_2833_, v_args2New_2834_, v_nondep_boxed_2849_, v_ctorVal_2836_, v_us_2837_, v_params_2838_, v_args1_2839_, v_resultType_2840_, v___x_1071__boxed_2850_, v_type_2842_, v_arg2_2843_, v___y_2844_, v___y_2845_, v___y_2846_, v___y_2847_);
v_res_2851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2851_, 0, _res.v0);
}
lean_dec(v___y_2847_);
lean_dec_ref(v___y_2846_);
lean_dec(v___y_2845_);
lean_dec_ref(v___y_2844_);
lean_dec_ref(v_type_2842_);
lean_dec_ref(v_body_2832_);
lean_dec(v_i_2831_);
return v_res_2851_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1(void){
_start:
{
lean_object* v___x_2853_; lean_object* v___x_2854_; 
v___x_2853_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__0));
v___x_2854_ = l_Lean_stringToMessageData(v___x_2853_);
return v___x_2854_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(lean_object* v_ctorVal_2855_, lean_object* v_us_2856_, lean_object* v_params_2857_, lean_object* v_args1_2858_, lean_object* v_resultType_2859_, lean_object* v_i_2860_, lean_object* v_type_2861_, lean_object* v_args2_2862_, lean_object* v_args2New_2863_, uint8_t v_nondep_2864_, lean_object* v_a_2865_, lean_object* v_a_2866_, lean_object* v_a_2867_, lean_object* v_a_2868_){
_start:
{
lean_object* v___x_2870_; uint8_t v___x_2871_; 
v___x_2870_ = lean_array_get_size(v_args1_2858_);
v___x_2871_ = lean_nat_dec_lt(v_i_2860_, v___x_2870_);
if (v___x_2871_ == 0)
{
uint8_t v___x_2872_; lean_object* v___y_2873_; uint8_t v___y_2874_; 
lean_dec_ref(v_type_2861_);
lean_dec(v_i_2860_);
lean_dec_ref(v_resultType_2859_);
v___x_2872_ = 1;
lean_inc_ref(v_args2_2862_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v_args1_2858_, v_args2_2862_, v___x_2872_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_);
v___y_2873_ = _res.v0;
v___y_2874_ = _res.v1;
}
if (v___y_2874_ == 0)
{
lean_object* v___x_2875_; 
lean_inc(v___y_2873_);
v___x_2875_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f(v___y_2873_);
if (lean_obj_tag(v___x_2875_) == 1)
{
lean_object* v_toConstantVal_2876_; lean_object* v_val_2877_; lean_object* v_numFields_2878_; lean_object* v_name_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___y_2884_; uint8_t v___y_2885_; 
v_toConstantVal_2876_ = lean_ctor_get(v_ctorVal_2855_, 0);
v_val_2877_ = lean_ctor_get(v___x_2875_, 0);
lean_inc(v_val_2877_);
lean_dec_ref_known(v___x_2875_, 1);
v_numFields_2878_ = lean_ctor_get(v_ctorVal_2855_, 4);
v_name_2879_ = lean_ctor_get(v_toConstantVal_2876_, 0);
lean_inc(v_name_2879_);
v___x_2880_ = l_Lean_mkConst(v_name_2879_, v_us_2856_);
v___x_2881_ = l_Lean_mkAppN(v___x_2880_, v_params_2857_);
lean_inc_ref_n(v___x_2881_, 2);
v___x_2882_ = l_Lean_mkAppN(v___x_2881_, v_args1_2858_);
v___x_2883_ = l_Lean_mkAppN(v___x_2881_, v_args2_2862_);
lean_dec_ref(v_args2_2862_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_2882_, v___x_2883_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_);
v___y_2884_ = _res.v0;
v___y_2885_ = _res.v1;
}
if (v___y_2885_ == 0)
{
lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___y_2888_; uint8_t v___y_2889_; 
v___x_2886_ = l_Array_append___redArg(v_params_2857_, v_args1_2858_);
lean_dec_ref(v_args1_2858_);
v___x_2887_ = l_Array_append___redArg(v___x_2886_, v_args2New_2863_);
lean_dec_ref(v_args2New_2863_);
lean_inc(v_val_2877_);
lean_inc(v___y_2884_);
lean_inc_ref(v___x_2887_);
lean_inc_ref(v_ctorVal_2855_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem(v_ctorVal_2855_, v___x_2887_, v___y_2884_, v_val_2877_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_);
v___y_2888_ = _res.v0;
v___y_2889_ = _res.v1;
}
if (v___y_2889_ == 0)
{
lean_dec(v___y_2888_);
if (v_nondep_2864_ == 0)
{
lean_object* v___y_2890_; uint8_t v___y_2891_; 
lean_dec(v___y_2873_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(v_ctorVal_2855_, v___x_2887_, v___x_2881_, v___y_2884_, v_val_2877_, v___x_2871_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_);
v___y_2890_ = _res.v0;
v___y_2891_ = _res.v1;
}
lean_dec_ref(v___x_2887_);
struct lean_results_1 _res = {v___y_2890_, v___y_2891_};
return _res;
}
else
{
lean_object* v___x_2892_; uint8_t v___x_2893_; lean_object* v___y_2894_; uint8_t v___y_2895_; 
v___x_2892_ = lean_array_get_size(v___y_2873_);
lean_dec(v___y_2873_);
v___x_2893_ = lean_nat_dec_eq(v___x_2892_, v_numFields_2878_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(v_ctorVal_2855_, v___x_2887_, v___x_2881_, v___y_2884_, v_val_2877_, v___x_2893_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_);
v___y_2894_ = _res.v0;
v___y_2895_ = _res.v1;
}
lean_dec_ref(v___x_2887_);
struct lean_results_1 _res = {v___y_2894_, v___y_2895_};
return _res;
}
}
else
{
lean_dec_ref(v___x_2887_);
lean_dec(v___y_2884_);
lean_dec_ref(v___x_2881_);
lean_dec(v_val_2877_);
lean_dec(v___y_2873_);
lean_dec_ref(v_ctorVal_2855_);
struct lean_results_1 _res = {v___y_2888_, v___y_2889_};
return _res;
}
}
else
{
uint8_t v_tag_2896_; 
lean_dec_ref(v___x_2881_);
lean_dec(v_val_2877_);
lean_dec(v___y_2873_);
lean_dec_ref(v_args2New_2863_);
lean_dec_ref(v_args1_2858_);
lean_dec_ref(v_params_2857_);
lean_dec_ref(v_ctorVal_2855_);
v_tag_2896_ = 1;
struct lean_results_1 _res = {v___y_2884_, v_tag_2896_};
return _res;
}
}
else
{
lean_object* v___x_2897_; uint8_t v_tag_2898_; 
lean_dec(v___x_2875_);
lean_dec(v___y_2873_);
lean_dec_ref(v_args2New_2863_);
lean_dec_ref(v_args2_2862_);
lean_dec_ref(v_args1_2858_);
lean_dec_ref(v_params_2857_);
lean_dec(v_us_2856_);
lean_dec_ref(v_ctorVal_2855_);
v___x_2897_ = lean_box(0);
v_tag_2898_ = 0;
struct lean_results_1 _res = {v___x_2897_, v_tag_2898_};
return _res;
}
}
else
{
uint8_t v_tag_2899_; 
lean_dec_ref(v_args2New_2863_);
lean_dec_ref(v_args2_2862_);
lean_dec_ref(v_args1_2858_);
lean_dec_ref(v_params_2857_);
lean_dec(v_us_2856_);
lean_dec_ref(v_ctorVal_2855_);
v_tag_2899_ = 1;
struct lean_results_1 _res = {v___y_2873_, v_tag_2899_};
return _res;
}
}
else
{
lean_object* v___x_2900_; 
lean_inc_ref(v_type_2861_);
v___x_2900_ = lean_whnf(v_type_2861_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_);
if (lean_ptr_tag(v___x_2900_) == 0)
{
lean_object* v_a_2901_; 
v_a_2901_ = lean_ctor_get(v___x_2900_, 0);
lean_inc(v_a_2901_);
lean_dec_ref_known(v___x_2900_, 1);
if (lean_obj_tag(v_a_2901_) == 7)
{
lean_object* v_binderName_2902_; lean_object* v_binderType_2903_; lean_object* v_body_2904_; lean_object* v_lctx_2905_; lean_object* v___x_2906_; uint8_t v___x_2907_; 
v_binderName_2902_ = lean_ctor_get(v_a_2901_, 0);
lean_inc(v_binderName_2902_);
v_binderType_2903_ = lean_ctor_get(v_a_2901_, 1);
lean_inc_ref(v_binderType_2903_);
v_body_2904_ = lean_ctor_get(v_a_2901_, 2);
lean_inc_ref(v_body_2904_);
lean_dec_ref_known(v_a_2901_, 3);
v_lctx_2905_ = lean_ctor_get(v_a_2865_, 2);
v___x_2906_ = lean_array_fget_borrowed(v_args1_2858_, v_i_2860_);
lean_inc(v___x_2906_);
lean_inc_ref(v_lctx_2905_);
v___x_2907_ = l_Lean_Meta_occursOrInType(v_lctx_2905_, v___x_2906_, v_resultType_2859_);
if (v___x_2907_ == 0)
{
lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___f_2910_; 
v___x_2908_ = lean_box(v_nondep_2864_);
v___x_2909_ = lean_box(v___x_2907_);
v___f_2910_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0___boxed), 18, 12);
lean_closure_set(v___f_2910_, 0, v_i_2860_);
lean_closure_set(v___f_2910_, 1, v_body_2904_);
lean_closure_set(v___f_2910_, 2, v_args2_2862_);
lean_closure_set(v___f_2910_, 3, v_args2New_2863_);
lean_closure_set(v___f_2910_, 4, v___x_2908_);
lean_closure_set(v___f_2910_, 5, v_ctorVal_2855_);
lean_closure_set(v___f_2910_, 6, v_us_2856_);
lean_closure_set(v___f_2910_, 7, v_params_2857_);
lean_closure_set(v___f_2910_, 8, v_args1_2858_);
lean_closure_set(v___f_2910_, 9, v_resultType_2859_);
lean_closure_set(v___f_2910_, 10, v___x_2909_);
lean_closure_set(v___f_2910_, 11, v_type_2861_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v_binderName_2902_, v_binderType_2903_, v___f_2910_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_);
}
else
{
lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; uint8_t v___x_2917_; 
lean_dec_ref(v_binderType_2903_);
lean_dec(v_binderName_2902_);
lean_dec_ref(v_type_2861_);
v___x_2913_ = lean_unsigned_to_nat(1u);
v___x_2914_ = lean_nat_add(v_i_2860_, v___x_2913_);
lean_dec(v_i_2860_);
v___x_2915_ = lean_expr_instantiate1(v_body_2904_, v___x_2906_);
lean_dec_ref(v_body_2904_);
lean_inc(v___x_2906_);
v___x_2916_ = lean_array_push(v_args2_2862_, v___x_2906_);
v___x_2917_ = 0;
v_i_2860_ = v___x_2914_;
v_type_2861_ = v___x_2915_;
v_args2_2862_ = v___x_2916_;
v_nondep_2864_ = v___x_2917_;
goto _start;
}
}
else
{
lean_object* v_toConstantVal_2920_; lean_object* v_name_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; 
lean_dec(v_a_2901_);
lean_dec_ref(v_args2New_2863_);
lean_dec_ref(v_args2_2862_);
lean_dec_ref(v_type_2861_);
lean_dec(v_i_2860_);
lean_dec_ref(v_resultType_2859_);
lean_dec_ref(v_args1_2858_);
lean_dec_ref(v_params_2857_);
lean_dec(v_us_2856_);
v_toConstantVal_2920_ = lean_ctor_get(v_ctorVal_2855_, 0);
lean_inc_ref(v_toConstantVal_2920_);
lean_dec_ref(v_ctorVal_2855_);
v_name_2921_ = lean_ctor_get(v_toConstantVal_2920_, 0);
lean_inc(v_name_2921_);
lean_dec_ref(v_toConstantVal_2920_);
v___x_2922_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1);
v___x_2923_ = l_Lean_MessageData_ofName(v_name_2921_);
v___x_2924_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2924_, 0, v___x_2922_);
lean_ctor_set(v___x_2924_, 1, v___x_2923_);
v___x_2925_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_2926_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2926_, 0, v___x_2924_);
lean_ctor_set(v___x_2926_, 1, v___x_2925_);
return l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_2926_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_);
}
}
else
{
lean_object* v_a_2929_; uint8_t v_tag_2930_; 
lean_dec_ref(v_args2New_2863_);
lean_dec_ref(v_args2_2862_);
lean_dec_ref(v_type_2861_);
lean_dec(v_i_2860_);
lean_dec_ref(v_resultType_2859_);
lean_dec_ref(v_args1_2858_);
lean_dec_ref(v_params_2857_);
lean_dec(v_us_2856_);
lean_dec_ref(v_ctorVal_2855_);
v_a_2929_ = lean_ctor_get(v___x_2900_, 0);
lean_inc(v_a_2929_);
lean_dec_ref_known(v___x_2900_, 1);
v_tag_2930_ = 1;
struct lean_results_1 _res = {v_a_2929_, v_tag_2930_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0(lean_object* v_i_2931_, lean_object* v_body_2932_, lean_object* v_args2_2933_, lean_object* v_args2New_2934_, uint8_t v_nondep_2935_, lean_object* v_ctorVal_2936_, lean_object* v_us_2937_, lean_object* v_params_2938_, lean_object* v_args1_2939_, lean_object* v_resultType_2940_, uint8_t v___x_2941_, lean_object* v_type_2942_, lean_object* v_arg2_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_){
_start:
{
lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; 
v___x_2949_ = lean_unsigned_to_nat(1u);
v___x_2950_ = lean_nat_add(v_i_2931_, v___x_2949_);
v___x_2951_ = lean_expr_instantiate1(v_body_2932_, v_arg2_2943_);
lean_inc_ref(v_arg2_2943_);
v___x_2952_ = lean_array_push(v_args2_2933_, v_arg2_2943_);
v___x_2953_ = lean_array_push(v_args2New_2934_, v_arg2_2943_);
if (v_nondep_2935_ == 0)
{
return l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_2936_, v_us_2937_, v_params_2938_, v_args1_2939_, v_resultType_2940_, v___x_2950_, v___x_2951_, v___x_2952_, v___x_2953_, v___x_2941_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_);
}
else
{
uint8_t v___x_2956_; 
v___x_2956_ = l_Lean_Expr_isArrow(v_type_2942_);
return l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_2936_, v_us_2937_, v_params_2938_, v_args1_2939_, v_resultType_2940_, v___x_2950_, v___x_2951_, v___x_2952_, v___x_2953_, v___x_2956_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___boxed(lean_object* v_ctorVal_2959_, lean_object* v_us_2960_, lean_object* v_params_2961_, lean_object* v_args1_2962_, lean_object* v_resultType_2963_, lean_object* v_i_2964_, lean_object* v_type_2965_, lean_object* v_args2_2966_, lean_object* v_args2New_2967_, lean_object* v_nondep_2968_, lean_object* v_a_2969_, lean_object* v_a_2970_, lean_object* v_a_2971_, lean_object* v_a_2972_, lean_object* v_a_2973_){
_start:
{
uint8_t v_nondep_boxed_2974_; lean_object* v_res_2975_; 
v_nondep_boxed_2974_ = lean_unbox(v_nondep_2968_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_2959_, v_us_2960_, v_params_2961_, v_args1_2962_, v_resultType_2963_, v_i_2964_, v_type_2965_, v_args2_2966_, v_args2New_2967_, v_nondep_boxed_2974_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
v_res_2975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2975_, 0, _res.v0);
}
lean_dec(v_a_2972_);
lean_dec_ref(v_a_2971_);
lean_dec(v_a_2970_);
lean_dec_ref(v_a_2969_);
return v_res_2975_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(lean_object* v_type_2976_, lean_object* v_maxFVars_x3f_2977_, lean_object* v_k_2978_, uint8_t v_cleanupAnnotations_2979_, uint8_t v_whnfType_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_){
_start:
{
lean_object* v___f_2986_; lean_object* v___y_2987_; uint8_t v___y_2988_; 
v___f_2986_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2986_, 0, v_k_2978_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_2976_, v_maxFVars_x3f_2977_, v___f_2986_, v_cleanupAnnotations_2979_, v_whnfType_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_);
v___y_2987_ = _res.v0;
v___y_2988_ = _res.v1;
}
if (v___y_2988_ == 0)
{
uint8_t v_tag_2989_; 
v_tag_2989_ = 0;
struct lean_results_1 _res = {v___y_2987_, v_tag_2989_};
return _res;
}
else
{
uint8_t v_tag_2990_; 
v_tag_2990_ = 1;
struct lean_results_1 _res = {v___y_2987_, v_tag_2990_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg___boxed(lean_object* v_type_2991_, lean_object* v_maxFVars_x3f_2992_, lean_object* v_k_2993_, lean_object* v_cleanupAnnotations_2994_, lean_object* v_whnfType_2995_, lean_object* v___y_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3001_; uint8_t v_whnfType_boxed_3002_; lean_object* v_res_3003_; 
v_cleanupAnnotations_boxed_3001_ = lean_unbox(v_cleanupAnnotations_2994_);
v_whnfType_boxed_3002_ = lean_unbox(v_whnfType_2995_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(v_type_2991_, v_maxFVars_x3f_2992_, v_k_2993_, v_cleanupAnnotations_boxed_3001_, v_whnfType_boxed_3002_, v___y_2996_, v___y_2997_, v___y_2998_, v___y_2999_);
v_res_3003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3003_, 0, _res.v0);
}
lean_dec(v___y_2999_);
lean_dec_ref(v___y_2998_);
lean_dec(v___y_2997_);
lean_dec_ref(v___y_2996_);
return v_res_3003_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0(lean_object* v_00_u03b1_3004_, lean_object* v_type_3005_, lean_object* v_maxFVars_x3f_3006_, lean_object* v_k_3007_, uint8_t v_cleanupAnnotations_3008_, uint8_t v_whnfType_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(v_type_3005_, v_maxFVars_x3f_3006_, v_k_3007_, v_cleanupAnnotations_3008_, v_whnfType_3009_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___boxed(lean_object* v_00_u03b1_3017_, lean_object* v_type_3018_, lean_object* v_maxFVars_x3f_3019_, lean_object* v_k_3020_, lean_object* v_cleanupAnnotations_3021_, lean_object* v_whnfType_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3028_; uint8_t v_whnfType_boxed_3029_; lean_object* v_res_3030_; 
v_cleanupAnnotations_boxed_3028_ = lean_unbox(v_cleanupAnnotations_3021_);
v_whnfType_boxed_3029_ = lean_unbox(v_whnfType_3022_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0(v_00_u03b1_3017_, v_type_3018_, v_maxFVars_x3f_3019_, v_k_3020_, v_cleanupAnnotations_boxed_3028_, v_whnfType_boxed_3029_, v___y_3023_, v___y_3024_, v___y_3025_, v___y_3026_);
v_res_3030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3030_, 0, _res.v0);
}
lean_dec(v___y_3026_);
lean_dec_ref(v___y_3025_);
lean_dec(v___y_3024_);
lean_dec_ref(v___y_3023_);
return v_res_3030_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0(lean_object* v_a_3031_, lean_object* v_type_3032_, lean_object* v_ctorVal_3033_, lean_object* v_us_3034_, lean_object* v_params_3035_, lean_object* v_type_3036_, lean_object* v_args1_3037_, lean_object* v_resultType_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_){
_start:
{
lean_object* v___x_3044_; lean_object* v___x_3045_; uint8_t v___x_3046_; 
v___x_3044_ = lean_unsigned_to_nat(0u);
v___x_3045_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_3046_ = lean_expr_eqv(v_a_3031_, v_type_3032_);
return l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_3033_, v_us_3034_, v_params_3035_, v_args1_3037_, v_resultType_3038_, v___x_3044_, v_type_3036_, v___x_3045_, v___x_3045_, v___x_3046_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0___boxed(lean_object* v_a_3049_, lean_object* v_type_3050_, lean_object* v_ctorVal_3051_, lean_object* v_us_3052_, lean_object* v_params_3053_, lean_object* v_type_3054_, lean_object* v_args1_3055_, lean_object* v_resultType_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_){
_start:
{
lean_object* v_res_3062_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0(v_a_3049_, v_type_3050_, v_ctorVal_3051_, v_us_3052_, v_params_3053_, v_type_3054_, v_args1_3055_, v_resultType_3056_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_);
v_res_3062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3062_, 0, _res.v0);
}
lean_dec(v___y_3060_);
lean_dec_ref(v___y_3059_);
lean_dec(v___y_3058_);
lean_dec_ref(v___y_3057_);
lean_dec_ref(v_type_3050_);
lean_dec_ref(v_a_3049_);
return v_res_3062_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1(lean_object* v_a_3063_, lean_object* v_type_3064_, lean_object* v_ctorVal_3065_, lean_object* v_us_3066_, lean_object* v_params_3067_, lean_object* v_type_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_){
_start:
{
lean_object* v___f_3074_; uint8_t v___x_3075_; 
lean_inc_ref(v_type_3068_);
v___f_3074_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0___boxed), 13, 6);
lean_closure_set(v___f_3074_, 0, v_a_3063_);
lean_closure_set(v___f_3074_, 1, v_type_3064_);
lean_closure_set(v___f_3074_, 2, v_ctorVal_3065_);
lean_closure_set(v___f_3074_, 3, v_us_3066_);
lean_closure_set(v___f_3074_, 4, v_params_3067_);
lean_closure_set(v___f_3074_, 5, v_type_3068_);
v___x_3075_ = 0;
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v_type_3068_, v___f_3074_, v___x_3075_, v___y_3069_, v___y_3070_, v___y_3071_, v___y_3072_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1___boxed(lean_object* v_a_3078_, lean_object* v_type_3079_, lean_object* v_ctorVal_3080_, lean_object* v_us_3081_, lean_object* v_params_3082_, lean_object* v_type_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_){
_start:
{
lean_object* v_res_3089_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1(v_a_3078_, v_type_3079_, v_ctorVal_3080_, v_us_3081_, v_params_3082_, v_type_3083_, v___y_3084_, v___y_3085_, v___y_3086_, v___y_3087_);
v_res_3089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3089_, 0, _res.v0);
}
lean_dec(v___y_3087_);
lean_dec_ref(v___y_3086_);
lean_dec(v___y_3085_);
lean_dec_ref(v___y_3084_);
return v_res_3089_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor(lean_object* v_ctorVal_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_){
_start:
{
lean_object* v_toConstantVal_3096_; lean_object* v_numParams_3097_; lean_object* v_levelParams_3098_; lean_object* v_type_3099_; lean_object* v___x_3100_; lean_object* v_us_3101_; lean_object* v___y_3102_; uint8_t v___y_3103_; 
v_toConstantVal_3096_ = lean_ctor_get(v_ctorVal_3090_, 0);
v_numParams_3097_ = lean_ctor_get(v_ctorVal_3090_, 3);
lean_inc(v_numParams_3097_);
v_levelParams_3098_ = lean_ctor_get(v_toConstantVal_3096_, 1);
v_type_3099_ = lean_ctor_get(v_toConstantVal_3096_, 2);
lean_inc_ref_n(v_type_3099_, 2);
v___x_3100_ = lean_box(0);
lean_inc(v_levelParams_3098_);
v_us_3101_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_3098_, v___x_3100_);
{
struct lean_results_1 _res = l_Lean_Meta_elimOptParam(v_type_3099_, v_a_3093_, v_a_3094_);
v___y_3102_ = _res.v0;
v___y_3103_ = _res.v1;
}
if (v___y_3103_ == 0)
{
lean_object* v___f_3104_; lean_object* v___x_3105_; uint8_t v___x_3106_; 
lean_inc(v___y_3102_);
v___f_3104_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1___boxed), 11, 4);
lean_closure_set(v___f_3104_, 0, v___y_3102_);
lean_closure_set(v___f_3104_, 1, v_type_3099_);
lean_closure_set(v___f_3104_, 2, v_ctorVal_3090_);
lean_closure_set(v___f_3104_, 3, v_us_3101_);
v___x_3105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3105_, 0, v_numParams_3097_);
v___x_3106_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(v___y_3102_, v___x_3105_, v___f_3104_, v___x_3106_, v___x_3106_, v_a_3091_, v_a_3092_, v_a_3093_, v_a_3094_);
}
else
{
uint8_t v_tag_3109_; 
lean_dec(v_us_3101_);
lean_dec_ref(v_type_3099_);
lean_dec(v_numParams_3097_);
lean_dec_ref(v_ctorVal_3090_);
v_tag_3109_ = 1;
struct lean_results_1 _res = {v___y_3102_, v_tag_3109_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___boxed(lean_object* v_ctorVal_3110_, lean_object* v_a_3111_, lean_object* v_a_3112_, lean_object* v_a_3113_, lean_object* v_a_3114_, lean_object* v_a_3115_){
_start:
{
lean_object* v_res_3116_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor(v_ctorVal_3110_, v_a_3111_, v_a_3112_, v_a_3113_, v_a_3114_);
v_res_3116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3116_, 0, _res.v0);
}
lean_dec(v_a_3114_);
lean_dec_ref(v_a_3113_);
lean_dec(v_a_3112_);
lean_dec_ref(v_a_3111_);
return v_res_3116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0(lean_object* v_name_3117_, lean_object* v_decl_3118_, lean_object* v_ref_3119_){
_start:
{
lean_object* v_defValue_3121_; lean_object* v_descr_3122_; lean_object* v_deprecation_x3f_3123_; lean_object* v___x_3124_; uint8_t v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; 
v_defValue_3121_ = lean_ctor_get(v_decl_3118_, 0);
v_descr_3122_ = lean_ctor_get(v_decl_3118_, 1);
v_deprecation_x3f_3123_ = lean_ctor_get(v_decl_3118_, 2);
v___x_3124_ = lean_alloc_ctor(1, 0, 1);
v___x_3125_ = lean_unbox(v_defValue_3121_);
lean_ctor_set_uint8(v___x_3124_, 0, v___x_3125_);
lean_inc(v_deprecation_x3f_3123_);
lean_inc_ref(v_descr_3122_);
lean_inc_n(v_name_3117_, 2);
v___x_3126_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3126_, 0, v_name_3117_);
lean_ctor_set(v___x_3126_, 1, v_ref_3119_);
lean_ctor_set(v___x_3126_, 2, v___x_3124_);
lean_ctor_set(v___x_3126_, 3, v_descr_3122_);
lean_ctor_set(v___x_3126_, 4, v_deprecation_x3f_3123_);
v___x_3127_ = lean_register_option(v_name_3117_, v___x_3126_);
if (lean_ptr_tag(v___x_3127_) == 0)
{
lean_object* v___x_3128_; uint8_t v_tag_3129_; 
lean_dec_ref_known(v___x_3127_, 1);
lean_inc(v_defValue_3121_);
v___x_3128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3128_, 0, v_name_3117_);
lean_ctor_set(v___x_3128_, 1, v_defValue_3121_);
v_tag_3129_ = 0;
struct lean_results_1 _res = {v___x_3128_, v_tag_3129_};
return _res;
}
else
{
lean_object* v_a_3130_; uint8_t v_tag_3131_; 
lean_dec(v_name_3117_);
v_a_3130_ = lean_ctor_get(v___x_3127_, 0);
lean_inc(v_a_3130_);
lean_dec_ref_known(v___x_3127_, 1);
v_tag_3131_ = 1;
struct lean_results_1 _res = {v_a_3130_, v_tag_3131_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_3132_, lean_object* v_decl_3133_, lean_object* v_ref_3134_, lean_object* v_a_3135_){
_start:
{
lean_object* v_res_3136_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0(v_name_3132_, v_decl_3133_, v_ref_3134_);
v_res_3136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3136_, 0, _res.v0);
}
lean_dec_ref(v_decl_3133_);
return v_res_3136_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; 
v___x_3151_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_));
v___x_3152_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_));
v___x_3153_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0(v___x_3151_, v___x_3152_, v___x_3153_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4____boxed(lean_object* v_a_3156_){
_start:
{
lean_object* v_res_3157_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_();
v_res_3157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3157_, 0, _res.v0);
}
return v_res_3157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(lean_object* v_lctx_3158_, lean_object* v_localInsts_3159_, lean_object* v_x_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_){
_start:
{
lean_object* v___y_3166_; uint8_t v___y_3167_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_3158_, v_localInsts_3159_, v_x_3160_, v___y_3161_, v___y_3162_, v___y_3163_, v___y_3164_);
v___y_3166_ = _res.v0;
v___y_3167_ = _res.v1;
}
if (v___y_3167_ == 0)
{
uint8_t v_tag_3168_; 
v_tag_3168_ = 0;
struct lean_results_1 _res = {v___y_3166_, v_tag_3168_};
return _res;
}
else
{
uint8_t v_tag_3169_; 
v_tag_3169_ = 1;
struct lean_results_1 _res = {v___y_3166_, v_tag_3169_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg___boxed(lean_object* v_lctx_3170_, lean_object* v_localInsts_3171_, lean_object* v_x_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_){
_start:
{
lean_object* v_res_3178_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v_lctx_3170_, v_localInsts_3171_, v_x_3172_, v___y_3173_, v___y_3174_, v___y_3175_, v___y_3176_);
v_res_3178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3178_, 0, _res.v0);
}
lean_dec(v___y_3176_);
lean_dec_ref(v___y_3175_);
lean_dec(v___y_3174_);
lean_dec_ref(v___y_3173_);
return v_res_3178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5(lean_object* v_00_u03b1_3179_, lean_object* v_lctx_3180_, lean_object* v_localInsts_3181_, lean_object* v_x_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_){
_start:
{
return l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v_lctx_3180_, v_localInsts_3181_, v_x_3182_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___boxed(lean_object* v_00_u03b1_3190_, lean_object* v_lctx_3191_, lean_object* v_localInsts_3192_, lean_object* v_x_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_){
_start:
{
lean_object* v_res_3199_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5(v_00_u03b1_3190_, v_lctx_3191_, v_localInsts_3192_, v_x_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_);
v_res_3199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3199_, 0, _res.v0);
}
lean_dec(v___y_3197_);
lean_dec_ref(v___y_3196_);
lean_dec(v___y_3195_);
lean_dec_ref(v___y_3194_);
return v_res_3199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkInjectiveTheorems___lam__0(lean_object* v_declName_3200_, lean_object* v_x_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_){
_start:
{
lean_object* v___x_3207_; uint8_t v_tag_3208_; 
v___x_3207_ = l_Lean_MessageData_ofName(v_declName_3200_);
v_tag_3208_ = 0;
struct lean_results_1 _res = {v___x_3207_, v_tag_3208_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__0___boxed(lean_object* v_declName_3209_, lean_object* v_x_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_){
_start:
{
lean_object* v_res_3216_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkInjectiveTheorems___lam__0(v_declName_3209_, v_x_3210_, v___y_3211_, v___y_3212_, v___y_3213_, v___y_3214_);
v_res_3216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3216_, 0, _res.v0);
}
lean_dec(v___y_3214_);
lean_dec_ref(v___y_3213_);
lean_dec(v___y_3212_);
lean_dec_ref(v___y_3211_);
lean_dec_ref(v_x_3210_);
return v_res_3216_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_3217_; 
v___x_3217_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_3217_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_3218_; lean_object* v___x_3219_; 
v___x_3218_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_3219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3219_, 0, v___x_3218_);
return v___x_3219_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg(){
_start:
{
lean_object* v___x_3221_; 
v___x_3221_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1);
return v___x_3221_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___boxed(lean_object* v___dummy_3222_){
_start:
{
lean_object* v_res_3223_; 
v_res_3223_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg();
return v_res_3223_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_3224_; lean_object* v___x_3225_; 
v___x_3224_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_3225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3225_, 0, v___x_3224_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg(){
_start:
{
lean_object* v___x_3227_; 
v___x_3227_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0);
return v___x_3227_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___boxed(lean_object* v___dummy_3228_){
_start:
{
lean_object* v_res_3229_; 
v_res_3229_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg();
return v_res_3229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(lean_object* v___y_3230_, uint8_t v_isExporting_3231_, lean_object* v___x_3232_, lean_object* v___y_3233_, lean_object* v___x_3234_, lean_object* v_a_x3f_3235_){
_start:
{
lean_object* v___x_3237_; lean_object* v_env_3238_; lean_object* v_nextMacroScope_3239_; lean_object* v_ngen_3240_; lean_object* v_auxDeclNGen_3241_; lean_object* v_traceState_3242_; lean_object* v_recordedDeps_3243_; lean_object* v_messages_3244_; lean_object* v_infoState_3245_; lean_object* v_snapshotTasks_3246_; lean_object* v___x_3248_; uint8_t v_isShared_3249_; uint8_t v_isSharedCheck_3271_; 
v___x_3237_ = lean_st_ref_take(v___y_3230_);
v_env_3238_ = lean_ctor_get(v___x_3237_, 0);
v_nextMacroScope_3239_ = lean_ctor_get(v___x_3237_, 1);
v_ngen_3240_ = lean_ctor_get(v___x_3237_, 2);
v_auxDeclNGen_3241_ = lean_ctor_get(v___x_3237_, 3);
v_traceState_3242_ = lean_ctor_get(v___x_3237_, 4);
v_recordedDeps_3243_ = lean_ctor_get(v___x_3237_, 6);
v_messages_3244_ = lean_ctor_get(v___x_3237_, 7);
v_infoState_3245_ = lean_ctor_get(v___x_3237_, 8);
v_snapshotTasks_3246_ = lean_ctor_get(v___x_3237_, 9);
v_isSharedCheck_3271_ = !lean_is_exclusive(v___x_3237_);
if (v_isSharedCheck_3271_ == 0)
{
lean_object* v_unused_3272_; 
v_unused_3272_ = lean_ctor_get(v___x_3237_, 5);
lean_dec(v_unused_3272_);
v___x_3248_ = v___x_3237_;
v_isShared_3249_ = v_isSharedCheck_3271_;
goto v_resetjp_3247_;
}
else
{
lean_inc(v_snapshotTasks_3246_);
lean_inc(v_infoState_3245_);
lean_inc(v_messages_3244_);
lean_inc(v_recordedDeps_3243_);
lean_inc(v_traceState_3242_);
lean_inc(v_auxDeclNGen_3241_);
lean_inc(v_ngen_3240_);
lean_inc(v_nextMacroScope_3239_);
lean_inc(v_env_3238_);
lean_dec(v___x_3237_);
v___x_3248_ = lean_box(0);
v_isShared_3249_ = v_isSharedCheck_3271_;
goto v_resetjp_3247_;
}
v_resetjp_3247_:
{
lean_object* v___x_3250_; lean_object* v___x_3252_; 
v___x_3250_ = l_Lean_Environment_setExporting(v_env_3238_, v_isExporting_3231_);
if (v_isShared_3249_ == 0)
{
lean_ctor_set(v___x_3248_, 5, v___x_3232_);
lean_ctor_set(v___x_3248_, 0, v___x_3250_);
v___x_3252_ = v___x_3248_;
goto v_reusejp_3251_;
}
else
{
lean_object* v_reuseFailAlloc_3270_; 
v_reuseFailAlloc_3270_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3270_, 0, v___x_3250_);
lean_ctor_set(v_reuseFailAlloc_3270_, 1, v_nextMacroScope_3239_);
lean_ctor_set(v_reuseFailAlloc_3270_, 2, v_ngen_3240_);
lean_ctor_set(v_reuseFailAlloc_3270_, 3, v_auxDeclNGen_3241_);
lean_ctor_set(v_reuseFailAlloc_3270_, 4, v_traceState_3242_);
lean_ctor_set(v_reuseFailAlloc_3270_, 5, v___x_3232_);
lean_ctor_set(v_reuseFailAlloc_3270_, 6, v_recordedDeps_3243_);
lean_ctor_set(v_reuseFailAlloc_3270_, 7, v_messages_3244_);
lean_ctor_set(v_reuseFailAlloc_3270_, 8, v_infoState_3245_);
lean_ctor_set(v_reuseFailAlloc_3270_, 9, v_snapshotTasks_3246_);
v___x_3252_ = v_reuseFailAlloc_3270_;
goto v_reusejp_3251_;
}
v_reusejp_3251_:
{
lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v_mctx_3255_; lean_object* v_zetaDeltaFVarIds_3256_; lean_object* v_postponed_3257_; lean_object* v_diag_3258_; lean_object* v___x_3260_; uint8_t v_isShared_3261_; uint8_t v_isSharedCheck_3268_; 
v___x_3253_ = lean_st_ref_put(v___y_3230_, v___x_3252_);
v___x_3254_ = lean_st_ref_take(v___y_3233_);
v_mctx_3255_ = lean_ctor_get(v___x_3254_, 0);
v_zetaDeltaFVarIds_3256_ = lean_ctor_get(v___x_3254_, 2);
v_postponed_3257_ = lean_ctor_get(v___x_3254_, 3);
v_diag_3258_ = lean_ctor_get(v___x_3254_, 4);
v_isSharedCheck_3268_ = !lean_is_exclusive(v___x_3254_);
if (v_isSharedCheck_3268_ == 0)
{
lean_object* v_unused_3269_; 
v_unused_3269_ = lean_ctor_get(v___x_3254_, 1);
lean_dec(v_unused_3269_);
v___x_3260_ = v___x_3254_;
v_isShared_3261_ = v_isSharedCheck_3268_;
goto v_resetjp_3259_;
}
else
{
lean_inc(v_diag_3258_);
lean_inc(v_postponed_3257_);
lean_inc(v_zetaDeltaFVarIds_3256_);
lean_inc(v_mctx_3255_);
lean_dec(v___x_3254_);
v___x_3260_ = lean_box(0);
v_isShared_3261_ = v_isSharedCheck_3268_;
goto v_resetjp_3259_;
}
v_resetjp_3259_:
{
lean_object* v___x_3262_; lean_object* v___x_3264_; 
v___x_3262_ = lean_box(0);
if (v_isShared_3261_ == 0)
{
lean_ctor_set(v___x_3260_, 1, v___x_3234_);
v___x_3264_ = v___x_3260_;
goto v_reusejp_3263_;
}
else
{
lean_object* v_reuseFailAlloc_3267_; 
v_reuseFailAlloc_3267_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3267_, 0, v_mctx_3255_);
lean_ctor_set(v_reuseFailAlloc_3267_, 1, v___x_3234_);
lean_ctor_set(v_reuseFailAlloc_3267_, 2, v_zetaDeltaFVarIds_3256_);
lean_ctor_set(v_reuseFailAlloc_3267_, 3, v_postponed_3257_);
lean_ctor_set(v_reuseFailAlloc_3267_, 4, v_diag_3258_);
v___x_3264_ = v_reuseFailAlloc_3267_;
goto v_reusejp_3263_;
}
v_reusejp_3263_:
{
lean_object* v___x_3265_; uint8_t v_tag_3266_; 
v___x_3265_ = lean_st_ref_put(v___y_3233_, v___x_3264_);
v_tag_3266_ = 0;
struct lean_results_1 _res = {v___x_3262_, v_tag_3266_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0___boxed(lean_object* v___y_3273_, lean_object* v_isExporting_3274_, lean_object* v___x_3275_, lean_object* v___y_3276_, lean_object* v___x_3277_, lean_object* v_a_x3f_3278_, lean_object* v___y_3279_){
_start:
{
uint8_t v_isExporting_boxed_3280_; lean_object* v_res_3281_; 
v_isExporting_boxed_3280_ = lean_unbox(v_isExporting_3274_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(v___y_3273_, v_isExporting_boxed_3280_, v___x_3275_, v___y_3276_, v___x_3277_, v_a_x3f_3278_);
v_res_3281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3281_, 0, _res.v0);
}
lean_dec(v_a_x3f_3278_);
lean_dec(v___y_3276_);
lean_dec(v___y_3273_);
return v_res_3281_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_3282_; lean_object* v___x_3283_; 
v___x_3282_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_3283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3283_, 0, v___x_3282_);
return v___x_3283_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_3284_; lean_object* v___x_3285_; 
v___x_3284_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3285_, 0, v___x_3284_);
lean_ctor_set(v___x_3285_, 1, v___x_3284_);
return v___x_3285_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_3286_; 
v___x_3286_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg();
return v___x_3286_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_3287_; lean_object* v___x_3288_; 
v___x_3287_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3288_, 0, v___x_3287_);
lean_ctor_set(v___x_3288_, 1, v___x_3287_);
return v___x_3288_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_3289_; lean_object* v___x_3290_; lean_object* v___x_3291_; 
v___x_3289_ = lean_unsigned_to_nat(0u);
v___x_3290_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3291_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3291_, 0, v___x_3290_);
lean_ctor_set(v___x_3291_, 1, v___x_3290_);
lean_ctor_set(v___x_3291_, 2, v___x_3289_);
return v___x_3291_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_3292_; 
v___x_3292_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg();
return v___x_3292_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6(void){
_start:
{
lean_object* v___x_3293_; lean_object* v___x_3294_; 
v___x_3293_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
v___x_3294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3294_, 0, v___x_3293_);
lean_ctor_set(v___x_3294_, 1, v___x_3293_);
return v___x_3294_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7(void){
_start:
{
lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; 
v___x_3295_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
v___x_3296_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6);
v___x_3297_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4);
v___x_3298_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3);
v___x_3299_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3300_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
v___x_3301_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3301_, 0, v___x_3300_);
lean_ctor_set(v___x_3301_, 1, v___x_3299_);
lean_ctor_set(v___x_3301_, 2, v___x_3298_);
lean_ctor_set(v___x_3301_, 3, v___x_3299_);
lean_ctor_set(v___x_3301_, 4, v___x_3299_);
lean_ctor_set(v___x_3301_, 5, v___x_3299_);
lean_ctor_set(v___x_3301_, 6, v___x_3297_);
lean_ctor_set(v___x_3301_, 7, v___x_3296_);
lean_ctor_set(v___x_3301_, 8, v___x_3295_);
return v___x_3301_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(lean_object* v_x_3302_, uint8_t v_isExporting_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_){
_start:
{
lean_object* v___x_3309_; lean_object* v_env_3310_; lean_object* v___x_3311_; uint8_t v_isModule_3312_; 
v___x_3309_ = lean_st_ref_get(v___y_3307_);
v_env_3310_ = lean_ctor_get(v___x_3309_, 0);
lean_inc_ref(v_env_3310_);
lean_dec(v___x_3309_);
v___x_3311_ = l_Lean_Environment_header(v_env_3310_);
v_isModule_3312_ = lean_ctor_get_uint8(v___x_3311_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_3311_);
if (v_isModule_3312_ == 0)
{
lean_object* v___x_3313_; 
lean_dec_ref(v_env_3310_);
lean_inc(v___y_3307_);
lean_inc_ref(v___y_3306_);
lean_inc(v___y_3305_);
lean_inc_ref(v___y_3304_);
v___x_3313_ = lean_apply_5(v_x_3302_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3313_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3313_);
lean_dec_ref(v___x_3313_);
return _res;
}
else
{
uint8_t v_isExporting_3314_; 
v_isExporting_3314_ = lean_ctor_get_uint8(v_env_3310_, sizeof(void*)*13);
lean_dec_ref(v_env_3310_);
if (v_isExporting_3303_ == 0)
{
if (v_isExporting_3314_ == 0)
{
lean_object* v___x_3369_; 
lean_inc(v___y_3307_);
lean_inc_ref(v___y_3306_);
lean_inc(v___y_3305_);
lean_inc_ref(v___y_3304_);
v___x_3369_ = lean_apply_5(v_x_3302_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3369_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3369_);
lean_dec_ref(v___x_3369_);
return _res;
}
else
{
goto v___jp_3315_;
}
}
else
{
if (v_isExporting_3314_ == 0)
{
goto v___jp_3315_;
}
else
{
lean_object* v___x_3370_; 
lean_inc(v___y_3307_);
lean_inc_ref(v___y_3306_);
lean_inc(v___y_3305_);
lean_inc_ref(v___y_3304_);
v___x_3370_ = lean_apply_5(v_x_3302_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3370_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3370_);
lean_dec_ref(v___x_3370_);
return _res;
}
}
v___jp_3315_:
{
lean_object* v___x_3316_; lean_object* v_env_3317_; lean_object* v_nextMacroScope_3318_; lean_object* v_ngen_3319_; lean_object* v_auxDeclNGen_3320_; lean_object* v_traceState_3321_; lean_object* v_recordedDeps_3322_; lean_object* v_messages_3323_; lean_object* v_infoState_3324_; lean_object* v_snapshotTasks_3325_; lean_object* v___x_3327_; uint8_t v_isShared_3328_; uint8_t v_isSharedCheck_3367_; 
v___x_3316_ = lean_st_ref_take(v___y_3307_);
v_env_3317_ = lean_ctor_get(v___x_3316_, 0);
v_nextMacroScope_3318_ = lean_ctor_get(v___x_3316_, 1);
v_ngen_3319_ = lean_ctor_get(v___x_3316_, 2);
v_auxDeclNGen_3320_ = lean_ctor_get(v___x_3316_, 3);
v_traceState_3321_ = lean_ctor_get(v___x_3316_, 4);
v_recordedDeps_3322_ = lean_ctor_get(v___x_3316_, 6);
v_messages_3323_ = lean_ctor_get(v___x_3316_, 7);
v_infoState_3324_ = lean_ctor_get(v___x_3316_, 8);
v_snapshotTasks_3325_ = lean_ctor_get(v___x_3316_, 9);
v_isSharedCheck_3367_ = !lean_is_exclusive(v___x_3316_);
if (v_isSharedCheck_3367_ == 0)
{
lean_object* v_unused_3368_; 
v_unused_3368_ = lean_ctor_get(v___x_3316_, 5);
lean_dec(v_unused_3368_);
v___x_3327_ = v___x_3316_;
v_isShared_3328_ = v_isSharedCheck_3367_;
goto v_resetjp_3326_;
}
else
{
lean_inc(v_snapshotTasks_3325_);
lean_inc(v_infoState_3324_);
lean_inc(v_messages_3323_);
lean_inc(v_recordedDeps_3322_);
lean_inc(v_traceState_3321_);
lean_inc(v_auxDeclNGen_3320_);
lean_inc(v_ngen_3319_);
lean_inc(v_nextMacroScope_3318_);
lean_inc(v_env_3317_);
lean_dec(v___x_3316_);
v___x_3327_ = lean_box(0);
v_isShared_3328_ = v_isSharedCheck_3367_;
goto v_resetjp_3326_;
}
v_resetjp_3326_:
{
lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3332_; 
v___x_3329_ = l_Lean_Environment_setExporting(v_env_3317_, v_isExporting_3303_);
v___x_3330_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1);
if (v_isShared_3328_ == 0)
{
lean_ctor_set(v___x_3327_, 5, v___x_3330_);
lean_ctor_set(v___x_3327_, 0, v___x_3329_);
v___x_3332_ = v___x_3327_;
goto v_reusejp_3331_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v___x_3329_);
lean_ctor_set(v_reuseFailAlloc_3366_, 1, v_nextMacroScope_3318_);
lean_ctor_set(v_reuseFailAlloc_3366_, 2, v_ngen_3319_);
lean_ctor_set(v_reuseFailAlloc_3366_, 3, v_auxDeclNGen_3320_);
lean_ctor_set(v_reuseFailAlloc_3366_, 4, v_traceState_3321_);
lean_ctor_set(v_reuseFailAlloc_3366_, 5, v___x_3330_);
lean_ctor_set(v_reuseFailAlloc_3366_, 6, v_recordedDeps_3322_);
lean_ctor_set(v_reuseFailAlloc_3366_, 7, v_messages_3323_);
lean_ctor_set(v_reuseFailAlloc_3366_, 8, v_infoState_3324_);
lean_ctor_set(v_reuseFailAlloc_3366_, 9, v_snapshotTasks_3325_);
v___x_3332_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3331_;
}
v_reusejp_3331_:
{
lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v_mctx_3335_; lean_object* v_zetaDeltaFVarIds_3336_; lean_object* v_postponed_3337_; lean_object* v_diag_3338_; lean_object* v___x_3340_; uint8_t v_isShared_3341_; uint8_t v_isSharedCheck_3364_; 
v___x_3333_ = lean_st_ref_put(v___y_3307_, v___x_3332_);
v___x_3334_ = lean_st_ref_take(v___y_3305_);
v_mctx_3335_ = lean_ctor_get(v___x_3334_, 0);
v_zetaDeltaFVarIds_3336_ = lean_ctor_get(v___x_3334_, 2);
v_postponed_3337_ = lean_ctor_get(v___x_3334_, 3);
v_diag_3338_ = lean_ctor_get(v___x_3334_, 4);
v_isSharedCheck_3364_ = !lean_is_exclusive(v___x_3334_);
if (v_isSharedCheck_3364_ == 0)
{
lean_object* v_unused_3365_; 
v_unused_3365_ = lean_ctor_get(v___x_3334_, 1);
lean_dec(v_unused_3365_);
v___x_3340_ = v___x_3334_;
v_isShared_3341_ = v_isSharedCheck_3364_;
goto v_resetjp_3339_;
}
else
{
lean_inc(v_diag_3338_);
lean_inc(v_postponed_3337_);
lean_inc(v_zetaDeltaFVarIds_3336_);
lean_inc(v_mctx_3335_);
lean_dec(v___x_3334_);
v___x_3340_ = lean_box(0);
v_isShared_3341_ = v_isSharedCheck_3364_;
goto v_resetjp_3339_;
}
v_resetjp_3339_:
{
lean_object* v___x_3342_; lean_object* v___x_3344_; 
v___x_3342_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7);
if (v_isShared_3341_ == 0)
{
lean_ctor_set(v___x_3340_, 1, v___x_3342_);
v___x_3344_ = v___x_3340_;
goto v_reusejp_3343_;
}
else
{
lean_object* v_reuseFailAlloc_3363_; 
v_reuseFailAlloc_3363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3363_, 0, v_mctx_3335_);
lean_ctor_set(v_reuseFailAlloc_3363_, 1, v___x_3342_);
lean_ctor_set(v_reuseFailAlloc_3363_, 2, v_zetaDeltaFVarIds_3336_);
lean_ctor_set(v_reuseFailAlloc_3363_, 3, v_postponed_3337_);
lean_ctor_set(v_reuseFailAlloc_3363_, 4, v_diag_3338_);
v___x_3344_ = v_reuseFailAlloc_3363_;
goto v_reusejp_3343_;
}
v_reusejp_3343_:
{
lean_object* v___x_3345_; lean_object* v_r_3346_; 
v___x_3345_ = lean_st_ref_put(v___y_3305_, v___x_3344_);
lean_inc(v___y_3307_);
lean_inc_ref(v___y_3306_);
lean_inc(v___y_3305_);
lean_inc_ref(v___y_3304_);
v_r_3346_ = lean_apply_5(v_x_3302_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_, lean_box(0));
if (lean_ptr_tag(v_r_3346_) == 0)
{
lean_object* v_a_3347_; lean_object* v___x_3349_; uint8_t v_isShared_3350_; uint8_t v_isSharedCheck_3357_; 
v_a_3347_ = lean_ctor_get(v_r_3346_, 0);
v_isSharedCheck_3357_ = !lean_is_exclusive(v_r_3346_);
if (v_isSharedCheck_3357_ == 0)
{
v___x_3349_ = v_r_3346_;
v_isShared_3350_ = v_isSharedCheck_3357_;
goto v_resetjp_3348_;
}
else
{
lean_inc(v_a_3347_);
lean_dec(v_r_3346_);
v___x_3349_ = lean_box(0);
v_isShared_3350_ = v_isSharedCheck_3357_;
goto v_resetjp_3348_;
}
v_resetjp_3348_:
{
lean_object* v___x_3352_; 
lean_inc(v_a_3347_);
if (v_isShared_3350_ == 0)
{
lean_ctor_set_tag(v___x_3349_, 1);
v___x_3352_ = v___x_3349_;
goto v_reusejp_3351_;
}
else
{
lean_object* v_reuseFailAlloc_3356_; 
v_reuseFailAlloc_3356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3356_, 0, v_a_3347_);
v___x_3352_ = v_reuseFailAlloc_3356_;
goto v_reusejp_3351_;
}
v_reusejp_3351_:
{
lean_object* v___y_3353_; uint8_t v___y_3354_; uint8_t v_tag_3355_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(v___y_3307_, v_isExporting_3314_, v___x_3330_, v___y_3305_, v___x_3342_, v___x_3352_);
v___y_3353_ = _res.v0;
v___y_3354_ = _res.v1;
}
lean_dec_ref(v___x_3352_);
lean_dec(v___y_3353_);
v_tag_3355_ = 0;
struct lean_results_1 _res = {v_a_3347_, v_tag_3355_};
return _res;
}
}
}
else
{
lean_object* v_a_3358_; lean_object* v___x_3359_; lean_object* v___y_3360_; uint8_t v___y_3361_; uint8_t v_tag_3362_; 
v_a_3358_ = lean_ctor_get(v_r_3346_, 0);
lean_inc(v_a_3358_);
lean_dec_ref_known(v_r_3346_, 1);
v___x_3359_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(v___y_3307_, v_isExporting_3314_, v___x_3330_, v___y_3305_, v___x_3342_, v___x_3359_);
v___y_3360_ = _res.v0;
v___y_3361_ = _res.v1;
}
lean_dec(v___y_3360_);
v_tag_3362_ = 1;
struct lean_results_1 _res = {v_a_3358_, v_tag_3362_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___boxed(lean_object* v_x_3371_, lean_object* v_isExporting_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_){
_start:
{
uint8_t v_isExporting_boxed_3378_; lean_object* v_res_3379_; 
v_isExporting_boxed_3378_ = lean_unbox(v_isExporting_3372_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(v_x_3371_, v_isExporting_boxed_3378_, v___y_3373_, v___y_3374_, v___y_3375_, v___y_3376_);
v_res_3379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3379_, 0, _res.v0);
}
lean_dec(v___y_3376_);
lean_dec_ref(v___y_3375_);
lean_dec(v___y_3374_);
lean_dec_ref(v___y_3373_);
return v_res_3379_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_3380_; 
v___x_3380_ = l_instMonadEIO___redArg();
return v___x_3380_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3(lean_object* v_msg_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_){
_start:
{
lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v_toApplicative_3393_; lean_object* v___x_3395_; uint8_t v_isShared_3396_; uint8_t v_isSharedCheck_3454_; 
v___x_3391_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0);
v___x_3392_ = l_StateRefT_x27_instMonad___redArg(v___x_3391_);
v_toApplicative_3393_ = lean_ctor_get(v___x_3392_, 0);
v_isSharedCheck_3454_ = !lean_is_exclusive(v___x_3392_);
if (v_isSharedCheck_3454_ == 0)
{
lean_object* v_unused_3455_; 
v_unused_3455_ = lean_ctor_get(v___x_3392_, 1);
lean_dec(v_unused_3455_);
v___x_3395_ = v___x_3392_;
v_isShared_3396_ = v_isSharedCheck_3454_;
goto v_resetjp_3394_;
}
else
{
lean_inc(v_toApplicative_3393_);
lean_dec(v___x_3392_);
v___x_3395_ = lean_box(0);
v_isShared_3396_ = v_isSharedCheck_3454_;
goto v_resetjp_3394_;
}
v_resetjp_3394_:
{
lean_object* v_toFunctor_3397_; lean_object* v_toSeq_3398_; lean_object* v_toSeqLeft_3399_; lean_object* v_toSeqRight_3400_; lean_object* v___x_3402_; uint8_t v_isShared_3403_; uint8_t v_isSharedCheck_3452_; 
v_toFunctor_3397_ = lean_ctor_get(v_toApplicative_3393_, 0);
v_toSeq_3398_ = lean_ctor_get(v_toApplicative_3393_, 2);
v_toSeqLeft_3399_ = lean_ctor_get(v_toApplicative_3393_, 3);
v_toSeqRight_3400_ = lean_ctor_get(v_toApplicative_3393_, 4);
v_isSharedCheck_3452_ = !lean_is_exclusive(v_toApplicative_3393_);
if (v_isSharedCheck_3452_ == 0)
{
lean_object* v_unused_3453_; 
v_unused_3453_ = lean_ctor_get(v_toApplicative_3393_, 1);
lean_dec(v_unused_3453_);
v___x_3402_ = v_toApplicative_3393_;
v_isShared_3403_ = v_isSharedCheck_3452_;
goto v_resetjp_3401_;
}
else
{
lean_inc(v_toSeqRight_3400_);
lean_inc(v_toSeqLeft_3399_);
lean_inc(v_toSeq_3398_);
lean_inc(v_toFunctor_3397_);
lean_dec(v_toApplicative_3393_);
v___x_3402_ = lean_box(0);
v_isShared_3403_ = v_isSharedCheck_3452_;
goto v_resetjp_3401_;
}
v_resetjp_3401_:
{
lean_object* v___f_3404_; lean_object* v___f_3405_; lean_object* v___f_3406_; lean_object* v___f_3407_; lean_object* v___x_3408_; lean_object* v___f_3409_; lean_object* v___f_3410_; lean_object* v___f_3411_; lean_object* v___x_3413_; 
v___f_3404_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__1));
v___f_3405_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__2));
lean_inc_ref(v_toFunctor_3397_);
v___f_3406_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3406_, 0, v_toFunctor_3397_);
v___f_3407_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3407_, 0, v_toFunctor_3397_);
v___x_3408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3408_, 0, v___f_3406_);
lean_ctor_set(v___x_3408_, 1, v___f_3407_);
v___f_3409_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3409_, 0, v_toSeqRight_3400_);
v___f_3410_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3410_, 0, v_toSeqLeft_3399_);
v___f_3411_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3411_, 0, v_toSeq_3398_);
if (v_isShared_3403_ == 0)
{
lean_ctor_set(v___x_3402_, 4, v___f_3409_);
lean_ctor_set(v___x_3402_, 3, v___f_3410_);
lean_ctor_set(v___x_3402_, 2, v___f_3411_);
lean_ctor_set(v___x_3402_, 1, v___f_3404_);
lean_ctor_set(v___x_3402_, 0, v___x_3408_);
v___x_3413_ = v___x_3402_;
goto v_reusejp_3412_;
}
else
{
lean_object* v_reuseFailAlloc_3451_; 
v_reuseFailAlloc_3451_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3451_, 0, v___x_3408_);
lean_ctor_set(v_reuseFailAlloc_3451_, 1, v___f_3404_);
lean_ctor_set(v_reuseFailAlloc_3451_, 2, v___f_3411_);
lean_ctor_set(v_reuseFailAlloc_3451_, 3, v___f_3410_);
lean_ctor_set(v_reuseFailAlloc_3451_, 4, v___f_3409_);
v___x_3413_ = v_reuseFailAlloc_3451_;
goto v_reusejp_3412_;
}
v_reusejp_3412_:
{
lean_object* v___x_3415_; 
if (v_isShared_3396_ == 0)
{
lean_ctor_set(v___x_3395_, 1, v___f_3405_);
lean_ctor_set(v___x_3395_, 0, v___x_3413_);
v___x_3415_ = v___x_3395_;
goto v_reusejp_3414_;
}
else
{
lean_object* v_reuseFailAlloc_3450_; 
v_reuseFailAlloc_3450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3450_, 0, v___x_3413_);
lean_ctor_set(v_reuseFailAlloc_3450_, 1, v___f_3405_);
v___x_3415_ = v_reuseFailAlloc_3450_;
goto v_reusejp_3414_;
}
v_reusejp_3414_:
{
lean_object* v___x_3416_; lean_object* v_toApplicative_3417_; lean_object* v___x_3419_; uint8_t v_isShared_3420_; uint8_t v_isSharedCheck_3448_; 
v___x_3416_ = l_StateRefT_x27_instMonad___redArg(v___x_3415_);
v_toApplicative_3417_ = lean_ctor_get(v___x_3416_, 0);
v_isSharedCheck_3448_ = !lean_is_exclusive(v___x_3416_);
if (v_isSharedCheck_3448_ == 0)
{
lean_object* v_unused_3449_; 
v_unused_3449_ = lean_ctor_get(v___x_3416_, 1);
lean_dec(v_unused_3449_);
v___x_3419_ = v___x_3416_;
v_isShared_3420_ = v_isSharedCheck_3448_;
goto v_resetjp_3418_;
}
else
{
lean_inc(v_toApplicative_3417_);
lean_dec(v___x_3416_);
v___x_3419_ = lean_box(0);
v_isShared_3420_ = v_isSharedCheck_3448_;
goto v_resetjp_3418_;
}
v_resetjp_3418_:
{
lean_object* v_toFunctor_3421_; lean_object* v_toSeq_3422_; lean_object* v_toSeqLeft_3423_; lean_object* v_toSeqRight_3424_; lean_object* v___x_3426_; uint8_t v_isShared_3427_; uint8_t v_isSharedCheck_3446_; 
v_toFunctor_3421_ = lean_ctor_get(v_toApplicative_3417_, 0);
v_toSeq_3422_ = lean_ctor_get(v_toApplicative_3417_, 2);
v_toSeqLeft_3423_ = lean_ctor_get(v_toApplicative_3417_, 3);
v_toSeqRight_3424_ = lean_ctor_get(v_toApplicative_3417_, 4);
v_isSharedCheck_3446_ = !lean_is_exclusive(v_toApplicative_3417_);
if (v_isSharedCheck_3446_ == 0)
{
lean_object* v_unused_3447_; 
v_unused_3447_ = lean_ctor_get(v_toApplicative_3417_, 1);
lean_dec(v_unused_3447_);
v___x_3426_ = v_toApplicative_3417_;
v_isShared_3427_ = v_isSharedCheck_3446_;
goto v_resetjp_3425_;
}
else
{
lean_inc(v_toSeqRight_3424_);
lean_inc(v_toSeqLeft_3423_);
lean_inc(v_toSeq_3422_);
lean_inc(v_toFunctor_3421_);
lean_dec(v_toApplicative_3417_);
v___x_3426_ = lean_box(0);
v_isShared_3427_ = v_isSharedCheck_3446_;
goto v_resetjp_3425_;
}
v_resetjp_3425_:
{
lean_object* v___f_3428_; lean_object* v___f_3429_; lean_object* v___f_3430_; lean_object* v___f_3431_; lean_object* v___x_3432_; lean_object* v___f_3433_; lean_object* v___f_3434_; lean_object* v___f_3435_; lean_object* v___x_3437_; 
v___f_3428_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__3));
v___f_3429_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__4));
lean_inc_ref(v_toFunctor_3421_);
v___f_3430_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3430_, 0, v_toFunctor_3421_);
v___f_3431_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3431_, 0, v_toFunctor_3421_);
v___x_3432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3432_, 0, v___f_3430_);
lean_ctor_set(v___x_3432_, 1, v___f_3431_);
v___f_3433_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3433_, 0, v_toSeqRight_3424_);
v___f_3434_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3434_, 0, v_toSeqLeft_3423_);
v___f_3435_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3435_, 0, v_toSeq_3422_);
if (v_isShared_3427_ == 0)
{
lean_ctor_set(v___x_3426_, 4, v___f_3433_);
lean_ctor_set(v___x_3426_, 3, v___f_3434_);
lean_ctor_set(v___x_3426_, 2, v___f_3435_);
lean_ctor_set(v___x_3426_, 1, v___f_3428_);
lean_ctor_set(v___x_3426_, 0, v___x_3432_);
v___x_3437_ = v___x_3426_;
goto v_reusejp_3436_;
}
else
{
lean_object* v_reuseFailAlloc_3445_; 
v_reuseFailAlloc_3445_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3445_, 0, v___x_3432_);
lean_ctor_set(v_reuseFailAlloc_3445_, 1, v___f_3428_);
lean_ctor_set(v_reuseFailAlloc_3445_, 2, v___f_3435_);
lean_ctor_set(v_reuseFailAlloc_3445_, 3, v___f_3434_);
lean_ctor_set(v_reuseFailAlloc_3445_, 4, v___f_3433_);
v___x_3437_ = v_reuseFailAlloc_3445_;
goto v_reusejp_3436_;
}
v_reusejp_3436_:
{
lean_object* v___x_3439_; 
if (v_isShared_3420_ == 0)
{
lean_ctor_set(v___x_3419_, 1, v___f_3429_);
lean_ctor_set(v___x_3419_, 0, v___x_3437_);
v___x_3439_ = v___x_3419_;
goto v_reusejp_3438_;
}
else
{
lean_object* v_reuseFailAlloc_3444_; 
v_reuseFailAlloc_3444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3444_, 0, v___x_3437_);
lean_ctor_set(v_reuseFailAlloc_3444_, 1, v___f_3429_);
v___x_3439_ = v_reuseFailAlloc_3444_;
goto v_reusejp_3438_;
}
v_reusejp_3438_:
{
lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_16029__overap_3442_; lean_object* v___x_3443_; 
v___x_3440_ = lean_box(0);
v___x_3441_ = l_instInhabitedOfMonad___redArg(v___x_3439_, v___x_3440_);
v___x_16029__overap_3442_ = lean_panic_fn_borrowed(v___x_3441_, v_msg_3385_);
lean_dec(v___x_3441_);
lean_inc(v___y_3389_);
lean_inc_ref(v___y_3388_);
lean_inc(v___y_3387_);
lean_inc_ref(v___y_3386_);
v___x_3443_ = lean_apply_5(v___x_16029__overap_3442_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3443_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3443_);
lean_dec_ref(v___x_3443_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___boxed(lean_object* v_msg_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_){
_start:
{
lean_object* v_res_3462_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3(v_msg_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_);
v_res_3462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3462_, 0, _res.v0);
}
lean_dec(v___y_3460_);
lean_dec_ref(v___y_3459_);
lean_dec(v___y_3458_);
lean_dec_ref(v___y_3457_);
return v_res_3462_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1(void){
_start:
{
lean_object* v___x_3464_; lean_object* v___x_3465_; 
v___x_3464_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__0));
v___x_3465_ = l_Lean_stringToMessageData(v___x_3464_);
return v___x_3465_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5(void){
_start:
{
lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; 
v___x_3469_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__4));
v___x_3470_ = lean_unsigned_to_nat(11u);
v___x_3471_ = lean_unsigned_to_nat(122u);
v___x_3472_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__3));
v___x_3473_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__2));
v___x_3474_ = l_mkPanicMessageWithDecl(v___x_3473_, v___x_3472_, v___x_3471_, v___x_3470_, v___x_3469_);
return v___x_3474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2(lean_object* v_constName_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_){
_start:
{
lean_object* v___x_3490_; lean_object* v_env_3491_; uint8_t v___x_3492_; lean_object* v___x_3493_; 
v___x_3490_ = lean_st_ref_get(v___y_3479_);
v_env_3491_ = lean_ctor_get(v___x_3490_, 0);
lean_inc_ref(v_env_3491_);
lean_dec(v___x_3490_);
v___x_3492_ = 0;
v___x_3493_ = l_Lean_Environment_findAsync_x3f(v_env_3491_, v_constName_3475_, v___x_3492_);
lean_dec_ref(v_env_3491_);
if (lean_obj_tag(v___x_3493_) == 1)
{
lean_object* v_val_3494_; uint8_t v_kind_3495_; 
v_val_3494_ = lean_ctor_get(v___x_3493_, 0);
lean_inc(v_val_3494_);
lean_dec_ref_known(v___x_3493_, 1);
v_kind_3495_ = lean_ctor_get_uint8(v_val_3494_, sizeof(void*)*3);
if (v_kind_3495_ == 6)
{
lean_object* v___x_3496_; 
v___x_3496_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_3494_);
if (lean_ptr_tag(v___x_3496_) == 6)
{
lean_object* v_val_3497_; uint8_t v_tag_3498_; 
lean_dec(v_constName_3475_);
v_val_3497_ = lean_ctor_get(v___x_3496_, 0);
lean_inc_ref(v_val_3497_);
lean_dec_ref_known(v___x_3496_, 1);
v_tag_3498_ = 0;
struct lean_results_1 _res = {v_val_3497_, v_tag_3498_};
return _res;
}
else
{
lean_object* v___x_3499_; lean_object* v___y_3500_; uint8_t v___y_3501_; 
lean_dec_ref(v___x_3496_);
v___x_3499_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3(v___x_3499_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_);
v___y_3500_ = _res.v0;
v___y_3501_ = _res.v1;
}
if (v___y_3501_ == 0)
{
if (!lean_is_scalar(v___y_3500_))
{
lean_object* v_val_3502_; uint8_t v_tag_3503_; 
lean_dec(v_constName_3475_);
v_val_3502_ = lean_ctor_get(v___y_3500_, 0);
lean_inc(v_val_3502_);
lean_dec_ref_known(v___y_3500_, 1);
v_tag_3503_ = 0;
struct lean_results_1 _res = {v_val_3502_, v_tag_3503_};
return _res;
}
else
{
goto v___jp_3481_;
}
}
else
{
uint8_t v_tag_3504_; 
lean_dec(v_constName_3475_);
v_tag_3504_ = 1;
struct lean_results_1 _res = {v___y_3500_, v_tag_3504_};
return _res;
}
}
}
else
{
lean_dec(v_val_3494_);
goto v___jp_3481_;
}
}
else
{
lean_dec(v___x_3493_);
goto v___jp_3481_;
}
v___jp_3481_:
{
lean_object* v___x_3482_; uint8_t v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; 
v___x_3482_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_3483_ = 0;
v___x_3484_ = l_Lean_MessageData_ofConstName(v_constName_3475_, v___x_3483_);
v___x_3485_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3485_, 0, v___x_3482_);
lean_ctor_set(v___x_3485_, 1, v___x_3484_);
v___x_3486_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1);
v___x_3487_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3487_, 0, v___x_3485_);
lean_ctor_set(v___x_3487_, 1, v___x_3486_);
return l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_3487_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___boxed(lean_object* v_constName_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_){
_start:
{
lean_object* v_res_3511_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2(v_constName_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_);
v_res_3511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3511_, 0, _res.v0);
}
lean_dec(v___y_3509_);
lean_dec_ref(v___y_3508_);
lean_dec(v___y_3507_);
lean_dec_ref(v___y_3506_);
return v_res_3511_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0(lean_object* v_head_3512_, lean_object* v___x_3513_, lean_object* v___x_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_){
_start:
{
lean_object* v___y_3520_; uint8_t v___y_3521_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2(v_head_3512_, v___y_3515_, v___y_3516_, v___y_3517_, v___y_3518_);
v___y_3520_ = _res.v0;
v___y_3521_ = _res.v1;
}
if (v___y_3521_ == 0)
{
lean_object* v_numFields_3522_; uint8_t v___x_3523_; 
v_numFields_3522_ = lean_ctor_get(v___y_3520_, 4);
v___x_3523_ = lean_nat_dec_lt(v___x_3513_, v_numFields_3522_);
if (v___x_3523_ == 0)
{
uint8_t v_tag_3524_; 
lean_dec(v___y_3520_);
v_tag_3524_ = 0;
struct lean_results_1 _res = {v___x_3514_, v_tag_3524_};
return _res;
}
else
{
return l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor(v___y_3520_, v___y_3515_, v___y_3516_, v___y_3517_, v___y_3518_);
}
}
else
{
uint8_t v_tag_3527_; 
v_tag_3527_ = 1;
struct lean_results_1 _res = {v___y_3520_, v_tag_3527_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0___boxed(lean_object* v_head_3528_, lean_object* v___x_3529_, lean_object* v___x_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_){
_start:
{
lean_object* v_res_3536_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0(v_head_3528_, v___x_3529_, v___x_3530_, v___y_3531_, v___y_3532_, v___y_3533_, v___y_3534_);
v_res_3536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3536_, 0, _res.v0);
}
lean_dec(v___y_3534_);
lean_dec_ref(v___y_3533_);
lean_dec(v___y_3532_);
lean_dec_ref(v___y_3531_);
lean_dec(v___x_3529_);
return v_res_3536_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(uint8_t v_a_3537_, uint8_t v___x_3538_, lean_object* v_as_x27_3539_, lean_object* v_b_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_){
_start:
{
if (!lean_is_scalar(v_as_x27_3539_))
{
lean_object* v_head_3547_; lean_object* v_tail_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___f_3551_; uint8_t v___y_3553_; uint8_t v___x_3558_; 
v_head_3547_ = lean_ctor_get(v_as_x27_3539_, 0);
v_tail_3548_ = lean_ctor_get(v_as_x27_3539_, 1);
v___x_3549_ = lean_unsigned_to_nat(0u);
v___x_3550_ = lean_box(0);
lean_inc(v_head_3547_);
v___f_3551_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_3551_, 0, v_head_3547_);
lean_closure_set(v___f_3551_, 1, v___x_3549_);
lean_closure_set(v___f_3551_, 2, v___x_3550_);
v___x_3558_ = l_Lean_isPrivateName(v_head_3547_);
if (v___x_3558_ == 0)
{
v___y_3553_ = v_a_3537_;
goto v___jp_3552_;
}
else
{
v___y_3553_ = v___x_3538_;
goto v___jp_3552_;
}
v___jp_3552_:
{
lean_object* v___y_3554_; uint8_t v___y_3555_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(v___f_3551_, v___y_3553_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_);
v___y_3554_ = _res.v0;
v___y_3555_ = _res.v1;
}
if (v___y_3555_ == 0)
{
lean_dec(v___y_3554_);
v_as_x27_3539_ = v_tail_3548_;
v_b_3540_ = v___x_3550_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3554_, v___y_3555_};
return _res;
}
}
}
else
{
uint8_t v_tag_3546_; 
v_tag_3546_ = 0;
struct lean_results_1 _res = {v_b_3540_, v_tag_3546_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___boxed(lean_object* v_a_3559_, lean_object* v___x_3560_, lean_object* v_as_x27_3561_, lean_object* v_b_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_){
_start:
{
uint8_t v_a_18526__boxed_3568_; uint8_t v___x_18527__boxed_3569_; lean_object* v_res_3570_; 
v_a_18526__boxed_3568_ = lean_unbox(v_a_3559_);
v___x_18527__boxed_3569_ = lean_unbox(v___x_3560_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(v_a_18526__boxed_3568_, v___x_18527__boxed_3569_, v_as_x27_3561_, v_b_3562_, v___y_3563_, v___y_3564_, v___y_3565_, v___y_3566_);
v_res_3570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3570_, 0, _res.v0);
}
lean_dec(v___y_3566_);
lean_dec_ref(v___y_3565_);
lean_dec(v___y_3564_);
lean_dec_ref(v___y_3563_);
lean_dec(v_as_x27_3561_);
return v_res_3570_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkInjectiveTheorems___lam__1(uint8_t v_a_3571_, uint8_t v_isUnsafe_3572_, lean_object* v_ctors_3573_, lean_object* v___x_3574_, lean_object* v___y_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_){
_start:
{
lean_object* v___y_3580_; uint8_t v___y_3581_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(v_a_3571_, v_isUnsafe_3572_, v_ctors_3573_, v___x_3574_, v___y_3575_, v___y_3576_, v___y_3577_, v___y_3578_);
v___y_3580_ = _res.v0;
v___y_3581_ = _res.v1;
}
if (v___y_3581_ == 0)
{
uint8_t v_tag_3582_; 
lean_dec(v___y_3580_);
v_tag_3582_ = 0;
struct lean_results_1 _res = {v___x_3574_, v_tag_3582_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3580_, v___y_3581_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed(lean_object* v_a_3583_, lean_object* v_isUnsafe_3584_, lean_object* v_ctors_3585_, lean_object* v___x_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_){
_start:
{
uint8_t v_a_18576__boxed_3592_; uint8_t v_isUnsafe_boxed_3593_; lean_object* v_res_3594_; 
v_a_18576__boxed_3592_ = lean_unbox(v_a_3583_);
v_isUnsafe_boxed_3593_ = lean_unbox(v_isUnsafe_3584_);
{
struct lean_results_1 _res = l_Lean_Meta_mkInjectiveTheorems___lam__1(v_a_18576__boxed_3592_, v_isUnsafe_boxed_3593_, v_ctors_3585_, v___x_3586_, v___y_3587_, v___y_3588_, v___y_3589_, v___y_3590_);
v_res_3594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3594_, 0, _res.v0);
}
lean_dec(v___y_3590_);
lean_dec_ref(v___y_3589_);
lean_dec(v___y_3588_);
lean_dec_ref(v___y_3587_);
lean_dec(v_ctors_3585_);
return v_res_3594_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1(void){
_start:
{
lean_object* v___x_3596_; lean_object* v___x_3597_; 
v___x_3596_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__0));
v___x_3597_ = l_Lean_stringToMessageData(v___x_3596_);
return v___x_3597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(lean_object* v_constName_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_){
_start:
{
lean_object* v___x_3604_; lean_object* v_env_3605_; lean_object* v___x_3606_; 
v___x_3604_ = lean_st_ref_get(v___y_3602_);
v_env_3605_ = lean_ctor_get(v___x_3604_, 0);
lean_inc_ref(v_env_3605_);
lean_dec(v___x_3604_);
v___x_3606_ = l_Lean_isInductiveCore_x3f(v_env_3605_, v_constName_3598_);
lean_dec_ref(v_env_3605_);
if (!lean_is_scalar(v___x_3606_))
{
lean_object* v_val_3615_; uint8_t v_tag_3616_; 
lean_dec(v_constName_3598_);
v_val_3615_ = lean_ctor_get(v___x_3606_, 0);
lean_inc(v_val_3615_);
lean_dec_ref_known(v___x_3606_, 1);
v_tag_3616_ = 0;
struct lean_results_1 _res = {v_val_3615_, v_tag_3616_};
return _res;
}
else
{
lean_object* v___x_3607_; uint8_t v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; 
v___x_3607_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_3608_ = 0;
v___x_3609_ = l_Lean_MessageData_ofConstName(v_constName_3598_, v___x_3608_);
v___x_3610_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3610_, 0, v___x_3607_);
lean_ctor_set(v___x_3610_, 1, v___x_3609_);
v___x_3611_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1);
v___x_3612_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3612_, 0, v___x_3610_);
lean_ctor_set(v___x_3612_, 1, v___x_3611_);
return l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_3612_, v___y_3599_, v___y_3600_, v___y_3601_, v___y_3602_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___boxed(lean_object* v_constName_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_){
_start:
{
lean_object* v_res_3623_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_constName_3617_, v___y_3618_, v___y_3619_, v___y_3620_, v___y_3621_);
v_res_3623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3623_, 0, _res.v0);
}
lean_dec(v___y_3621_);
lean_dec_ref(v___y_3620_);
lean_dec(v___y_3619_);
lean_dec_ref(v___y_3618_);
return v_res_3623_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0(void){
_start:
{
lean_object* v___x_3624_; lean_object* v___x_3625_; 
v___x_3624_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_3625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3625_, 0, v___x_3624_);
return v___x_3625_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1(void){
_start:
{
lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; 
v___x_3626_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0);
v___x_3627_ = lean_unsigned_to_nat(0u);
v___x_3628_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3628_, 0, v___x_3627_);
lean_ctor_set(v___x_3628_, 1, v___x_3627_);
lean_ctor_set(v___x_3628_, 2, v___x_3627_);
lean_ctor_set(v___x_3628_, 3, v___x_3627_);
lean_ctor_set(v___x_3628_, 4, v___x_3626_);
lean_ctor_set(v___x_3628_, 5, v___x_3626_);
lean_ctor_set(v___x_3628_, 6, v___x_3626_);
lean_ctor_set(v___x_3628_, 7, v___x_3626_);
lean_ctor_set(v___x_3628_, 8, v___x_3626_);
lean_ctor_set(v___x_3628_, 9, v___x_3626_);
lean_ctor_set(v___x_3628_, 10, v___x_3626_);
return v___x_3628_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2(void){
_start:
{
lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; 
v___x_3629_ = lean_unsigned_to_nat(32u);
v___x_3630_ = lean_mk_empty_array_with_capacity(v___x_3629_);
v___x_3631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3631_, 0, v___x_3630_);
return v___x_3631_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3(void){
_start:
{
size_t v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; 
v___x_3632_ = ((size_t)5ULL);
v___x_3633_ = lean_unsigned_to_nat(0u);
v___x_3634_ = lean_unsigned_to_nat(32u);
v___x_3635_ = lean_mk_empty_array_with_capacity(v___x_3634_);
v___x_3636_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2);
v___x_3637_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3637_, 0, v___x_3636_);
lean_ctor_set(v___x_3637_, 1, v___x_3635_);
lean_ctor_set(v___x_3637_, 2, v___x_3633_);
lean_ctor_set(v___x_3637_, 3, v___x_3633_);
lean_ctor_set_usize(v___x_3637_, 4, v___x_3632_);
return v___x_3637_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4(void){
_start:
{
lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; 
v___x_3638_ = lean_box(1);
v___x_3639_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3);
v___x_3640_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0);
v___x_3641_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3641_, 0, v___x_3640_);
lean_ctor_set(v___x_3641_, 1, v___x_3639_);
lean_ctor_set(v___x_3641_, 2, v___x_3638_);
return v___x_3641_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6(void){
_start:
{
lean_object* v___x_3643_; lean_object* v___x_3644_; 
v___x_3643_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__5));
v___x_3644_ = l_Lean_stringToMessageData(v___x_3643_);
return v___x_3644_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8(void){
_start:
{
lean_object* v___x_3646_; lean_object* v___x_3647_; 
v___x_3646_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__7));
v___x_3647_ = l_Lean_stringToMessageData(v___x_3646_);
return v___x_3647_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10(void){
_start:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; 
v___x_3649_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__9));
v___x_3650_ = l_Lean_stringToMessageData(v___x_3649_);
return v___x_3650_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12(void){
_start:
{
lean_object* v___x_3652_; lean_object* v___x_3653_; 
v___x_3652_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__11));
v___x_3653_ = l_Lean_stringToMessageData(v___x_3652_);
return v___x_3653_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14(void){
_start:
{
lean_object* v___x_3655_; lean_object* v___x_3656_; 
v___x_3655_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__13));
v___x_3656_ = l_Lean_stringToMessageData(v___x_3655_);
return v___x_3656_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16(void){
_start:
{
lean_object* v___x_3658_; lean_object* v___x_3659_; 
v___x_3658_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__15));
v___x_3659_ = l_Lean_stringToMessageData(v___x_3658_);
return v___x_3659_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18(void){
_start:
{
lean_object* v___x_3661_; lean_object* v___x_3662_; 
v___x_3661_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__17));
v___x_3662_ = l_Lean_stringToMessageData(v___x_3661_);
return v___x_3662_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20(void){
_start:
{
lean_object* v___x_3664_; lean_object* v___x_3665_; 
v___x_3664_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__19));
v___x_3665_ = l_Lean_stringToMessageData(v___x_3664_);
return v___x_3665_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22(void){
_start:
{
lean_object* v___x_3667_; lean_object* v___x_3668_; 
v___x_3667_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__21));
v___x_3668_ = l_Lean_stringToMessageData(v___x_3667_);
return v___x_3668_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24(void){
_start:
{
lean_object* v___x_3670_; lean_object* v___x_3671_; 
v___x_3670_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__23));
v___x_3671_ = l_Lean_stringToMessageData(v___x_3670_);
return v___x_3671_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26(void){
_start:
{
lean_object* v___x_3673_; lean_object* v___x_3674_; 
v___x_3673_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__25));
v___x_3674_ = l_Lean_stringToMessageData(v___x_3673_);
return v___x_3674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(lean_object* v_msg_3675_, lean_object* v_declHint_3676_, lean_object* v___y_3677_){
_start:
{
lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v_env_3681_; uint8_t v___x_3682_; 
v___x_3679_ = lean_box(0);
v___x_3680_ = lean_st_ref_get(v___y_3677_);
v_env_3681_ = lean_ctor_get(v___x_3680_, 0);
lean_inc_ref(v_env_3681_);
lean_dec(v___x_3680_);
v___x_3682_ = l_Lean_Name_isAnonymous(v_declHint_3676_);
if (v___x_3682_ == 0)
{
uint8_t v_isExporting_3683_; 
v_isExporting_3683_ = lean_ctor_get_uint8(v_env_3681_, sizeof(void*)*13);
if (v_isExporting_3683_ == 0)
{
uint8_t v_tag_3684_; 
lean_dec_ref(v_env_3681_);
lean_dec(v_declHint_3676_);
v_tag_3684_ = 0;
struct lean_results_1 _res = {v_msg_3675_, v_tag_3684_};
return _res;
}
else
{
lean_object* v___x_3685_; uint8_t v___x_3686_; 
lean_inc_ref(v_env_3681_);
v___x_3685_ = l_Lean_Environment_setExporting(v_env_3681_, v___x_3682_);
v___x_3686_ = l_Lean_Environment_contains(v___x_3685_, v_declHint_3676_, v_isExporting_3683_);
if (v___x_3686_ == 0)
{
uint8_t v_tag_3687_; 
lean_dec_ref(v___x_3685_);
lean_dec_ref(v_env_3681_);
lean_dec(v_declHint_3676_);
v_tag_3687_ = 0;
struct lean_results_1 _res = {v_msg_3675_, v_tag_3687_};
return _res;
}
else
{
lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v_c_3693_; lean_object* v___x_3694_; 
v___x_3688_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1);
v___x_3689_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4);
v___x_3690_ = l_Lean_Options_empty;
lean_inc_ref(v___x_3685_);
v___x_3691_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3691_, 0, v___x_3685_);
lean_ctor_set(v___x_3691_, 1, v___x_3688_);
lean_ctor_set(v___x_3691_, 2, v___x_3689_);
lean_ctor_set(v___x_3691_, 3, v___x_3690_);
lean_inc(v_declHint_3676_);
v___x_3692_ = l_Lean_MessageData_ofConstName(v_declHint_3676_, v___x_3682_);
v_c_3693_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_3693_, 0, v___x_3691_);
lean_ctor_set(v_c_3693_, 1, v___x_3692_);
v___x_3694_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_3685_, v_declHint_3676_);
lean_dec_ref(v___x_3685_);
if (!lean_is_scalar(v___x_3694_))
{
lean_object* v_val_3702_; lean_object* v___x_3703_; lean_object* v_modules_3704_; lean_object* v_moduleNames_3705_; lean_object* v_mod_3706_; uint8_t v___x_3719_; 
v_val_3702_ = lean_ctor_get(v___x_3694_, 0);
lean_inc(v_val_3702_);
lean_dec_ref_known(v___x_3694_, 1);
v___x_3703_ = l_Lean_Environment_header(v_env_3681_);
lean_dec_ref(v_env_3681_);
v_modules_3704_ = lean_ctor_get(v___x_3703_, 3);
lean_inc_ref(v_modules_3704_);
v_moduleNames_3705_ = lean_ctor_get(v___x_3703_, 4);
lean_inc_ref(v_moduleNames_3705_);
lean_dec_ref(v___x_3703_);
v_mod_3706_ = lean_array_get(v___x_3679_, v_moduleNames_3705_, v_val_3702_);
lean_dec_ref(v_moduleNames_3705_);
v___x_3719_ = l_Lean_isPrivateName(v_declHint_3676_);
lean_dec(v_declHint_3676_);
if (v___x_3719_ == 0)
{
lean_object* v___x_3720_; uint8_t v___x_3721_; 
v___x_3720_ = lean_array_get_size(v_modules_3704_);
v___x_3721_ = lean_nat_dec_lt(v_val_3702_, v___x_3720_);
if (v___x_3721_ == 0)
{
lean_dec_ref(v_modules_3704_);
lean_dec(v_val_3702_);
goto v___jp_3707_;
}
else
{
lean_object* v___x_3722_; lean_object* v_toImport_3723_; uint8_t v_isExported_3724_; 
v___x_3722_ = lean_array_fget(v_modules_3704_, v_val_3702_);
lean_dec(v_val_3702_);
lean_dec_ref(v_modules_3704_);
v_toImport_3723_ = lean_ctor_get(v___x_3722_, 0);
lean_inc_ref(v_toImport_3723_);
lean_dec(v___x_3722_);
v_isExported_3724_ = lean_ctor_get_uint8(v_toImport_3723_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_3723_);
if (v_isExported_3724_ == 0)
{
goto v___jp_3707_;
}
else
{
lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; uint8_t v_tag_3738_; 
v___x_3725_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16);
v___x_3726_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3726_, 0, v___x_3725_);
lean_ctor_set(v___x_3726_, 1, v_c_3693_);
v___x_3727_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18);
v___x_3728_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3728_, 0, v___x_3726_);
lean_ctor_set(v___x_3728_, 1, v___x_3727_);
v___x_3729_ = l_Lean_MessageData_ofName(v_mod_3706_);
lean_inc_ref(v___x_3729_);
v___x_3730_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3730_, 0, v___x_3728_);
lean_ctor_set(v___x_3730_, 1, v___x_3729_);
v___x_3731_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20);
v___x_3732_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3732_, 0, v___x_3730_);
lean_ctor_set(v___x_3732_, 1, v___x_3731_);
v___x_3733_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3733_, 0, v___x_3732_);
lean_ctor_set(v___x_3733_, 1, v___x_3729_);
v___x_3734_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22);
v___x_3735_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3735_, 0, v___x_3733_);
lean_ctor_set(v___x_3735_, 1, v___x_3734_);
v___x_3736_ = l_Lean_MessageData_note(v___x_3735_);
v___x_3737_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3737_, 0, v_msg_3675_);
lean_ctor_set(v___x_3737_, 1, v___x_3736_);
v_tag_3738_ = 0;
struct lean_results_1 _res = {v___x_3737_, v_tag_3738_};
return _res;
}
}
}
else
{
lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; uint8_t v_tag_3749_; 
lean_dec_ref(v_modules_3704_);
lean_dec(v_val_3702_);
v___x_3739_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_3740_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3740_, 0, v___x_3739_);
lean_ctor_set(v___x_3740_, 1, v_c_3693_);
v___x_3741_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24);
v___x_3742_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3742_, 0, v___x_3740_);
lean_ctor_set(v___x_3742_, 1, v___x_3741_);
v___x_3743_ = l_Lean_MessageData_ofName(v_mod_3706_);
v___x_3744_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3744_, 0, v___x_3742_);
lean_ctor_set(v___x_3744_, 1, v___x_3743_);
v___x_3745_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26);
v___x_3746_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3746_, 0, v___x_3744_);
lean_ctor_set(v___x_3746_, 1, v___x_3745_);
v___x_3747_ = l_Lean_MessageData_note(v___x_3746_);
v___x_3748_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3748_, 0, v_msg_3675_);
lean_ctor_set(v___x_3748_, 1, v___x_3747_);
v_tag_3749_ = 0;
struct lean_results_1 _res = {v___x_3748_, v_tag_3749_};
return _res;
}
v___jp_3707_:
{
lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; uint8_t v_tag_3718_; 
v___x_3708_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10);
v___x_3709_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3709_, 0, v___x_3708_);
lean_ctor_set(v___x_3709_, 1, v_c_3693_);
v___x_3710_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12);
v___x_3711_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3711_, 0, v___x_3709_);
lean_ctor_set(v___x_3711_, 1, v___x_3710_);
v___x_3712_ = l_Lean_MessageData_ofName(v_mod_3706_);
v___x_3713_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3713_, 0, v___x_3711_);
lean_ctor_set(v___x_3713_, 1, v___x_3712_);
v___x_3714_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14);
v___x_3715_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3715_, 0, v___x_3713_);
lean_ctor_set(v___x_3715_, 1, v___x_3714_);
v___x_3716_ = l_Lean_MessageData_note(v___x_3715_);
v___x_3717_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3717_, 0, v_msg_3675_);
lean_ctor_set(v___x_3717_, 1, v___x_3716_);
v_tag_3718_ = 0;
struct lean_results_1 _res = {v___x_3717_, v_tag_3718_};
return _res;
}
}
else
{
lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; uint8_t v_tag_3701_; 
lean_dec_ref(v_env_3681_);
lean_dec(v_declHint_3676_);
v___x_3695_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_3696_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3696_, 0, v___x_3695_);
lean_ctor_set(v___x_3696_, 1, v_c_3693_);
v___x_3697_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8);
v___x_3698_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3698_, 0, v___x_3696_);
lean_ctor_set(v___x_3698_, 1, v___x_3697_);
v___x_3699_ = l_Lean_MessageData_note(v___x_3698_);
v___x_3700_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3700_, 0, v_msg_3675_);
lean_ctor_set(v___x_3700_, 1, v___x_3699_);
v_tag_3701_ = 0;
struct lean_results_1 _res = {v___x_3700_, v_tag_3701_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3750_; 
lean_dec_ref(v_env_3681_);
lean_dec(v_declHint_3676_);
v_tag_3750_ = 0;
struct lean_results_1 _res = {v_msg_3675_, v_tag_3750_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___boxed(lean_object* v_msg_3751_, lean_object* v_declHint_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_){
_start:
{
lean_object* v_res_3755_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(v_msg_3751_, v_declHint_3752_, v___y_3753_);
v_res_3755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3755_, 0, _res.v0);
}
lean_dec(v___y_3753_);
return v_res_3755_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13(lean_object* v_msg_3756_, lean_object* v_declHint_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_){
_start:
{
lean_object* v___y_3763_; uint8_t v___y_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; uint8_t v_tag_3767_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(v_msg_3756_, v_declHint_3757_, v___y_3761_);
v___y_3763_ = _res.v0;
v___y_3764_ = _res.v1;
}
v___x_3765_ = l_Lean_unknownIdentifierMessageTag;
v___x_3766_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_3766_, 0, v___x_3765_);
lean_ctor_set(v___x_3766_, 1, v___y_3763_);
v_tag_3767_ = 0;
struct lean_results_1 _res = {v___x_3766_, v_tag_3767_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13___boxed(lean_object* v_msg_3768_, lean_object* v_declHint_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_, lean_object* v___y_3773_, lean_object* v___y_3774_){
_start:
{
lean_object* v_res_3775_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13(v_msg_3768_, v_declHint_3769_, v___y_3770_, v___y_3771_, v___y_3772_, v___y_3773_);
v_res_3775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3775_, 0, _res.v0);
}
lean_dec(v___y_3773_);
lean_dec_ref(v___y_3772_);
lean_dec(v___y_3771_);
lean_dec_ref(v___y_3770_);
return v_res_3775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(lean_object* v_ref_3776_, lean_object* v_msg_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_, lean_object* v___y_3781_){
_start:
{
lean_object* v_toCold_3783_; lean_object* v_currRecDepth_3784_; lean_object* v_ref_3785_; uint16_t v_optionFlags_3786_; uint8_t v_suppressElabErrors_3787_; uint8_t v_checkDeprecated_3788_; uint8_t v_isRecordingDeps_3789_; lean_object* v_ref_3790_; lean_object* v___x_3791_; lean_object* v___y_3792_; uint8_t v___y_3793_; 
v_toCold_3783_ = lean_ctor_get(v___y_3780_, 0);
v_currRecDepth_3784_ = lean_ctor_get(v___y_3780_, 1);
v_ref_3785_ = lean_ctor_get(v___y_3780_, 2);
v_optionFlags_3786_ = lean_ctor_get_uint16(v___y_3780_, sizeof(void*)*3);
v_suppressElabErrors_3787_ = lean_ctor_get_uint8(v___y_3780_, sizeof(void*)*3 + 2);
v_checkDeprecated_3788_ = lean_ctor_get_uint8(v___y_3780_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3789_ = lean_ctor_get_uint8(v___y_3780_, sizeof(void*)*3 + 4);
v_ref_3790_ = l_Lean_replaceRef(v_ref_3776_, v_ref_3785_);
lean_inc(v_currRecDepth_3784_);
lean_inc_ref(v_toCold_3783_);
v___x_3791_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3791_, 0, v_toCold_3783_);
lean_ctor_set(v___x_3791_, 1, v_currRecDepth_3784_);
lean_ctor_set(v___x_3791_, 2, v_ref_3790_);
lean_ctor_set_uint16(v___x_3791_, sizeof(void*)*3, v_optionFlags_3786_);
lean_ctor_set_uint8(v___x_3791_, sizeof(void*)*3 + 2, v_suppressElabErrors_3787_);
lean_ctor_set_uint8(v___x_3791_, sizeof(void*)*3 + 3, v_checkDeprecated_3788_);
lean_ctor_set_uint8(v___x_3791_, sizeof(void*)*3 + 4, v_isRecordingDeps_3789_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v_msg_3777_, v___y_3778_, v___y_3779_, v___x_3791_, v___y_3781_);
v___y_3792_ = _res.v0;
v___y_3793_ = _res.v1;
}
lean_dec_ref_known(v___x_3791_, 3);
struct lean_results_1 _res = {v___y_3792_, v___y_3793_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg___boxed(lean_object* v_ref_3794_, lean_object* v_msg_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_){
_start:
{
lean_object* v_res_3801_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(v_ref_3794_, v_msg_3795_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_);
v_res_3801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3801_, 0, _res.v0);
}
lean_dec(v___y_3799_);
lean_dec_ref(v___y_3798_);
lean_dec(v___y_3797_);
lean_dec_ref(v___y_3796_);
lean_dec(v_ref_3794_);
return v_res_3801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(lean_object* v_ref_3802_, lean_object* v_msg_3803_, lean_object* v_declHint_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_, lean_object* v___y_3808_){
_start:
{
lean_object* v___y_3810_; uint8_t v___y_3811_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13(v_msg_3803_, v_declHint_3804_, v___y_3805_, v___y_3806_, v___y_3807_, v___y_3808_);
v___y_3810_ = _res.v0;
v___y_3811_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(v_ref_3802_, v___y_3810_, v___y_3805_, v___y_3806_, v___y_3807_, v___y_3808_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg___boxed(lean_object* v_ref_3814_, lean_object* v_msg_3815_, lean_object* v_declHint_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_){
_start:
{
lean_object* v_res_3822_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(v_ref_3814_, v_msg_3815_, v_declHint_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_);
v_res_3822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3822_, 0, _res.v0);
}
lean_dec(v___y_3820_);
lean_dec_ref(v___y_3819_);
lean_dec(v___y_3818_);
lean_dec_ref(v___y_3817_);
lean_dec(v_ref_3814_);
return v_res_3822_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_3824_; lean_object* v___x_3825_; 
v___x_3824_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__0));
v___x_3825_ = l_Lean_stringToMessageData(v___x_3824_);
return v___x_3825_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(lean_object* v_ref_3826_, lean_object* v_constName_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_){
_start:
{
lean_object* v___x_3833_; uint8_t v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; 
v___x_3833_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1);
v___x_3834_ = 0;
lean_inc(v_constName_3827_);
v___x_3835_ = l_Lean_MessageData_ofConstName(v_constName_3827_, v___x_3834_);
v___x_3836_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3836_, 0, v___x_3833_);
lean_ctor_set(v___x_3836_, 1, v___x_3835_);
v___x_3837_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_3838_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3838_, 0, v___x_3836_);
lean_ctor_set(v___x_3838_, 1, v___x_3837_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(v_ref_3826_, v___x_3838_, v_constName_3827_, v___y_3828_, v___y_3829_, v___y_3830_, v___y_3831_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___boxed(lean_object* v_ref_3841_, lean_object* v_constName_3842_, lean_object* v___y_3843_, lean_object* v___y_3844_, lean_object* v___y_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_){
_start:
{
lean_object* v_res_3848_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(v_ref_3841_, v_constName_3842_, v___y_3843_, v___y_3844_, v___y_3845_, v___y_3846_);
v_res_3848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3848_, 0, _res.v0);
}
lean_dec(v___y_3846_);
lean_dec_ref(v___y_3845_);
lean_dec(v___y_3844_);
lean_dec_ref(v___y_3843_);
lean_dec(v_ref_3841_);
return v_res_3848_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(lean_object* v_constName_3849_, lean_object* v___y_3850_, lean_object* v___y_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_){
_start:
{
lean_object* v_ref_3855_; 
v_ref_3855_ = lean_ctor_get(v___y_3852_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(v_ref_3855_, v_constName_3849_, v___y_3850_, v___y_3851_, v___y_3852_, v___y_3853_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_constName_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_, lean_object* v___y_3862_, lean_object* v___y_3863_){
_start:
{
lean_object* v_res_3864_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(v_constName_3858_, v___y_3859_, v___y_3860_, v___y_3861_, v___y_3862_);
v_res_3864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3864_, 0, _res.v0);
}
lean_dec(v___y_3862_);
lean_dec_ref(v___y_3861_);
lean_dec(v___y_3860_);
lean_dec_ref(v___y_3859_);
return v_res_3864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(lean_object* v_constName_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_){
_start:
{
lean_object* v___x_3871_; lean_object* v_env_3872_; uint8_t v___x_3873_; lean_object* v___x_3874_; 
v___x_3871_ = lean_st_ref_get(v___y_3869_);
v_env_3872_ = lean_ctor_get(v___x_3871_, 0);
lean_inc_ref(v_env_3872_);
lean_dec(v___x_3871_);
v___x_3873_ = 0;
v___x_3874_ = l_Lean_Environment_find_x3f(v_env_3872_, v_constName_3865_, v___x_3873_);
lean_dec_ref(v_env_3872_);
if (!lean_is_scalar(v___x_3874_))
{
lean_object* v_val_3877_; uint8_t v_tag_3878_; 
lean_dec(v_constName_3865_);
v_val_3877_ = lean_ctor_get(v___x_3874_, 0);
lean_inc(v_val_3877_);
lean_dec_ref_known(v___x_3874_, 1);
v_tag_3878_ = 0;
struct lean_results_1 _res = {v_val_3877_, v_tag_3878_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(v_constName_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3869_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0___boxed(lean_object* v_constName_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_){
_start:
{
lean_object* v_res_3885_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(v_constName_3879_, v___y_3880_, v___y_3881_, v___y_3882_, v___y_3883_);
v_res_3885_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3885_, 0, _res.v0);
}
lean_dec(v___y_3883_);
lean_dec_ref(v___y_3882_);
lean_dec(v___y_3881_);
lean_dec_ref(v___y_3880_);
return v_res_3885_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0(lean_object* v_declName_3886_, lean_object* v___y_3887_, lean_object* v___y_3888_, lean_object* v___y_3889_, lean_object* v___y_3890_){
_start:
{
lean_object* v___y_3892_; uint8_t v___y_3893_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(v_declName_3886_, v___y_3887_, v___y_3888_, v___y_3889_, v___y_3890_);
v___y_3892_ = _res.v0;
v___y_3893_ = _res.v1;
}
if (v___y_3893_ == 0)
{
if (lean_obj_tag(v___y_3892_) == 5)
{
lean_object* v_val_3894_; uint8_t v_hasLargeElim_3895_; uint8_t v_tag_3896_; lean_object* v___x_3897_; 
v_val_3894_ = lean_ctor_get(v___y_3892_, 0);
lean_inc_ref(v_val_3894_);
lean_dec_ref_known(v___y_3892_, 1);
v_hasLargeElim_3895_ = lean_ctor_get_uint8(v_val_3894_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_3894_);
v_tag_3896_ = 0;
v___x_3897_ = lean_box(v_hasLargeElim_3895_);
struct lean_results_1 _res = {v___x_3897_, v_tag_3896_};
return _res;
}
else
{
uint8_t v___x_3898_; uint8_t v_tag_3899_; lean_object* v___x_3900_; 
lean_dec(v___y_3892_);
v___x_3898_ = 0;
v_tag_3899_ = 0;
v___x_3900_ = lean_box(v___x_3898_);
struct lean_results_1 _res = {v___x_3900_, v_tag_3899_};
return _res;
}
}
else
{
uint8_t v_tag_3901_; 
v_tag_3901_ = 1;
struct lean_results_1 _res = {v___y_3892_, v_tag_3901_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0___boxed(lean_object* v_declName_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_, lean_object* v___y_3906_, lean_object* v___y_3907_){
_start:
{
lean_object* v_res_3908_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0(v_declName_3902_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_);
v_res_3908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3908_, 0, _res.v0);
}
lean_dec(v___y_3906_);
lean_dec_ref(v___y_3905_);
lean_dec(v___y_3904_);
lean_dec_ref(v___y_3903_);
return v_res_3908_;
}
}
static lean_object* _init_l_Lean_Meta_mkInjectiveTheorems___closed__0(void){
_start:
{
lean_object* v___x_3909_; lean_object* v___x_3910_; 
v___x_3909_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_3910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3910_, 0, v___x_3909_);
return v___x_3910_;
}
}
static lean_object* _init_l_Lean_Meta_mkInjectiveTheorems___closed__1(void){
_start:
{
lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; 
v___x_3911_ = lean_box(1);
v___x_3912_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3);
v___x_3913_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_3914_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3914_, 0, v___x_3913_);
lean_ctor_set(v___x_3914_, 1, v___x_3912_);
lean_ctor_set(v___x_3914_, 2, v___x_3911_);
return v___x_3914_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkInjectiveTheorems(lean_object* v_declName_3917_, lean_object* v_a_3918_, lean_object* v_a_3919_, lean_object* v_a_3920_, lean_object* v_a_3921_){
_start:
{
lean_object* v___f_3923_; lean_object* v___x_3924_; lean_object* v_env_3925_; lean_object* v___x_3926_; lean_object* v___y_3927_; uint8_t v___y_3928_; 
lean_inc(v_declName_3917_);
v___f_3923_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3923_, 0, v_declName_3917_);
v___x_3924_ = lean_st_ref_get(v_a_3921_);
v_env_3925_ = lean_ctor_get(v___x_3924_, 0);
lean_inc_ref(v_env_3925_);
lean_dec(v___x_3924_);
v___x_3926_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3920_);
{
struct lean_results_1 _res = l_Lean_Meta_isInductivePredicate(v_declName_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
v___y_3927_ = _res.v0;
v___y_3928_ = _res.v1;
}
if (v___y_3928_ == 0)
{
lean_object* v___y_3929_; uint8_t v___y_3930_; 
lean_inc(v_declName_3917_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0(v_declName_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
v___y_3929_ = _res.v0;
v___y_3930_ = _res.v1;
}
if (v___y_3930_ == 0)
{
lean_object* v___x_3934_; uint8_t v___x_3935_; uint8_t v___x_3936_; 
v___x_3934_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1));
v___x_3935_ = 1;
v___x_3936_ = l_Lean_Environment_contains(v_env_3925_, v___x_3934_, v___x_3935_);
lean_dec_ref(v_env_3925_);
if (v___x_3936_ == 0)
{
lean_dec(v___y_3929_);
lean_dec(v___y_3927_);
lean_dec_ref(v___x_3926_);
lean_dec_ref(v___f_3923_);
lean_dec(v_declName_3917_);
goto v___jp_3931_;
}
else
{
lean_object* v___x_3937_; uint8_t v___x_3938_; 
v___x_3937_ = l_Lean_Meta_genInjectivity;
v___x_3938_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v___x_3926_, v___x_3937_);
lean_dec_ref(v___x_3926_);
if (v___x_3938_ == 0)
{
lean_dec(v___y_3929_);
lean_dec(v___y_3927_);
lean_dec_ref(v___f_3923_);
lean_dec(v_declName_3917_);
goto v___jp_3931_;
}
else
{
uint8_t v___x_3939_; 
v___x_3939_ = lean_unbox(v___y_3927_);
lean_dec(v___y_3927_);
if (v___x_3939_ == 0)
{
uint8_t v___x_3940_; 
v___x_3940_ = lean_unbox(v___y_3929_);
if (v___x_3940_ == 0)
{
lean_dec(v___y_3929_);
lean_dec_ref(v___f_3923_);
lean_dec(v_declName_3917_);
goto v___jp_3931_;
}
else
{
lean_object* v_toCold_3941_; lean_object* v_options_3942_; uint8_t v_hasTrace_3943_; 
v_toCold_3941_ = lean_ctor_get(v_a_3920_, 0);
v_options_3942_ = lean_ctor_get(v_toCold_3941_, 2);
v_hasTrace_3943_ = lean_ctor_get_uint8(v_options_3942_, sizeof(void*)*1);
if (v_hasTrace_3943_ == 0)
{
lean_object* v___y_3944_; uint8_t v___y_3945_; 
lean_dec_ref(v___f_3923_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
v___y_3944_ = _res.v0;
v___y_3945_ = _res.v1;
}
if (v___y_3945_ == 0)
{
uint8_t v_isUnsafe_3946_; 
v_isUnsafe_3946_ = lean_ctor_get_uint8(v___y_3944_, sizeof(void*)*6 + 1);
if (v_isUnsafe_3946_ == 0)
{
lean_object* v_ctors_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___f_3952_; 
v_ctors_3947_ = lean_ctor_get(v___y_3944_, 4);
lean_inc(v_ctors_3947_);
lean_dec(v___y_3944_);
v___x_3948_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_3949_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_3950_ = lean_box(0);
v___x_3951_ = lean_box(v_isUnsafe_3946_);
v___f_3952_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_3952_, 0, v___y_3929_);
lean_closure_set(v___f_3952_, 1, v___x_3951_);
lean_closure_set(v___f_3952_, 2, v_ctors_3947_);
lean_closure_set(v___f_3952_, 3, v___x_3950_);
return l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_3948_, v___x_3949_, v___f_3952_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
}
else
{
lean_object* v___x_3955_; uint8_t v_tag_3956_; 
lean_dec(v___y_3944_);
lean_dec(v___y_3929_);
v___x_3955_ = lean_box(0);
v_tag_3956_ = 0;
struct lean_results_1 _res = {v___x_3955_, v_tag_3956_};
return _res;
}
}
else
{
uint8_t v_tag_3957_; 
lean_dec(v___y_3929_);
v_tag_3957_ = 1;
struct lean_results_1 _res = {v___y_3944_, v_tag_3957_};
return _res;
}
}
else
{
lean_object* v_inheritedTraceOptions_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; uint8_t v___x_3962_; lean_object* v___y_3964_; lean_object* v___y_3965_; lean_object* v_a_3966_; lean_object* v___y_3980_; lean_object* v___y_3981_; lean_object* v_a_3982_; lean_object* v___y_3985_; lean_object* v___y_3986_; lean_object* v_a_3987_; lean_object* v___y_3990_; lean_object* v___y_3991_; lean_object* v_a_3992_; lean_object* v___y_4003_; lean_object* v___y_4004_; lean_object* v_a_4005_; lean_object* v___y_4008_; lean_object* v___y_4009_; lean_object* v_a_4010_; 
v_inheritedTraceOptions_3958_ = lean_ctor_get(v_toCold_3941_, 11);
v___x_3959_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_3960_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0));
v___x_3961_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3);
v___x_3962_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3958_, v_options_3942_, v___x_3961_);
if (v___x_3962_ == 0)
{
lean_object* v___x_4043_; uint8_t v___x_4044_; 
v___x_4043_ = l_Lean_trace_profiler;
v___x_4044_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_3942_, v___x_4043_);
if (v___x_4044_ == 0)
{
lean_object* v___y_4045_; uint8_t v___y_4046_; 
lean_dec_ref(v___f_3923_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
v___y_4045_ = _res.v0;
v___y_4046_ = _res.v1;
}
if (v___y_4046_ == 0)
{
uint8_t v_isUnsafe_4047_; 
v_isUnsafe_4047_ = lean_ctor_get_uint8(v___y_4045_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4047_ == 0)
{
lean_object* v_ctors_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; lean_object* v___x_4052_; lean_object* v___f_4053_; 
v_ctors_4048_ = lean_ctor_get(v___y_4045_, 4);
lean_inc(v_ctors_4048_);
lean_dec(v___y_4045_);
v___x_4049_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_4050_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_4051_ = lean_box(0);
v___x_4052_ = lean_box(v_isUnsafe_4047_);
v___f_4053_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4053_, 0, v___y_3929_);
lean_closure_set(v___f_4053_, 1, v___x_4052_);
lean_closure_set(v___f_4053_, 2, v_ctors_4048_);
lean_closure_set(v___f_4053_, 3, v___x_4051_);
return l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_4049_, v___x_4050_, v___f_4053_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
}
else
{
lean_object* v___x_4056_; uint8_t v_tag_4057_; 
lean_dec(v___y_4045_);
lean_dec(v___y_3929_);
v___x_4056_ = lean_box(0);
v_tag_4057_ = 0;
struct lean_results_1 _res = {v___x_4056_, v_tag_4057_};
return _res;
}
}
else
{
uint8_t v_tag_4058_; 
lean_dec(v___y_3929_);
v_tag_4058_ = 1;
struct lean_results_1 _res = {v___y_4045_, v_tag_4058_};
return _res;
}
}
else
{
goto v___jp_4012_;
}
}
else
{
goto v___jp_4012_;
}
v___jp_3963_:
{
lean_object* v___x_3967_; double v___x_3968_; double v___x_3969_; double v___x_3970_; double v___x_3971_; double v___x_3972_; lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; 
v___x_3967_ = lean_io_mono_nanos_now();
v___x_3968_ = lean_float_of_nat(v___y_3964_);
lean_dec(v___y_3964_);
v___x_3969_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3970_ = lean_float_div(v___x_3968_, v___x_3969_);
v___x_3971_ = lean_float_of_nat(v___x_3967_);
lean_dec(v___x_3967_);
v___x_3972_ = lean_float_div(v___x_3971_, v___x_3969_);
v___x_3973_ = lean_box_float(v___x_3970_);
v___x_3974_ = lean_box_float(v___x_3972_);
v___x_3975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3975_, 0, v___x_3973_);
lean_ctor_set(v___x_3975_, 1, v___x_3974_);
v___x_3976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3976_, 0, v_a_3966_);
lean_ctor_set(v___x_3976_, 1, v___x_3975_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v___x_3959_, v___x_3935_, v___x_3960_, v_options_3942_, v___x_3962_, v___y_3965_, v___f_3923_, v___x_3976_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
}
v___jp_3979_:
{
lean_object* v___x_3983_; 
v___x_3983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3983_, 0, v_a_3982_);
v___y_3964_ = v___y_3980_;
v___y_3965_ = v___y_3981_;
v_a_3966_ = v___x_3983_;
goto v___jp_3963_;
}
v___jp_3984_:
{
lean_object* v___x_3988_; 
v___x_3988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3988_, 0, v_a_3987_);
v___y_3964_ = v___y_3985_;
v___y_3965_ = v___y_3986_;
v_a_3966_ = v___x_3988_;
goto v___jp_3963_;
}
v___jp_3989_:
{
lean_object* v___x_3993_; double v___x_3994_; double v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; 
v___x_3993_ = lean_io_get_num_heartbeats();
v___x_3994_ = lean_float_of_nat(v___y_3990_);
lean_dec(v___y_3990_);
v___x_3995_ = lean_float_of_nat(v___x_3993_);
lean_dec(v___x_3993_);
v___x_3996_ = lean_box_float(v___x_3994_);
v___x_3997_ = lean_box_float(v___x_3995_);
v___x_3998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3998_, 0, v___x_3996_);
lean_ctor_set(v___x_3998_, 1, v___x_3997_);
v___x_3999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3999_, 0, v_a_3992_);
lean_ctor_set(v___x_3999_, 1, v___x_3998_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v___x_3959_, v___x_3935_, v___x_3960_, v_options_3942_, v___x_3962_, v___y_3991_, v___f_3923_, v___x_3999_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
}
v___jp_4002_:
{
lean_object* v___x_4006_; 
v___x_4006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4006_, 0, v_a_4005_);
v___y_3990_ = v___y_4003_;
v___y_3991_ = v___y_4004_;
v_a_3992_ = v___x_4006_;
goto v___jp_3989_;
}
v___jp_4007_:
{
lean_object* v___x_4011_; 
v___x_4011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4011_, 0, v_a_4010_);
v___y_3990_ = v___y_4008_;
v___y_3991_ = v___y_4009_;
v_a_3992_ = v___x_4011_;
goto v___jp_3989_;
}
v___jp_4012_:
{
lean_object* v___y_4013_; uint8_t v___y_4014_; lean_object* v___x_4015_; uint8_t v___x_4016_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v_a_3921_);
v___y_4013_ = _res.v0;
v___y_4014_ = _res.v1;
}
v___x_4015_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4016_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_3942_, v___x_4015_);
if (v___x_4016_ == 0)
{
lean_object* v___x_4017_; lean_object* v___y_4018_; uint8_t v___y_4019_; 
v___x_4017_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
v___y_4018_ = _res.v0;
v___y_4019_ = _res.v1;
}
if (v___y_4019_ == 0)
{
uint8_t v_isUnsafe_4020_; 
v_isUnsafe_4020_ = lean_ctor_get_uint8(v___y_4018_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4020_ == 0)
{
lean_object* v_ctors_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___f_4026_; lean_object* v___y_4027_; uint8_t v___y_4028_; 
v_ctors_4021_ = lean_ctor_get(v___y_4018_, 4);
lean_inc(v_ctors_4021_);
lean_dec(v___y_4018_);
v___x_4022_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_4023_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_4024_ = lean_box(0);
v___x_4025_ = lean_box(v_isUnsafe_4020_);
v___f_4026_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4026_, 0, v___y_3929_);
lean_closure_set(v___f_4026_, 1, v___x_4025_);
lean_closure_set(v___f_4026_, 2, v_ctors_4021_);
lean_closure_set(v___f_4026_, 3, v___x_4024_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_4022_, v___x_4023_, v___f_4026_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
v___y_4027_ = _res.v0;
v___y_4028_ = _res.v1;
}
if (v___y_4028_ == 0)
{
v___y_3985_ = v___x_4017_;
v___y_3986_ = v___y_4013_;
v_a_3987_ = v___y_4027_;
goto v___jp_3984_;
}
else
{
v___y_3980_ = v___x_4017_;
v___y_3981_ = v___y_4013_;
v_a_3982_ = v___y_4027_;
goto v___jp_3979_;
}
}
else
{
lean_object* v___x_4029_; 
lean_dec(v___y_4018_);
lean_dec(v___y_3929_);
v___x_4029_ = lean_box(0);
v___y_3985_ = v___x_4017_;
v___y_3986_ = v___y_4013_;
v_a_3987_ = v___x_4029_;
goto v___jp_3984_;
}
}
else
{
lean_dec(v___y_3929_);
v___y_3980_ = v___x_4017_;
v___y_3981_ = v___y_4013_;
v_a_3982_ = v___y_4018_;
goto v___jp_3979_;
}
}
else
{
lean_object* v___x_4030_; lean_object* v___y_4031_; uint8_t v___y_4032_; 
v___x_4030_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
v___y_4031_ = _res.v0;
v___y_4032_ = _res.v1;
}
if (v___y_4032_ == 0)
{
uint8_t v_isUnsafe_4033_; 
v_isUnsafe_4033_ = lean_ctor_get_uint8(v___y_4031_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4033_ == 0)
{
lean_object* v_ctors_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___f_4039_; lean_object* v___y_4040_; uint8_t v___y_4041_; 
v_ctors_4034_ = lean_ctor_get(v___y_4031_, 4);
lean_inc(v_ctors_4034_);
lean_dec(v___y_4031_);
v___x_4035_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_4036_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_4037_ = lean_box(0);
v___x_4038_ = lean_box(v_isUnsafe_4033_);
v___f_4039_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4039_, 0, v___y_3929_);
lean_closure_set(v___f_4039_, 1, v___x_4038_);
lean_closure_set(v___f_4039_, 2, v_ctors_4034_);
lean_closure_set(v___f_4039_, 3, v___x_4037_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_4035_, v___x_4036_, v___f_4039_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_);
v___y_4040_ = _res.v0;
v___y_4041_ = _res.v1;
}
if (v___y_4041_ == 0)
{
v___y_4003_ = v___x_4030_;
v___y_4004_ = v___y_4013_;
v_a_4005_ = v___y_4040_;
goto v___jp_4002_;
}
else
{
v___y_4008_ = v___x_4030_;
v___y_4009_ = v___y_4013_;
v_a_4010_ = v___y_4040_;
goto v___jp_4007_;
}
}
else
{
lean_object* v___x_4042_; 
lean_dec(v___y_4031_);
lean_dec(v___y_3929_);
v___x_4042_ = lean_box(0);
v___y_4003_ = v___x_4030_;
v___y_4004_ = v___y_4013_;
v_a_4005_ = v___x_4042_;
goto v___jp_4002_;
}
}
else
{
lean_dec(v___y_3929_);
v___y_4008_ = v___x_4030_;
v___y_4009_ = v___y_4013_;
v_a_4010_ = v___y_4031_;
goto v___jp_4007_;
}
}
}
}
}
}
else
{
lean_dec(v___y_3929_);
lean_dec_ref(v___f_3923_);
lean_dec(v_declName_3917_);
goto v___jp_3931_;
}
}
}
v___jp_3931_:
{
lean_object* v___x_3932_; uint8_t v_tag_3933_; 
v___x_3932_ = lean_box(0);
v_tag_3933_ = 0;
struct lean_results_1 _res = {v___x_3932_, v_tag_3933_};
return _res;
}
}
else
{
uint8_t v_tag_4059_; 
lean_dec(v___y_3927_);
lean_dec_ref(v___x_3926_);
lean_dec_ref(v_env_3925_);
lean_dec_ref(v___f_3923_);
lean_dec(v_declName_3917_);
v_tag_4059_ = 1;
struct lean_results_1 _res = {v___y_3929_, v_tag_4059_};
return _res;
}
}
else
{
uint8_t v_tag_4060_; 
lean_dec_ref(v___x_3926_);
lean_dec_ref(v_env_3925_);
lean_dec_ref(v___f_3923_);
lean_dec(v_declName_3917_);
v_tag_4060_ = 1;
struct lean_results_1 _res = {v___y_3927_, v_tag_4060_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___boxed(lean_object* v_declName_4061_, lean_object* v_a_4062_, lean_object* v_a_4063_, lean_object* v_a_4064_, lean_object* v_a_4065_, lean_object* v_a_4066_){
_start:
{
lean_object* v_res_4067_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkInjectiveTheorems(v_declName_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_);
v_res_4067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4067_, 0, _res.v0);
}
lean_dec(v_a_4065_);
lean_dec_ref(v_a_4064_);
lean_dec(v_a_4063_);
lean_dec_ref(v_a_4062_);
return v_res_4067_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6(lean_object* v_00_u03b2_4068_){
_start:
{
lean_object* v___x_4069_; 
v___x_4069_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
return v___x_4069_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3(lean_object* v_00_u03b1_4070_, lean_object* v_x_4071_, uint8_t v_isExporting_4072_, lean_object* v___y_4073_, lean_object* v___y_4074_, lean_object* v___y_4075_, lean_object* v___y_4076_){
_start:
{
return l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(v_x_4071_, v_isExporting_4072_, v___y_4073_, v___y_4074_, v___y_4075_, v___y_4076_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___boxed(lean_object* v_00_u03b1_4080_, lean_object* v_x_4081_, lean_object* v_isExporting_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_, lean_object* v___y_4087_){
_start:
{
uint8_t v_isExporting_boxed_4088_; lean_object* v_res_4089_; 
v_isExporting_boxed_4088_ = lean_unbox(v_isExporting_4082_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3(v_00_u03b1_4080_, v_x_4081_, v_isExporting_boxed_4088_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_);
v_res_4089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4089_, 0, _res.v0);
}
lean_dec(v___y_4086_);
lean_dec_ref(v___y_4085_);
lean_dec(v___y_4084_);
lean_dec_ref(v___y_4083_);
return v_res_4089_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4(uint8_t v_a_4090_, uint8_t v___x_4091_, lean_object* v_as_4092_, lean_object* v_as_x27_4093_, lean_object* v_b_4094_, lean_object* v_a_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(v_a_4090_, v___x_4091_, v_as_x27_4093_, v_b_4094_, v___y_4096_, v___y_4097_, v___y_4098_, v___y_4099_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___boxed(lean_object* v_a_4103_, lean_object* v___x_4104_, lean_object* v_as_4105_, lean_object* v_as_x27_4106_, lean_object* v_b_4107_, lean_object* v_a_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_){
_start:
{
uint8_t v_a_19610__boxed_4114_; uint8_t v___x_19611__boxed_4115_; lean_object* v_res_4116_; 
v_a_19610__boxed_4114_ = lean_unbox(v_a_4103_);
v___x_19611__boxed_4115_ = lean_unbox(v___x_4104_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4(v_a_19610__boxed_4114_, v___x_19611__boxed_4115_, v_as_4105_, v_as_x27_4106_, v_b_4107_, v_a_4108_, v___y_4109_, v___y_4110_, v___y_4111_, v___y_4112_);
v_res_4116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4116_, 0, _res.v0);
}
lean_dec(v___y_4112_);
lean_dec_ref(v___y_4111_);
lean_dec(v___y_4110_);
lean_dec_ref(v___y_4109_);
lean_dec(v_as_x27_4106_);
lean_dec(v_as_4105_);
return v_res_4116_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8(lean_object* v_00_u03b2_4117_){
_start:
{
lean_object* v___x_4118_; 
v___x_4118_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
return v___x_4118_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg(){
_start:
{
lean_object* v___x_4120_; 
v___x_4120_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
return v___x_4120_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg___boxed(lean_object* v___dummy_4121_){
_start:
{
lean_object* v_res_4122_; 
v_res_4122_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg();
return v_res_4122_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5(lean_object* v_00_u03b2_4123_){
_start:
{
lean_object* v___x_4124_; 
v___x_4124_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
return v___x_4124_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4125_, lean_object* v_constName_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(v_constName_4126_, v___y_4127_, v___y_4128_, v___y_4129_, v___y_4130_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4134_, lean_object* v_constName_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_){
_start:
{
lean_object* v_res_4141_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2(v_00_u03b1_4134_, v_constName_4135_, v___y_4136_, v___y_4137_, v___y_4138_, v___y_4139_);
v_res_4141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4141_, 0, _res.v0);
}
lean_dec(v___y_4139_);
lean_dec_ref(v___y_4138_);
lean_dec(v___y_4137_);
lean_dec_ref(v___y_4136_);
return v_res_4141_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9(lean_object* v_00_u03b1_4142_, lean_object* v_ref_4143_, lean_object* v_constName_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(v_ref_4143_, v_constName_4144_, v___y_4145_, v___y_4146_, v___y_4147_, v___y_4148_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___boxed(lean_object* v_00_u03b1_4152_, lean_object* v_ref_4153_, lean_object* v_constName_4154_, lean_object* v___y_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_, lean_object* v___y_4158_, lean_object* v___y_4159_){
_start:
{
lean_object* v_res_4160_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9(v_00_u03b1_4152_, v_ref_4153_, v_constName_4154_, v___y_4155_, v___y_4156_, v___y_4157_, v___y_4158_);
v_res_4160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4160_, 0, _res.v0);
}
lean_dec(v___y_4158_);
lean_dec_ref(v___y_4157_);
lean_dec(v___y_4156_);
lean_dec_ref(v___y_4155_);
lean_dec(v_ref_4153_);
return v_res_4160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12(lean_object* v_00_u03b1_4161_, lean_object* v_ref_4162_, lean_object* v_msg_4163_, lean_object* v_declHint_4164_, lean_object* v___y_4165_, lean_object* v___y_4166_, lean_object* v___y_4167_, lean_object* v___y_4168_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(v_ref_4162_, v_msg_4163_, v_declHint_4164_, v___y_4165_, v___y_4166_, v___y_4167_, v___y_4168_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___boxed(lean_object* v_00_u03b1_4172_, lean_object* v_ref_4173_, lean_object* v_msg_4174_, lean_object* v_declHint_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_){
_start:
{
lean_object* v_res_4181_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12(v_00_u03b1_4172_, v_ref_4173_, v_msg_4174_, v_declHint_4175_, v___y_4176_, v___y_4177_, v___y_4178_, v___y_4179_);
v_res_4181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4181_, 0, _res.v0);
}
lean_dec(v___y_4179_);
lean_dec_ref(v___y_4178_);
lean_dec(v___y_4177_);
lean_dec_ref(v___y_4176_);
lean_dec(v_ref_4173_);
return v_res_4181_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14(lean_object* v_msg_4182_, lean_object* v_declHint_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(v_msg_4182_, v_declHint_4183_, v___y_4187_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___boxed(lean_object* v_msg_4191_, lean_object* v_declHint_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_, lean_object* v___y_4195_, lean_object* v___y_4196_, lean_object* v___y_4197_){
_start:
{
lean_object* v_res_4198_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14(v_msg_4191_, v_declHint_4192_, v___y_4193_, v___y_4194_, v___y_4195_, v___y_4196_);
v_res_4198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4198_, 0, _res.v0);
}
lean_dec(v___y_4196_);
lean_dec_ref(v___y_4195_);
lean_dec(v___y_4194_);
lean_dec_ref(v___y_4193_);
return v_res_4198_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14(lean_object* v_00_u03b1_4199_, lean_object* v_ref_4200_, lean_object* v_msg_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(v_ref_4200_, v_msg_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___boxed(lean_object* v_00_u03b1_4209_, lean_object* v_ref_4210_, lean_object* v_msg_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_){
_start:
{
lean_object* v_res_4217_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14(v_00_u03b1_4209_, v_ref_4210_, v_msg_4211_, v___y_4212_, v___y_4213_, v___y_4214_, v___y_4215_);
v_res_4217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4217_, 0, _res.v0);
}
lean_dec(v___y_4215_);
lean_dec_ref(v___y_4214_);
lean_dec(v___y_4213_);
lean_dec_ref(v___y_4212_);
lean_dec(v_ref_4210_);
return v_res_4217_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; 
v___x_4258_ = lean_unsigned_to_nat(4172903888u);
v___x_4259_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_));
v___x_4260_ = l_Lean_Name_num___override(v___x_4259_, v___x_4258_);
return v___x_4260_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; 
v___x_4262_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_));
v___x_4263_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
v___x_4264_ = l_Lean_Name_str___override(v___x_4263_, v___x_4262_);
return v___x_4264_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; 
v___x_4266_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_));
v___x_4267_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
v___x_4268_ = l_Lean_Name_str___override(v___x_4267_, v___x_4266_);
return v___x_4268_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; 
v___x_4269_ = lean_unsigned_to_nat(2u);
v___x_4270_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
v___x_4271_ = l_Lean_Name_num___override(v___x_4270_, v___x_4269_);
return v___x_4271_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4273_; uint8_t v___x_4274_; lean_object* v___x_4275_; 
v___x_4273_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_4274_ = 0;
v___x_4275_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_4273_, v___x_4274_, v___x_4275_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2____boxed(lean_object* v_a_4278_){
_start:
{
lean_object* v_res_4279_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_();
v_res_4279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4279_, 0, _res.v0);
}
return v_res_4279_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(lean_object* v_a_4280_, lean_object* v_b_4281_){
_start:
{
lean_object* v_array_4282_; lean_object* v_start_4283_; lean_object* v_stop_4284_; lean_object* v___x_4286_; uint8_t v_isShared_4287_; uint8_t v_isSharedCheck_4297_; 
v_array_4282_ = lean_ctor_get(v_a_4280_, 0);
v_start_4283_ = lean_ctor_get(v_a_4280_, 1);
v_stop_4284_ = lean_ctor_get(v_a_4280_, 2);
v_isSharedCheck_4297_ = !lean_is_exclusive(v_a_4280_);
if (v_isSharedCheck_4297_ == 0)
{
v___x_4286_ = v_a_4280_;
v_isShared_4287_ = v_isSharedCheck_4297_;
goto v_resetjp_4285_;
}
else
{
lean_inc(v_stop_4284_);
lean_inc(v_start_4283_);
lean_inc(v_array_4282_);
lean_dec(v_a_4280_);
v___x_4286_ = lean_box(0);
v_isShared_4287_ = v_isSharedCheck_4297_;
goto v_resetjp_4285_;
}
v_resetjp_4285_:
{
uint8_t v___x_4288_; 
v___x_4288_ = lean_nat_dec_lt(v_start_4283_, v_stop_4284_);
if (v___x_4288_ == 0)
{
lean_del_object(v___x_4286_);
lean_dec(v_stop_4284_);
lean_dec(v_start_4283_);
lean_dec_ref(v_array_4282_);
return v_b_4281_;
}
else
{
lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v___x_4292_; 
v___x_4289_ = lean_unsigned_to_nat(1u);
v___x_4290_ = lean_nat_add(v_start_4283_, v___x_4289_);
lean_inc_ref(v_array_4282_);
if (v_isShared_4287_ == 0)
{
lean_ctor_set(v___x_4286_, 1, v___x_4290_);
v___x_4292_ = v___x_4286_;
goto v_reusejp_4291_;
}
else
{
lean_object* v_reuseFailAlloc_4296_; 
v_reuseFailAlloc_4296_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4296_, 0, v_array_4282_);
lean_ctor_set(v_reuseFailAlloc_4296_, 1, v___x_4290_);
lean_ctor_set(v_reuseFailAlloc_4296_, 2, v_stop_4284_);
v___x_4292_ = v_reuseFailAlloc_4296_;
goto v_reusejp_4291_;
}
v_reusejp_4291_:
{
lean_object* v___x_4293_; lean_object* v___x_4294_; 
v___x_4293_ = lean_array_fget(v_array_4282_, v_start_4283_);
lean_dec(v_start_4283_);
lean_dec_ref(v_array_4282_);
v___x_4294_ = lean_array_push(v_b_4281_, v___x_4293_);
v_a_4280_ = v___x_4292_;
v_b_4281_ = v___x_4294_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getCtorAppIndices_x3f(lean_object* v_ctorApp_4300_, lean_object* v_a_4301_, lean_object* v_a_4302_, lean_object* v_a_4303_, lean_object* v_a_4304_){
_start:
{
lean_object* v___y_4307_; lean_object* v_lower_4308_; lean_object* v_upper_4309_; lean_object* v_typeFn_4316_; lean_object* v_typeArgs_4317_; lean_object* v___y_4318_; lean_object* v___y_4319_; lean_object* v___y_4320_; lean_object* v___y_4321_; lean_object* v___x_4339_; 
v___x_4339_ = lean_infer_type(v_ctorApp_4300_, v_a_4301_, v_a_4302_, v_a_4303_, v_a_4304_);
if (lean_ptr_tag(v___x_4339_) == 0)
{
lean_object* v_a_4340_; lean_object* v___y_4341_; uint8_t v___y_4342_; 
v_a_4340_ = lean_ctor_get(v___x_4339_, 0);
lean_inc(v_a_4340_);
lean_dec_ref_known(v___x_4339_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_4340_, v_a_4301_, v_a_4302_, v_a_4303_, v_a_4304_);
v___y_4341_ = _res.v0;
v___y_4342_ = _res.v1;
}
if (v___y_4342_ == 0)
{
lean_object* v___x_4343_; uint8_t v___x_4344_; 
v___x_4343_ = l_Lean_Expr_getAppFn(v___y_4341_);
v___x_4344_ = l_Lean_Expr_isApp(v___y_4341_);
if (v___x_4344_ == 0)
{
lean_object* v___x_4345_; 
lean_dec(v___y_4341_);
v___x_4345_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v_typeFn_4316_ = v___x_4343_;
v_typeArgs_4317_ = v___x_4345_;
v___y_4318_ = v_a_4301_;
v___y_4319_ = v_a_4302_;
v___y_4320_ = v_a_4303_;
v___y_4321_ = v_a_4304_;
goto v___jp_4315_;
}
else
{
lean_object* v___x_4346_; lean_object* v___x_4347_; 
v___x_4346_ = l_Lean_Expr_getAppNumArgs(v___y_4341_);
v___x_4347_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4346_, v___y_4341_);
lean_dec(v___y_4341_);
lean_dec(v___x_4346_);
v_typeFn_4316_ = v___x_4343_;
v_typeArgs_4317_ = v___x_4347_;
v___y_4318_ = v_a_4301_;
v___y_4319_ = v_a_4302_;
v___y_4320_ = v_a_4303_;
v___y_4321_ = v_a_4304_;
goto v___jp_4315_;
}
}
else
{
uint8_t v_tag_4348_; 
v_tag_4348_ = 1;
struct lean_results_1 _res = {v___y_4341_, v_tag_4348_};
return _res;
}
}
else
{
lean_object* v_a_4349_; uint8_t v_tag_4350_; 
v_a_4349_ = lean_ctor_get(v___x_4339_, 0);
lean_inc(v_a_4349_);
lean_dec_ref_known(v___x_4339_, 1);
v_tag_4350_ = 1;
struct lean_results_1 _res = {v_a_4349_, v_tag_4350_};
return _res;
}
v___jp_4306_:
{
lean_object* v___x_4310_; lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4313_; uint8_t v_tag_4314_; 
v___x_4310_ = l_Array_toSubarray___redArg(v___y_4307_, v_lower_4308_, v_upper_4309_);
v___x_4311_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_4312_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(v___x_4310_, v___x_4311_);
v___x_4313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4313_, 0, v___x_4312_);
v_tag_4314_ = 0;
struct lean_results_1 _res = {v___x_4313_, v_tag_4314_};
return _res;
}
v___jp_4315_:
{
if (lean_ptr_tag(v_typeFn_4316_) == 4)
{
lean_object* v_declName_4322_; lean_object* v___y_4323_; uint8_t v___y_4324_; 
v_declName_4322_ = lean_ctor_get(v_typeFn_4316_, 0);
lean_inc(v_declName_4322_);
lean_dec_ref_known(v_typeFn_4316_, 2);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(v_declName_4322_, v___y_4318_, v___y_4319_, v___y_4320_, v___y_4321_);
v___y_4323_ = _res.v0;
v___y_4324_ = _res.v1;
}
if (v___y_4324_ == 0)
{
if (lean_obj_tag(v___y_4323_) == 5)
{
lean_object* v_val_4325_; lean_object* v_numParams_4326_; lean_object* v_numIndices_4327_; lean_object* v___x_4328_; uint8_t v___x_4329_; 
v_val_4325_ = lean_ctor_get(v___y_4323_, 0);
lean_inc_ref(v_val_4325_);
lean_dec_ref_known(v___y_4323_, 1);
v_numParams_4326_ = lean_ctor_get(v_val_4325_, 1);
lean_inc(v_numParams_4326_);
v_numIndices_4327_ = lean_ctor_get(v_val_4325_, 2);
lean_inc(v_numIndices_4327_);
lean_dec_ref(v_val_4325_);
v___x_4328_ = lean_unsigned_to_nat(0u);
v___x_4329_ = lean_nat_dec_eq(v_numIndices_4327_, v___x_4328_);
lean_dec(v_numIndices_4327_);
if (v___x_4329_ == 0)
{
lean_object* v___x_4330_; uint8_t v___x_4331_; 
v___x_4330_ = lean_array_get_size(v_typeArgs_4317_);
v___x_4331_ = lean_nat_dec_le(v_numParams_4326_, v___x_4328_);
if (v___x_4331_ == 0)
{
v___y_4307_ = v_typeArgs_4317_;
v_lower_4308_ = v_numParams_4326_;
v_upper_4309_ = v___x_4330_;
goto v___jp_4306_;
}
else
{
lean_dec(v_numParams_4326_);
v___y_4307_ = v_typeArgs_4317_;
v_lower_4308_ = v___x_4328_;
v_upper_4309_ = v___x_4330_;
goto v___jp_4306_;
}
}
else
{
lean_object* v___x_4332_; uint8_t v_tag_4333_; 
lean_dec(v_numParams_4326_);
lean_dec_ref(v_typeArgs_4317_);
v___x_4332_ = ((lean_object*)(l_Lean_Meta_getCtorAppIndices_x3f___closed__0));
v_tag_4333_ = 0;
struct lean_results_1 _res = {v___x_4332_, v_tag_4333_};
return _res;
}
}
else
{
lean_object* v___x_4334_; uint8_t v_tag_4335_; 
lean_dec(v___y_4323_);
lean_dec_ref(v_typeArgs_4317_);
v___x_4334_ = lean_box(0);
v_tag_4335_ = 0;
struct lean_results_1 _res = {v___x_4334_, v_tag_4335_};
return _res;
}
}
else
{
uint8_t v_tag_4336_; 
lean_dec_ref(v_typeArgs_4317_);
v_tag_4336_ = 1;
struct lean_results_1 _res = {v___y_4323_, v_tag_4336_};
return _res;
}
}
else
{
lean_object* v___x_4337_; uint8_t v_tag_4338_; 
lean_dec_ref(v_typeArgs_4317_);
lean_dec_ref(v_typeFn_4316_);
v___x_4337_ = lean_box(0);
v_tag_4338_ = 0;
struct lean_results_1 _res = {v___x_4337_, v_tag_4338_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getCtorAppIndices_x3f___boxed(lean_object* v_ctorApp_4351_, lean_object* v_a_4352_, lean_object* v_a_4353_, lean_object* v_a_4354_, lean_object* v_a_4355_, lean_object* v_a_4356_){
_start:
{
lean_object* v_res_4357_; 
{
struct lean_results_1 _res = l_Lean_Meta_getCtorAppIndices_x3f(v_ctorApp_4351_, v_a_4352_, v_a_4353_, v_a_4354_, v_a_4355_);
v_res_4357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4357_, 0, _res.v0);
}
lean_dec(v_a_4355_);
lean_dec_ref(v_a_4354_);
lean_dec(v_a_4353_);
lean_dec_ref(v_a_4352_);
return v_res_4357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0(lean_object* v_inst_4358_, lean_object* v_R_4359_, lean_object* v_a_4360_, lean_object* v_b_4361_){
_start:
{
lean_object* v___x_4362_; 
v___x_4362_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(v_a_4360_, v_b_4361_);
return v___x_4362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0___boxed(lean_object* v_i_4363_, lean_object* v_body_4364_, lean_object* v_args2_4365_, lean_object* v_ctorVal_4366_, lean_object* v_args1_4367_, lean_object* v_k_4368_, lean_object* v_b_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_){
_start:
{
lean_object* v_res_4375_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0(v_i_4363_, v_body_4364_, v_args2_4365_, v_ctorVal_4366_, v_args1_4367_, v_k_4368_, v_b_4369_, v___y_4370_, v___y_4371_, v___y_4372_, v___y_4373_);
v_res_4375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4375_, 0, _res.v0);
}
lean_dec(v___y_4373_);
lean_dec_ref(v___y_4372_);
lean_dec(v___y_4371_);
lean_dec_ref(v___y_4370_);
lean_dec_ref(v_body_4364_);
lean_dec(v_i_4363_);
return v_res_4375_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0(lean_object* v_i_4376_, lean_object* v_body_4377_, lean_object* v_args2_4378_, lean_object* v_ctorVal_4379_, lean_object* v_args1_4380_, lean_object* v_k_4381_, lean_object* v_name_4382_, uint8_t v_bi_4383_, lean_object* v_type_4384_, uint8_t v_kind_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_){
_start:
{
lean_object* v___f_4391_; lean_object* v___y_4392_; uint8_t v___y_4393_; 
v___f_4391_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0___boxed), 12, 6);
lean_closure_set(v___f_4391_, 0, v_i_4376_);
lean_closure_set(v___f_4391_, 1, v_body_4377_);
lean_closure_set(v___f_4391_, 2, v_args2_4378_);
lean_closure_set(v___f_4391_, 3, v_ctorVal_4379_);
lean_closure_set(v___f_4391_, 4, v_args1_4380_);
lean_closure_set(v___f_4391_, 5, v_k_4381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_4382_, v_bi_4383_, v_type_4384_, v___f_4391_, v_kind_4385_, v___y_4386_, v___y_4387_, v___y_4388_, v___y_4389_);
v___y_4392_ = _res.v0;
v___y_4393_ = _res.v1;
}
if (v___y_4393_ == 0)
{
uint8_t v_tag_4394_; 
v_tag_4394_ = 0;
struct lean_results_1 _res = {v___y_4392_, v_tag_4394_};
return _res;
}
else
{
uint8_t v_tag_4395_; 
v_tag_4395_ = 1;
struct lean_results_1 _res = {v___y_4392_, v_tag_4395_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2(lean_object* v_ctorVal_4396_, lean_object* v_args1_4397_, lean_object* v_k_4398_, lean_object* v_i_4399_, lean_object* v_type_4400_, lean_object* v_args2_4401_, lean_object* v_a_4402_, lean_object* v_a_4403_, lean_object* v_a_4404_, lean_object* v_a_4405_){
_start:
{
lean_object* v___x_4407_; uint8_t v___x_4408_; 
v___x_4407_ = lean_array_get_size(v_args1_4397_);
v___x_4408_ = lean_nat_dec_lt(v_i_4399_, v___x_4407_);
if (v___x_4408_ == 0)
{
lean_object* v___x_4409_; 
lean_dec_ref(v_type_4400_);
lean_dec(v_i_4399_);
lean_dec_ref(v_args1_4397_);
lean_dec_ref(v_ctorVal_4396_);
lean_inc(v_a_4405_);
lean_inc_ref(v_a_4404_);
lean_inc(v_a_4403_);
lean_inc_ref(v_a_4402_);
v___x_4409_ = lean_apply_6(v_k_4398_, v_args2_4401_, v_a_4402_, v_a_4403_, v_a_4404_, v_a_4405_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4409_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4409_);
lean_dec_ref(v___x_4409_);
return _res;
}
else
{
lean_object* v___x_4410_; 
v___x_4410_ = lean_whnf(v_type_4400_, v_a_4402_, v_a_4403_, v_a_4404_, v_a_4405_);
if (lean_ptr_tag(v___x_4410_) == 0)
{
lean_object* v_a_4411_; 
v_a_4411_ = lean_ctor_get(v___x_4410_, 0);
lean_inc(v_a_4411_);
lean_dec_ref_known(v___x_4410_, 1);
if (lean_obj_tag(v_a_4411_) == 7)
{
lean_object* v_binderName_4412_; lean_object* v_binderType_4413_; lean_object* v_body_4414_; uint8_t v___x_4415_; uint8_t v___x_4416_; 
v_binderName_4412_ = lean_ctor_get(v_a_4411_, 0);
lean_inc(v_binderName_4412_);
v_binderType_4413_ = lean_ctor_get(v_a_4411_, 1);
lean_inc_ref(v_binderType_4413_);
v_body_4414_ = lean_ctor_get(v_a_4411_, 2);
lean_inc_ref(v_body_4414_);
lean_dec_ref_known(v_a_4411_, 3);
v___x_4415_ = 1;
v___x_4416_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0(v_i_4399_, v_body_4414_, v_args2_4401_, v_ctorVal_4396_, v_args1_4397_, v_k_4398_, v_binderName_4412_, v___x_4415_, v_binderType_4413_, v___x_4416_, v_a_4402_, v_a_4403_, v_a_4404_, v_a_4405_);
}
else
{
lean_object* v_toConstantVal_4419_; lean_object* v_name_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; 
lean_dec(v_a_4411_);
lean_dec_ref(v_args2_4401_);
lean_dec(v_i_4399_);
lean_dec_ref(v_k_4398_);
lean_dec_ref(v_args1_4397_);
v_toConstantVal_4419_ = lean_ctor_get(v_ctorVal_4396_, 0);
lean_inc_ref(v_toConstantVal_4419_);
lean_dec_ref(v_ctorVal_4396_);
v_name_4420_ = lean_ctor_get(v_toConstantVal_4419_, 0);
lean_inc(v_name_4420_);
lean_dec_ref(v_toConstantVal_4419_);
v___x_4421_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1);
v___x_4422_ = l_Lean_MessageData_ofName(v_name_4420_);
v___x_4423_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4423_, 0, v___x_4421_);
lean_ctor_set(v___x_4423_, 1, v___x_4422_);
v___x_4424_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_4425_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4425_, 0, v___x_4423_);
lean_ctor_set(v___x_4425_, 1, v___x_4424_);
return l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_4425_, v_a_4402_, v_a_4403_, v_a_4404_, v_a_4405_);
}
}
else
{
lean_object* v_a_4428_; uint8_t v_tag_4429_; 
lean_dec_ref(v_args2_4401_);
lean_dec(v_i_4399_);
lean_dec_ref(v_k_4398_);
lean_dec_ref(v_args1_4397_);
lean_dec_ref(v_ctorVal_4396_);
v_a_4428_ = lean_ctor_get(v___x_4410_, 0);
lean_inc(v_a_4428_);
lean_dec_ref_known(v___x_4410_, 1);
v_tag_4429_ = 1;
struct lean_results_1 _res = {v_a_4428_, v_tag_4429_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0(lean_object* v_i_4430_, lean_object* v_body_4431_, lean_object* v_args2_4432_, lean_object* v_ctorVal_4433_, lean_object* v_args1_4434_, lean_object* v_k_4435_, lean_object* v_b_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_){
_start:
{
lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; 
v___x_4442_ = lean_unsigned_to_nat(1u);
v___x_4443_ = lean_nat_add(v_i_4430_, v___x_4442_);
v___x_4444_ = lean_expr_instantiate1(v_body_4431_, v_b_4436_);
v___x_4445_ = lean_array_push(v_args2_4432_, v_b_4436_);
return l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2(v_ctorVal_4433_, v_args1_4434_, v_k_4435_, v___x_4443_, v___x_4444_, v___x_4445_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___boxed(lean_object* v_i_4448_, lean_object* v_body_4449_, lean_object* v_args2_4450_, lean_object* v_ctorVal_4451_, lean_object* v_args1_4452_, lean_object* v_k_4453_, lean_object* v_name_4454_, lean_object* v_bi_4455_, lean_object* v_type_4456_, lean_object* v_kind_4457_, lean_object* v___y_4458_, lean_object* v___y_4459_, lean_object* v___y_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_){
_start:
{
uint8_t v_bi_boxed_4463_; uint8_t v_kind_boxed_4464_; lean_object* v_res_4465_; 
v_bi_boxed_4463_ = lean_unbox(v_bi_4455_);
v_kind_boxed_4464_ = lean_unbox(v_kind_4457_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0(v_i_4448_, v_body_4449_, v_args2_4450_, v_ctorVal_4451_, v_args1_4452_, v_k_4453_, v_name_4454_, v_bi_boxed_4463_, v_type_4456_, v_kind_boxed_4464_, v___y_4458_, v___y_4459_, v___y_4460_, v___y_4461_);
v_res_4465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4465_, 0, _res.v0);
}
lean_dec(v___y_4461_);
lean_dec_ref(v___y_4460_);
lean_dec(v___y_4459_);
lean_dec_ref(v___y_4458_);
return v_res_4465_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2___boxed(lean_object* v_ctorVal_4466_, lean_object* v_args1_4467_, lean_object* v_k_4468_, lean_object* v_i_4469_, lean_object* v_type_4470_, lean_object* v_args2_4471_, lean_object* v_a_4472_, lean_object* v_a_4473_, lean_object* v_a_4474_, lean_object* v_a_4475_, lean_object* v_a_4476_){
_start:
{
lean_object* v_res_4477_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2(v_ctorVal_4466_, v_args1_4467_, v_k_4468_, v_i_4469_, v_type_4470_, v_args2_4471_, v_a_4472_, v_a_4473_, v_a_4474_, v_a_4475_);
v_res_4477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4477_, 0, _res.v0);
}
lean_dec(v_a_4475_);
lean_dec_ref(v_a_4474_);
lean_dec(v_a_4473_);
lean_dec_ref(v_a_4472_);
return v_res_4477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0(lean_object* v___x_4478_, lean_object* v_numParams_4479_, lean_object* v_name_4480_, lean_object* v_us_4481_, lean_object* v_args1_4482_, lean_object* v___x_4483_, lean_object* v_args2_4484_, lean_object* v___y_4485_, lean_object* v___y_4486_, lean_object* v___y_4487_, lean_object* v___y_4488_){
_start:
{
lean_object* v___x_4490_; lean_object* v___x_4491_; lean_object* v___x_4492_; lean_object* v___x_4493_; lean_object* v___y_4494_; uint8_t v___y_4495_; 
lean_inc_ref(v_args2_4484_);
v___x_4490_ = l_Array_toSubarray___redArg(v_args2_4484_, v___x_4478_, v_numParams_4479_);
lean_inc(v_us_4481_);
v___x_4491_ = l_Lean_mkConst(v_name_4480_, v_us_4481_);
lean_inc_ref(v___x_4491_);
v___x_4492_ = l_Lean_mkAppN(v___x_4491_, v_args1_4482_);
v___x_4493_ = l_Lean_mkAppN(v___x_4491_, v_args2_4484_);
lean_inc_ref(v___x_4493_);
lean_inc_ref(v___x_4492_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqHEq(v___x_4492_, v___x_4493_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_);
v___y_4494_ = _res.v0;
v___y_4495_ = _res.v1;
}
if (v___y_4495_ == 0)
{
uint8_t v___x_4496_; lean_object* v___y_4497_; uint8_t v___y_4498_; 
v___x_4496_ = 1;
lean_inc_ref(v_args2_4484_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v_args1_4482_, v_args2_4484_, v___x_4496_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_);
v___y_4497_ = _res.v0;
v___y_4498_ = _res.v1;
}
if (v___y_4498_ == 0)
{
lean_object* v___x_4499_; 
v___x_4499_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f(v___y_4497_);
if (lean_obj_tag(v___x_4499_) == 1)
{
lean_object* v_val_4500_; lean_object* v___y_4501_; uint8_t v___y_4502_; 
v_val_4500_ = lean_ctor_get(v___x_4499_, 0);
lean_inc(v_val_4500_);
lean_dec_ref_known(v___x_4499_, 1);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___y_4494_, v_val_4500_, v___y_4487_, v___y_4488_);
v___y_4501_ = _res.v0;
v___y_4502_ = _res.v1;
}
if (v___y_4502_ == 0)
{
lean_object* v___y_4503_; uint8_t v___y_4504_; 
{
struct lean_results_1 _res = l_Lean_Meta_getCtorAppIndices_x3f(v___x_4492_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_);
v___y_4503_ = _res.v0;
v___y_4504_ = _res.v1;
}
if (v___y_4504_ == 0)
{
if (lean_obj_tag(v___y_4503_) == 1)
{
lean_object* v_val_4505_; lean_object* v___y_4506_; uint8_t v___y_4507_; 
v_val_4505_ = lean_ctor_get(v___y_4503_, 0);
lean_inc(v_val_4505_);
lean_dec_ref_known(v___y_4503_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getCtorAppIndices_x3f(v___x_4493_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_);
v___y_4506_ = _res.v0;
v___y_4507_ = _res.v1;
}
if (v___y_4507_ == 0)
{
if (lean_obj_tag(v___y_4506_) == 1)
{
lean_object* v_val_4508_; lean_object* v___x_4510_; uint8_t v_isShared_4511_; uint8_t v_isSharedCheck_4536_; 
v_val_4508_ = lean_ctor_get(v___y_4506_, 0);
v_isSharedCheck_4536_ = !lean_is_exclusive(v___y_4506_);
if (v_isSharedCheck_4536_ == 0)
{
v___x_4510_ = v___y_4506_;
v_isShared_4511_ = v_isSharedCheck_4536_;
goto v_resetjp_4509_;
}
else
{
lean_inc(v_val_4508_);
lean_dec(v___y_4506_);
v___x_4510_ = lean_box(0);
v_isShared_4511_ = v_isSharedCheck_4536_;
goto v_resetjp_4509_;
}
v_resetjp_4509_:
{
lean_object* v___x_4512_; lean_object* v___x_4513_; lean_object* v___x_4514_; lean_object* v___x_4515_; uint8_t v___x_4516_; lean_object* v___y_4517_; uint8_t v___y_4518_; 
v___x_4512_ = l_Subarray_copy___redArg(v___x_4483_);
v___x_4513_ = l_Array_append___redArg(v___x_4512_, v_val_4505_);
v___x_4514_ = l_Subarray_copy___redArg(v___x_4490_);
v___x_4515_ = l_Array_append___redArg(v___x_4514_, v_val_4508_);
lean_dec(v_val_4508_);
v___x_4516_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v___x_4513_, v___x_4515_, v___x_4516_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_);
v___y_4517_ = _res.v0;
v___y_4518_ = _res.v1;
}
lean_dec_ref(v___x_4513_);
if (v___y_4518_ == 0)
{
lean_object* v___y_4519_; uint8_t v___y_4520_; 
{
struct lean_results_1 _res = l_Lean_mkArrowN(v___y_4517_, v___y_4501_, v___y_4487_, v___y_4488_);
v___y_4519_ = _res.v0;
v___y_4520_ = _res.v1;
}
lean_dec(v___y_4517_);
if (v___y_4520_ == 0)
{
uint8_t v___x_4521_; lean_object* v___y_4522_; uint8_t v___y_4523_; 
v___x_4521_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_args2_4484_, v___y_4519_, v___x_4516_, v___x_4496_, v___x_4496_, v___x_4521_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_);
v___y_4522_ = _res.v0;
v___y_4523_ = _res.v1;
}
lean_dec_ref(v_args2_4484_);
if (v___y_4523_ == 0)
{
lean_object* v___y_4524_; uint8_t v___y_4525_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_args1_4482_, v___y_4522_, v___x_4516_, v___x_4496_, v___x_4496_, v___x_4521_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_);
v___y_4524_ = _res.v0;
v___y_4525_ = _res.v1;
}
if (v___y_4525_ == 0)
{
lean_object* v___x_4526_; lean_object* v___x_4527_; lean_object* v___x_4529_; 
v___x_4526_ = lean_array_get_size(v_val_4505_);
lean_dec(v_val_4505_);
v___x_4527_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4527_, 0, v___y_4524_);
lean_ctor_set(v___x_4527_, 1, v_us_4481_);
lean_ctor_set(v___x_4527_, 2, v___x_4526_);
if (v_isShared_4511_ == 0)
{
lean_ctor_set(v___x_4510_, 0, v___x_4527_);
v___x_4529_ = v___x_4510_;
goto v_reusejp_4528_;
}
else
{
lean_object* v_reuseFailAlloc_4531_; 
v_reuseFailAlloc_4531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4531_, 0, v___x_4527_);
v___x_4529_ = v_reuseFailAlloc_4531_;
goto v_reusejp_4528_;
}
v_reusejp_4528_:
{
uint8_t v_tag_4530_; 
v_tag_4530_ = 0;
struct lean_results_1 _res = {v___x_4529_, v_tag_4530_};
return _res;
}
}
else
{
uint8_t v_tag_4532_; 
lean_del_object(v___x_4510_);
lean_dec(v_val_4505_);
lean_dec(v_us_4481_);
v_tag_4532_ = 1;
struct lean_results_1 _res = {v___y_4524_, v_tag_4532_};
return _res;
}
}
else
{
uint8_t v_tag_4533_; 
lean_del_object(v___x_4510_);
lean_dec(v_val_4505_);
lean_dec(v_us_4481_);
v_tag_4533_ = 1;
struct lean_results_1 _res = {v___y_4522_, v_tag_4533_};
return _res;
}
}
else
{
uint8_t v_tag_4534_; 
lean_del_object(v___x_4510_);
lean_dec(v_val_4505_);
lean_dec_ref(v_args2_4484_);
lean_dec(v_us_4481_);
v_tag_4534_ = 1;
struct lean_results_1 _res = {v___y_4519_, v_tag_4534_};
return _res;
}
}
else
{
uint8_t v_tag_4535_; 
lean_del_object(v___x_4510_);
lean_dec(v_val_4505_);
lean_dec(v___y_4501_);
lean_dec_ref(v_args2_4484_);
lean_dec(v_us_4481_);
v_tag_4535_ = 1;
struct lean_results_1 _res = {v___y_4517_, v_tag_4535_};
return _res;
}
}
}
else
{
lean_object* v___x_4537_; uint8_t v_tag_4538_; 
lean_dec(v___y_4506_);
lean_dec(v_val_4505_);
lean_dec(v___y_4501_);
lean_dec_ref(v___x_4490_);
lean_dec_ref(v_args2_4484_);
lean_dec_ref(v___x_4483_);
lean_dec(v_us_4481_);
v___x_4537_ = lean_box(0);
v_tag_4538_ = 0;
struct lean_results_1 _res = {v___x_4537_, v_tag_4538_};
return _res;
}
}
else
{
uint8_t v_tag_4539_; 
lean_dec(v_val_4505_);
lean_dec(v___y_4501_);
lean_dec_ref(v___x_4490_);
lean_dec_ref(v_args2_4484_);
lean_dec_ref(v___x_4483_);
lean_dec(v_us_4481_);
v_tag_4539_ = 1;
struct lean_results_1 _res = {v___y_4506_, v_tag_4539_};
return _res;
}
}
else
{
lean_object* v___x_4540_; uint8_t v_tag_4541_; 
lean_dec(v___y_4503_);
lean_dec(v___y_4501_);
lean_dec_ref(v___x_4493_);
lean_dec_ref(v___x_4490_);
lean_dec_ref(v_args2_4484_);
lean_dec_ref(v___x_4483_);
lean_dec(v_us_4481_);
v___x_4540_ = lean_box(0);
v_tag_4541_ = 0;
struct lean_results_1 _res = {v___x_4540_, v_tag_4541_};
return _res;
}
}
else
{
uint8_t v_tag_4542_; 
lean_dec(v___y_4501_);
lean_dec_ref(v___x_4493_);
lean_dec_ref(v___x_4490_);
lean_dec_ref(v_args2_4484_);
lean_dec_ref(v___x_4483_);
lean_dec(v_us_4481_);
v_tag_4542_ = 1;
struct lean_results_1 _res = {v___y_4503_, v_tag_4542_};
return _res;
}
}
else
{
uint8_t v_tag_4543_; 
lean_dec_ref(v___x_4493_);
lean_dec_ref(v___x_4492_);
lean_dec_ref(v___x_4490_);
lean_dec_ref(v_args2_4484_);
lean_dec_ref(v___x_4483_);
lean_dec(v_us_4481_);
v_tag_4543_ = 1;
struct lean_results_1 _res = {v___y_4501_, v_tag_4543_};
return _res;
}
}
else
{
lean_object* v___x_4544_; uint8_t v_tag_4545_; 
lean_dec(v___x_4499_);
lean_dec(v___y_4494_);
lean_dec_ref(v___x_4493_);
lean_dec_ref(v___x_4492_);
lean_dec_ref(v___x_4490_);
lean_dec_ref(v_args2_4484_);
lean_dec_ref(v___x_4483_);
lean_dec(v_us_4481_);
v___x_4544_ = lean_box(0);
v_tag_4545_ = 0;
struct lean_results_1 _res = {v___x_4544_, v_tag_4545_};
return _res;
}
}
else
{
uint8_t v_tag_4546_; 
lean_dec(v___y_4494_);
lean_dec_ref(v___x_4493_);
lean_dec_ref(v___x_4492_);
lean_dec_ref(v___x_4490_);
lean_dec_ref(v_args2_4484_);
lean_dec_ref(v___x_4483_);
lean_dec(v_us_4481_);
v_tag_4546_ = 1;
struct lean_results_1 _res = {v___y_4497_, v_tag_4546_};
return _res;
}
}
else
{
uint8_t v_tag_4547_; 
lean_dec_ref(v___x_4493_);
lean_dec_ref(v___x_4492_);
lean_dec_ref(v___x_4490_);
lean_dec_ref(v_args2_4484_);
lean_dec_ref(v___x_4483_);
lean_dec(v_us_4481_);
v_tag_4547_ = 1;
struct lean_results_1 _res = {v___y_4494_, v_tag_4547_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0___boxed(lean_object* v___x_4548_, lean_object* v_numParams_4549_, lean_object* v_name_4550_, lean_object* v_us_4551_, lean_object* v_args1_4552_, lean_object* v___x_4553_, lean_object* v_args2_4554_, lean_object* v___y_4555_, lean_object* v___y_4556_, lean_object* v___y_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_){
_start:
{
lean_object* v_res_4560_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0(v___x_4548_, v_numParams_4549_, v_name_4550_, v_us_4551_, v_args1_4552_, v___x_4553_, v_args2_4554_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_);
v_res_4560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4560_, 0, _res.v0);
}
lean_dec(v___y_4558_);
lean_dec_ref(v___y_4557_);
lean_dec(v___y_4556_);
lean_dec_ref(v___y_4555_);
lean_dec_ref(v_args1_4552_);
return v_res_4560_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1(lean_object* v_numParams_4561_, lean_object* v_name_4562_, lean_object* v_us_4563_, lean_object* v_ctorVal_4564_, lean_object* v_a_4565_, lean_object* v_args1_4566_, lean_object* v_x_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_){
_start:
{
lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___f_4575_; lean_object* v___x_4576_; lean_object* v___x_4577_; 
v___x_4573_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_4561_);
lean_inc_ref_n(v_args1_4566_, 3);
v___x_4574_ = l_Array_toSubarray___redArg(v_args1_4566_, v___x_4573_, v_numParams_4561_);
v___f_4575_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0___boxed), 12, 6);
lean_closure_set(v___f_4575_, 0, v___x_4573_);
lean_closure_set(v___f_4575_, 1, v_numParams_4561_);
lean_closure_set(v___f_4575_, 2, v_name_4562_);
lean_closure_set(v___f_4575_, 3, v_us_4563_);
lean_closure_set(v___f_4575_, 4, v_args1_4566_);
lean_closure_set(v___f_4575_, 5, v___x_4574_);
v___x_4576_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_4577_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2___boxed), 11, 6);
lean_closure_set(v___x_4577_, 0, v_ctorVal_4564_);
lean_closure_set(v___x_4577_, 1, v_args1_4566_);
lean_closure_set(v___x_4577_, 2, v___f_4575_);
lean_closure_set(v___x_4577_, 3, v___x_4573_);
lean_closure_set(v___x_4577_, 4, v_a_4565_);
lean_closure_set(v___x_4577_, 5, v___x_4576_);
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_args1_4566_, v___x_4577_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1___boxed(lean_object* v_numParams_4580_, lean_object* v_name_4581_, lean_object* v_us_4582_, lean_object* v_ctorVal_4583_, lean_object* v_a_4584_, lean_object* v_args1_4585_, lean_object* v_x_4586_, lean_object* v___y_4587_, lean_object* v___y_4588_, lean_object* v___y_4589_, lean_object* v___y_4590_, lean_object* v___y_4591_){
_start:
{
lean_object* v_res_4592_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1(v_numParams_4580_, v_name_4581_, v_us_4582_, v_ctorVal_4583_, v_a_4584_, v_args1_4585_, v_x_4586_, v___y_4587_, v___y_4588_, v___y_4589_, v___y_4590_);
v_res_4592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4592_, 0, _res.v0);
}
lean_dec(v___y_4590_);
lean_dec_ref(v___y_4589_);
lean_dec(v___y_4588_);
lean_dec_ref(v___y_4587_);
lean_dec_ref(v_x_4586_);
return v_res_4592_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f(lean_object* v_ctorVal_4593_, lean_object* v_a_4594_, lean_object* v_a_4595_, lean_object* v_a_4596_, lean_object* v_a_4597_){
_start:
{
lean_object* v_toConstantVal_4599_; lean_object* v_numParams_4600_; lean_object* v_name_4601_; lean_object* v_levelParams_4602_; lean_object* v_type_4603_; lean_object* v___x_4604_; lean_object* v_us_4605_; lean_object* v___y_4606_; uint8_t v___y_4607_; 
v_toConstantVal_4599_ = lean_ctor_get(v_ctorVal_4593_, 0);
v_numParams_4600_ = lean_ctor_get(v_ctorVal_4593_, 3);
lean_inc(v_numParams_4600_);
v_name_4601_ = lean_ctor_get(v_toConstantVal_4599_, 0);
lean_inc(v_name_4601_);
v_levelParams_4602_ = lean_ctor_get(v_toConstantVal_4599_, 1);
v_type_4603_ = lean_ctor_get(v_toConstantVal_4599_, 2);
v___x_4604_ = lean_box(0);
lean_inc(v_levelParams_4602_);
v_us_4605_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_4602_, v___x_4604_);
lean_inc_ref(v_type_4603_);
{
struct lean_results_1 _res = l_Lean_Meta_elimOptParam(v_type_4603_, v_a_4596_, v_a_4597_);
v___y_4606_ = _res.v0;
v___y_4607_ = _res.v1;
}
if (v___y_4607_ == 0)
{
lean_object* v___f_4608_; uint8_t v___x_4609_; 
lean_inc(v___y_4606_);
v___f_4608_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1___boxed), 12, 5);
lean_closure_set(v___f_4608_, 0, v_numParams_4600_);
lean_closure_set(v___f_4608_, 1, v_name_4601_);
lean_closure_set(v___f_4608_, 2, v_us_4605_);
lean_closure_set(v___f_4608_, 3, v_ctorVal_4593_);
lean_closure_set(v___f_4608_, 4, v___y_4606_);
v___x_4609_ = 0;
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v___y_4606_, v___f_4608_, v___x_4609_, v_a_4594_, v_a_4595_, v_a_4596_, v_a_4597_);
}
else
{
uint8_t v_tag_4612_; 
lean_dec(v_us_4605_);
lean_dec(v_name_4601_);
lean_dec(v_numParams_4600_);
lean_dec_ref(v_ctorVal_4593_);
v_tag_4612_ = 1;
struct lean_results_1 _res = {v___y_4606_, v_tag_4612_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___boxed(lean_object* v_ctorVal_4613_, lean_object* v_a_4614_, lean_object* v_a_4615_, lean_object* v_a_4616_, lean_object* v_a_4617_, lean_object* v_a_4618_){
_start:
{
lean_object* v_res_4619_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f(v_ctorVal_4613_, v_a_4614_, v_a_4615_, v_a_4616_, v_a_4617_);
v_res_4619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4619_, 0, _res.v0);
}
lean_dec(v_a_4617_);
lean_dec_ref(v_a_4616_);
lean_dec(v_a_4615_);
lean_dec_ref(v_a_4614_);
return v_res_4619_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1(void){
_start:
{
lean_object* v___x_4621_; lean_object* v___x_4622_; 
v___x_4621_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__0));
v___x_4622_ = l_Lean_stringToMessageData(v___x_4621_);
return v___x_4622_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(lean_object* v_ctorVal_4623_, lean_object* v_a_4624_, lean_object* v_a_4625_, lean_object* v_a_4626_, lean_object* v_a_4627_){
_start:
{
lean_object* v_toConstantVal_4629_; lean_object* v_name_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___x_4634_; lean_object* v___x_4635_; 
v_toConstantVal_4629_ = lean_ctor_get(v_ctorVal_4623_, 0);
lean_inc_ref(v_toConstantVal_4629_);
lean_dec_ref(v_ctorVal_4623_);
v_name_4630_ = lean_ctor_get(v_toConstantVal_4629_, 0);
lean_inc(v_name_4630_);
lean_dec_ref(v_toConstantVal_4629_);
v___x_4631_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1);
v___x_4632_ = l_Lean_MessageData_ofName(v_name_4630_);
v___x_4633_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4633_, 0, v___x_4631_);
lean_ctor_set(v___x_4633_, 1, v___x_4632_);
v___x_4634_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_4635_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4635_, 0, v___x_4633_);
lean_ctor_set(v___x_4635_, 1, v___x_4634_);
return l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_4635_, v_a_4624_, v_a_4625_, v_a_4626_, v_a_4627_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___boxed(lean_object* v_ctorVal_4638_, lean_object* v_a_4639_, lean_object* v_a_4640_, lean_object* v_a_4641_, lean_object* v_a_4642_, lean_object* v_a_4643_){
_start:
{
lean_object* v_res_4644_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_4638_, v_a_4639_, v_a_4640_, v_a_4641_, v_a_4642_);
v_res_4644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4644_, 0, _res.v0);
}
lean_dec(v_a_4642_);
lean_dec_ref(v_a_4641_);
lean_dec(v_a_4640_);
lean_dec_ref(v_a_4639_);
return v_res_4644_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj(lean_object* v_00_u03b1_4645_, lean_object* v_ctorVal_4646_, lean_object* v_a_4647_, lean_object* v_a_4648_, lean_object* v_a_4649_, lean_object* v_a_4650_){
_start:
{
return l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_4646_, v_a_4647_, v_a_4648_, v_a_4649_, v_a_4650_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___boxed(lean_object* v_00_u03b1_4654_, lean_object* v_ctorVal_4655_, lean_object* v_a_4656_, lean_object* v_a_4657_, lean_object* v_a_4658_, lean_object* v_a_4659_, lean_object* v_a_4660_){
_start:
{
lean_object* v_res_4661_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj(v_00_u03b1_4654_, v_ctorVal_4655_, v_a_4656_, v_a_4657_, v_a_4658_, v_a_4659_);
v_res_4661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4661_, 0, _res.v0);
}
lean_dec(v_a_4659_);
lean_dec_ref(v_a_4658_);
lean_dec(v_a_4657_);
lean_dec_ref(v_a_4656_);
return v_res_4661_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(lean_object* v_type_4662_, lean_object* v_k_4663_, uint8_t v_cleanupAnnotations_4664_, uint8_t v_whnfType_4665_, lean_object* v___y_4666_, lean_object* v___y_4667_, lean_object* v___y_4668_, lean_object* v___y_4669_){
_start:
{
lean_object* v___f_4671_; lean_object* v___y_4672_; uint8_t v___y_4673_; 
v___f_4671_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_4671_, 0, v_k_4663_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_4662_, v___f_4671_, v_cleanupAnnotations_4664_, v_whnfType_4665_, v___y_4666_, v___y_4667_, v___y_4668_, v___y_4669_);
v___y_4672_ = _res.v0;
v___y_4673_ = _res.v1;
}
if (v___y_4673_ == 0)
{
uint8_t v_tag_4674_; 
v_tag_4674_ = 0;
struct lean_results_1 _res = {v___y_4672_, v_tag_4674_};
return _res;
}
else
{
uint8_t v_tag_4675_; 
v_tag_4675_ = 1;
struct lean_results_1 _res = {v___y_4672_, v_tag_4675_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg___boxed(lean_object* v_type_4676_, lean_object* v_k_4677_, lean_object* v_cleanupAnnotations_4678_, lean_object* v_whnfType_4679_, lean_object* v___y_4680_, lean_object* v___y_4681_, lean_object* v___y_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4685_; uint8_t v_whnfType_boxed_4686_; lean_object* v_res_4687_; 
v_cleanupAnnotations_boxed_4685_ = lean_unbox(v_cleanupAnnotations_4678_);
v_whnfType_boxed_4686_ = lean_unbox(v_whnfType_4679_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(v_type_4676_, v_k_4677_, v_cleanupAnnotations_boxed_4685_, v_whnfType_boxed_4686_, v___y_4680_, v___y_4681_, v___y_4682_, v___y_4683_);
v_res_4687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4687_, 0, _res.v0);
}
lean_dec(v___y_4683_);
lean_dec_ref(v___y_4682_);
lean_dec(v___y_4681_);
lean_dec_ref(v___y_4680_);
return v_res_4687_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1(lean_object* v_00_u03b1_4688_, lean_object* v_type_4689_, lean_object* v_k_4690_, uint8_t v_cleanupAnnotations_4691_, uint8_t v_whnfType_4692_, lean_object* v___y_4693_, lean_object* v___y_4694_, lean_object* v___y_4695_, lean_object* v___y_4696_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(v_type_4689_, v_k_4690_, v_cleanupAnnotations_4691_, v_whnfType_4692_, v___y_4693_, v___y_4694_, v___y_4695_, v___y_4696_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___boxed(lean_object* v_00_u03b1_4700_, lean_object* v_type_4701_, lean_object* v_k_4702_, lean_object* v_cleanupAnnotations_4703_, lean_object* v_whnfType_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_, lean_object* v___y_4709_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4710_; uint8_t v_whnfType_boxed_4711_; lean_object* v_res_4712_; 
v_cleanupAnnotations_boxed_4710_ = lean_unbox(v_cleanupAnnotations_4703_);
v_whnfType_boxed_4711_ = lean_unbox(v_whnfType_4704_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1(v_00_u03b1_4700_, v_type_4701_, v_k_4702_, v_cleanupAnnotations_boxed_4710_, v_whnfType_boxed_4711_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
v_res_4712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4712_, 0, _res.v0);
}
lean_dec(v___y_4708_);
lean_dec_ref(v___y_4707_);
lean_dec(v___y_4706_);
lean_dec_ref(v___y_4705_);
return v_res_4712_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0(lean_object* v_ctorVal_4713_, size_t v_sz_4714_, size_t v_i_4715_, lean_object* v_bs_4716_, lean_object* v___y_4717_, lean_object* v___y_4718_, lean_object* v___y_4719_, lean_object* v___y_4720_){
_start:
{
uint8_t v___x_4722_; 
v___x_4722_ = lean_usize_dec_lt(v_i_4715_, v_sz_4714_);
if (v___x_4722_ == 0)
{
uint8_t v_tag_4723_; 
lean_dec_ref(v_ctorVal_4713_);
v_tag_4723_ = 0;
struct lean_results_1 _res = {v_bs_4716_, v_tag_4723_};
return _res;
}
else
{
lean_object* v_v_4724_; lean_object* v___x_4725_; lean_object* v_bs_x27_4726_; lean_object* v_a_4728_; lean_object* v___y_4735_; lean_object* v_lhs_4740_; lean_object* v_rhs_4741_; lean_object* v___x_4743_; 
v_v_4724_ = lean_array_uget(v_bs_4716_, v_i_4715_);
v___x_4725_ = lean_unsigned_to_nat(0u);
v_bs_x27_4726_ = lean_array_uset(v_bs_4716_, v_i_4715_, v___x_4725_);
v___x_4743_ = lean_infer_type(v_v_4724_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_);
if (lean_ptr_tag(v___x_4743_) == 0)
{
lean_object* v_a_4744_; lean_object* v___y_4745_; uint8_t v___y_4746_; 
v_a_4744_ = lean_ctor_get(v___x_4743_, 0);
lean_inc(v_a_4744_);
lean_dec_ref_known(v___x_4743_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_a_4744_, v___y_4718_);
v___y_4745_ = _res.v0;
v___y_4746_ = _res.v1;
}
if (v___y_4746_ == 0)
{
lean_object* v___x_4747_; uint8_t v___x_4748_; 
v___x_4747_ = l_Lean_Expr_cleanupAnnotations(v___y_4745_);
lean_dec(v___y_4745_);
v___x_4748_ = l_Lean_Expr_isApp(v___x_4747_);
if (v___x_4748_ == 0)
{
lean_object* v___x_4749_; 
lean_dec_ref(v___x_4747_);
lean_inc_ref(v_ctorVal_4713_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_4713_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_);
v___x_4749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4749_, 0, _res.v0);
}
v___y_4735_ = v___x_4749_;
goto v___jp_4734_;
}
else
{
lean_object* v___x_4750_; uint8_t v___x_4751_; 
v___x_4750_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4747_);
v___x_4751_ = l_Lean_Expr_isApp(v___x_4750_);
if (v___x_4751_ == 0)
{
lean_object* v___x_4752_; 
lean_dec_ref(v___x_4750_);
lean_dec_ref(v___x_4747_);
lean_inc_ref(v_ctorVal_4713_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_4713_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_);
v___x_4752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4752_, 0, _res.v0);
}
v___y_4735_ = v___x_4752_;
goto v___jp_4734_;
}
else
{
lean_object* v___x_4753_; uint8_t v___x_4754_; 
v___x_4753_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4750_);
v___x_4754_ = l_Lean_Expr_isApp(v___x_4753_);
if (v___x_4754_ == 0)
{
lean_object* v___x_4755_; 
lean_dec_ref(v___x_4753_);
lean_dec_ref(v___x_4750_);
lean_dec_ref(v___x_4747_);
lean_inc_ref(v_ctorVal_4713_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_4713_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_);
v___x_4755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4755_, 0, _res.v0);
}
v___y_4735_ = v___x_4755_;
goto v___jp_4734_;
}
else
{
lean_object* v_arg_4756_; lean_object* v___x_4757_; lean_object* v___x_4758_; uint8_t v___x_4759_; 
v_arg_4756_ = lean_ctor_get(v___x_4747_, 1);
lean_inc_ref(v_arg_4756_);
lean_dec_ref(v___x_4747_);
v___x_4757_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4753_);
v___x_4758_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__1));
v___x_4759_ = l_Lean_Expr_isConstOf(v___x_4757_, v___x_4758_);
if (v___x_4759_ == 0)
{
uint8_t v___x_4760_; 
lean_dec_ref(v___x_4750_);
v___x_4760_ = l_Lean_Expr_isApp(v___x_4757_);
if (v___x_4760_ == 0)
{
lean_object* v___x_4761_; 
lean_dec_ref(v___x_4757_);
lean_dec_ref(v_arg_4756_);
lean_dec_ref(v___x_4753_);
lean_inc_ref(v_ctorVal_4713_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_4713_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_);
v___x_4761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4761_, 0, _res.v0);
}
v___y_4735_ = v___x_4761_;
goto v___jp_4734_;
}
else
{
lean_object* v___x_4762_; lean_object* v___x_4763_; uint8_t v___x_4764_; 
v___x_4762_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4757_);
lean_dec_ref(v___x_4757_);
v___x_4763_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__3));
v___x_4764_ = l_Lean_Expr_isConstOf(v___x_4762_, v___x_4763_);
lean_dec_ref(v___x_4762_);
if (v___x_4764_ == 0)
{
lean_object* v___x_4765_; 
lean_dec_ref(v_arg_4756_);
lean_dec_ref(v___x_4753_);
lean_inc_ref(v_ctorVal_4713_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_4713_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_);
v___x_4765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4765_, 0, _res.v0);
}
v___y_4735_ = v___x_4765_;
goto v___jp_4734_;
}
else
{
lean_object* v_arg_4766_; 
v_arg_4766_ = lean_ctor_get(v___x_4753_, 1);
lean_inc_ref(v_arg_4766_);
lean_dec_ref(v___x_4753_);
v_lhs_4740_ = v_arg_4766_;
v_rhs_4741_ = v_arg_4756_;
goto v___jp_4739_;
}
}
}
else
{
lean_object* v_arg_4767_; 
lean_dec_ref(v___x_4757_);
lean_dec_ref(v___x_4753_);
v_arg_4767_ = lean_ctor_get(v___x_4750_, 1);
lean_inc_ref(v_arg_4767_);
lean_dec_ref(v___x_4750_);
v_lhs_4740_ = v_arg_4767_;
v_rhs_4741_ = v_arg_4756_;
goto v___jp_4739_;
}
}
}
}
}
else
{
uint8_t v_tag_4768_; 
lean_dec_ref(v_bs_x27_4726_);
lean_dec_ref(v_ctorVal_4713_);
v_tag_4768_ = 1;
struct lean_results_1 _res = {v___y_4745_, v_tag_4768_};
return _res;
}
}
else
{
lean_object* v_a_4769_; uint8_t v_tag_4770_; 
lean_dec_ref(v_bs_x27_4726_);
lean_dec_ref(v_ctorVal_4713_);
v_a_4769_ = lean_ctor_get(v___x_4743_, 0);
lean_inc(v_a_4769_);
lean_dec_ref_known(v___x_4743_, 1);
v_tag_4770_ = 1;
struct lean_results_1 _res = {v_a_4769_, v_tag_4770_};
return _res;
}
v___jp_4727_:
{
size_t v___x_4729_; size_t v___x_4730_; lean_object* v___x_4731_; 
v___x_4729_ = ((size_t)1ULL);
v___x_4730_ = lean_usize_add(v_i_4715_, v___x_4729_);
v___x_4731_ = lean_array_uset(v_bs_x27_4726_, v_i_4715_, v_a_4728_);
v_i_4715_ = v___x_4730_;
v_bs_4716_ = v___x_4731_;
goto _start;
}
v___jp_4734_:
{
if (lean_ptr_tag(v___y_4735_) == 0)
{
lean_object* v_a_4736_; 
v_a_4736_ = lean_ctor_get(v___y_4735_, 0);
lean_inc(v_a_4736_);
lean_dec_ref_known(v___y_4735_, 1);
v_a_4728_ = v_a_4736_;
goto v___jp_4727_;
}
else
{
lean_object* v_a_4737_; uint8_t v_tag_4738_; 
lean_dec_ref(v_bs_x27_4726_);
lean_dec_ref(v_ctorVal_4713_);
v_a_4737_ = lean_ctor_get(v___y_4735_, 0);
lean_inc(v_a_4737_);
lean_dec_ref_known(v___y_4735_, 1);
v_tag_4738_ = 1;
struct lean_results_1 _res = {v_a_4737_, v_tag_4738_};
return _res;
}
}
v___jp_4739_:
{
lean_object* v___x_4742_; 
v___x_4742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4742_, 0, v_lhs_4740_);
lean_ctor_set(v___x_4742_, 1, v_rhs_4741_);
v_a_4728_ = v___x_4742_;
goto v___jp_4727_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0___boxed(lean_object* v_ctorVal_4771_, lean_object* v_sz_4772_, lean_object* v_i_4773_, lean_object* v_bs_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_){
_start:
{
size_t v_sz_boxed_4780_; size_t v_i_boxed_4781_; lean_object* v_res_4782_; 
v_sz_boxed_4780_ = lean_unbox_usize(v_sz_4772_);
lean_dec(v_sz_4772_);
v_i_boxed_4781_ = lean_unbox_usize(v_i_4773_);
lean_dec(v_i_4773_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0(v_ctorVal_4771_, v_sz_boxed_4780_, v_i_boxed_4781_, v_bs_4774_, v___y_4775_, v___y_4776_, v___y_4777_, v___y_4778_);
v_res_4782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4782_, 0, _res.v0);
}
lean_dec(v___y_4778_);
lean_dec_ref(v___y_4777_);
lean_dec(v___y_4776_);
lean_dec_ref(v___y_4775_);
return v_res_4782_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4784_; lean_object* v___x_4785_; 
v___x_4784_ = lean_unsigned_to_nat(0u);
v___x_4785_ = l_Lean_Level_ofNat(v___x_4784_);
return v___x_4785_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0(lean_object* v_ctorVal_4786_, lean_object* v_us_4787_, lean_object* v_numIndices_4788_, lean_object* v_xs_4789_, lean_object* v_type_4790_, lean_object* v___y_4791_, lean_object* v___y_4792_, lean_object* v___y_4793_, lean_object* v___y_4794_){
_start:
{
lean_object* v_toConstantVal_4796_; lean_object* v_induct_4797_; lean_object* v_numParams_4798_; lean_object* v___x_4799_; lean_object* v_noConfusionName_4800_; lean_object* v___x_4801_; lean_object* v___x_4802_; lean_object* v___x_4803_; lean_object* v_noConfusion_4804_; lean_object* v_noConfusion_4805_; lean_object* v_lower_4807_; lean_object* v_upper_4808_; lean_object* v___x_4864_; lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4867_; lean_object* v_n_4868_; uint8_t v___x_4869_; 
v_toConstantVal_4796_ = lean_ctor_get(v_ctorVal_4786_, 0);
v_induct_4797_ = lean_ctor_get(v_ctorVal_4786_, 1);
v_numParams_4798_ = lean_ctor_get(v_ctorVal_4786_, 3);
v___x_4799_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__0));
lean_inc(v_induct_4797_);
v_noConfusionName_4800_ = l_Lean_Name_str___override(v_induct_4797_, v___x_4799_);
v___x_4801_ = lean_unsigned_to_nat(0u);
v___x_4802_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1);
v___x_4803_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4803_, 0, v___x_4802_);
lean_ctor_set(v___x_4803_, 1, v_us_4787_);
v_noConfusion_4804_ = l_Lean_mkConst(v_noConfusionName_4800_, v___x_4803_);
v_noConfusion_4805_ = l_Lean_Expr_app___override(v_noConfusion_4804_, v_type_4790_);
v___x_4864_ = lean_array_get_size(v_xs_4789_);
v___x_4865_ = lean_nat_sub(v___x_4864_, v_numParams_4798_);
v___x_4866_ = lean_nat_sub(v___x_4865_, v_numIndices_4788_);
lean_dec(v___x_4865_);
v___x_4867_ = lean_unsigned_to_nat(1u);
v_n_4868_ = lean_nat_sub(v___x_4866_, v___x_4867_);
lean_dec(v___x_4866_);
v___x_4869_ = lean_nat_dec_le(v_n_4868_, v___x_4801_);
if (v___x_4869_ == 0)
{
v_lower_4807_ = v_n_4868_;
v_upper_4808_ = v___x_4864_;
goto v___jp_4806_;
}
else
{
lean_dec(v_n_4868_);
v_lower_4807_ = v___x_4801_;
v_upper_4808_ = v___x_4864_;
goto v___jp_4806_;
}
v___jp_4806_:
{
lean_object* v___x_4809_; lean_object* v___x_4810_; lean_object* v_eqs_4811_; size_t v_sz_4812_; size_t v___x_4813_; lean_object* v___y_4814_; uint8_t v___y_4815_; 
lean_inc_ref(v_xs_4789_);
v___x_4809_ = l_Array_toSubarray___redArg(v_xs_4789_, v_lower_4807_, v_upper_4808_);
v___x_4810_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v_eqs_4811_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(v___x_4809_, v___x_4810_);
v_sz_4812_ = lean_array_size(v_eqs_4811_);
v___x_4813_ = ((size_t)0ULL);
lean_inc_ref(v_eqs_4811_);
lean_inc_ref(v_ctorVal_4786_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0(v_ctorVal_4786_, v_sz_4812_, v___x_4813_, v_eqs_4811_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_);
v___y_4814_ = _res.v0;
v___y_4815_ = _res.v1;
}
if (v___y_4815_ == 0)
{
lean_object* v___x_4816_; lean_object* v_fst_4817_; lean_object* v_snd_4818_; lean_object* v___x_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; 
v___x_4816_ = l_Array_unzip___redArg(v___y_4814_);
lean_dec(v___y_4814_);
v_fst_4817_ = lean_ctor_get(v___x_4816_, 0);
lean_inc(v_fst_4817_);
v_snd_4818_ = lean_ctor_get(v___x_4816_, 1);
lean_inc(v_snd_4818_);
lean_dec_ref(v___x_4816_);
v___x_4819_ = l_Lean_mkAppN(v_noConfusion_4805_, v_fst_4817_);
lean_dec(v_fst_4817_);
v___x_4820_ = l_Lean_mkAppN(v___x_4819_, v_snd_4818_);
lean_dec(v_snd_4818_);
v___x_4821_ = l_Lean_mkAppN(v___x_4820_, v_eqs_4811_);
lean_dec_ref(v_eqs_4811_);
lean_inc_ref(v___x_4821_);
v___x_4822_ = lean_infer_type(v___x_4821_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_);
if (lean_ptr_tag(v___x_4822_) == 0)
{
lean_object* v_a_4823_; lean_object* v___x_4824_; 
v_a_4823_ = lean_ctor_get(v___x_4822_, 0);
lean_inc(v_a_4823_);
lean_dec_ref_known(v___x_4822_, 1);
v___x_4824_ = lean_whnf(v_a_4823_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_);
if (lean_ptr_tag(v___x_4824_) == 0)
{
lean_object* v_a_4825_; lean_object* v___x_4827_; uint8_t v_isShared_4828_; uint8_t v_isSharedCheck_4858_; 
v_a_4825_ = lean_ctor_get(v___x_4824_, 0);
v_isSharedCheck_4858_ = !lean_is_exclusive(v___x_4824_);
if (v_isSharedCheck_4858_ == 0)
{
v___x_4827_ = v___x_4824_;
v_isShared_4828_ = v_isSharedCheck_4858_;
goto v_resetjp_4826_;
}
else
{
lean_inc(v_a_4825_);
lean_dec(v___x_4824_);
v___x_4827_ = lean_box(0);
v_isShared_4828_ = v_isSharedCheck_4858_;
goto v_resetjp_4826_;
}
v_resetjp_4826_:
{
if (lean_obj_tag(v_a_4825_) == 7)
{
lean_object* v_binderType_4829_; lean_object* v___x_4830_; lean_object* v___y_4831_; uint8_t v___y_4832_; 
lean_inc_ref(v_toConstantVal_4796_);
lean_dec_ref(v_ctorVal_4786_);
v_binderType_4829_ = lean_ctor_get(v_a_4825_, 1);
lean_inc_ref(v_binderType_4829_);
lean_dec_ref_known(v_a_4825_, 3);
v___x_4830_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_binderType_4829_, v___x_4830_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_);
v___y_4831_ = _res.v0;
v___y_4832_ = _res.v1;
}
if (v___y_4832_ == 0)
{
lean_object* v___x_4833_; lean_object* v___x_4834_; lean_object* v___y_4835_; uint8_t v___y_4836_; 
lean_inc(v___y_4831_);
v___x_4833_ = l_Lean_Expr_app___override(v___x_4821_, v___y_4831_);
v___x_4834_ = l_Lean_Expr_mvarId_x21(v___y_4831_);
lean_dec(v___y_4831_);
{
struct lean_results_1 _res = l_Lean_MVarId_intros(v___x_4834_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_);
v___y_4835_ = _res.v0;
v___y_4836_ = _res.v1;
}
if (v___y_4836_ == 0)
{
lean_object* v_snd_4837_; lean_object* v_name_4838_; lean_object* v___y_4839_; uint8_t v___y_4840_; 
v_snd_4837_ = lean_ctor_get(v___y_4835_, 1);
lean_inc(v_snd_4837_);
lean_dec(v___y_4835_);
v_name_4838_ = lean_ctor_get(v_toConstantVal_4796_, 0);
lean_inc(v_name_4838_);
lean_dec_ref(v_toConstantVal_4796_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption(v_snd_4837_, v_name_4838_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_);
v___y_4839_ = _res.v0;
v___y_4840_ = _res.v1;
}
if (v___y_4840_ == 0)
{
lean_object* v___y_4841_; uint8_t v___y_4842_; uint8_t v___x_4843_; uint8_t v___x_4844_; uint8_t v___x_4845_; lean_object* v___y_4846_; uint8_t v___y_4847_; 
lean_dec(v___y_4839_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v___x_4833_, v___y_4792_);
v___y_4841_ = _res.v0;
v___y_4842_ = _res.v1;
}
v___x_4843_ = 0;
v___x_4844_ = 1;
v___x_4845_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_4789_, v___y_4841_, v___x_4843_, v___x_4844_, v___x_4843_, v___x_4844_, v___x_4845_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_);
v___y_4846_ = _res.v0;
v___y_4847_ = _res.v1;
}
lean_dec_ref(v_xs_4789_);
if (v___y_4847_ == 0)
{
lean_object* v___x_4849_; 
if (v_isShared_4828_ == 0)
{
lean_ctor_set_tag(v___x_4827_, 1);
lean_ctor_set(v___x_4827_, 0, v___y_4846_);
v___x_4849_ = v___x_4827_;
goto v_reusejp_4848_;
}
else
{
lean_object* v_reuseFailAlloc_4851_; 
v_reuseFailAlloc_4851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4851_, 0, v___y_4846_);
v___x_4849_ = v_reuseFailAlloc_4851_;
goto v_reusejp_4848_;
}
v_reusejp_4848_:
{
uint8_t v_tag_4850_; 
v_tag_4850_ = 0;
struct lean_results_1 _res = {v___x_4849_, v_tag_4850_};
return _res;
}
}
else
{
uint8_t v_tag_4852_; 
lean_del_object(v___x_4827_);
v_tag_4852_ = 1;
struct lean_results_1 _res = {v___y_4846_, v_tag_4852_};
return _res;
}
}
else
{
uint8_t v_tag_4853_; 
lean_dec_ref(v___x_4833_);
lean_del_object(v___x_4827_);
lean_dec_ref(v_xs_4789_);
v_tag_4853_ = 1;
struct lean_results_1 _res = {v___y_4839_, v_tag_4853_};
return _res;
}
}
else
{
uint8_t v_tag_4854_; 
lean_dec_ref(v___x_4833_);
lean_del_object(v___x_4827_);
lean_dec_ref(v_toConstantVal_4796_);
lean_dec_ref(v_xs_4789_);
v_tag_4854_ = 1;
struct lean_results_1 _res = {v___y_4835_, v_tag_4854_};
return _res;
}
}
else
{
uint8_t v_tag_4855_; 
lean_del_object(v___x_4827_);
lean_dec_ref(v___x_4821_);
lean_dec_ref(v_toConstantVal_4796_);
lean_dec_ref(v_xs_4789_);
v_tag_4855_ = 1;
struct lean_results_1 _res = {v___y_4831_, v_tag_4855_};
return _res;
}
}
else
{
lean_del_object(v___x_4827_);
lean_dec(v_a_4825_);
lean_dec_ref(v___x_4821_);
lean_dec_ref(v_xs_4789_);
return l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_4786_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_);
}
}
}
else
{
lean_object* v_a_4859_; uint8_t v_tag_4860_; 
lean_dec_ref(v___x_4821_);
lean_dec_ref(v_xs_4789_);
lean_dec_ref(v_ctorVal_4786_);
v_a_4859_ = lean_ctor_get(v___x_4824_, 0);
lean_inc(v_a_4859_);
lean_dec_ref_known(v___x_4824_, 1);
v_tag_4860_ = 1;
struct lean_results_1 _res = {v_a_4859_, v_tag_4860_};
return _res;
}
}
else
{
lean_object* v_a_4861_; uint8_t v_tag_4862_; 
lean_dec_ref(v___x_4821_);
lean_dec_ref(v_xs_4789_);
lean_dec_ref(v_ctorVal_4786_);
v_a_4861_ = lean_ctor_get(v___x_4822_, 0);
lean_inc(v_a_4861_);
lean_dec_ref_known(v___x_4822_, 1);
v_tag_4862_ = 1;
struct lean_results_1 _res = {v_a_4861_, v_tag_4862_};
return _res;
}
}
else
{
uint8_t v_tag_4863_; 
lean_dec_ref(v_eqs_4811_);
lean_dec_ref(v_noConfusion_4805_);
lean_dec_ref(v_xs_4789_);
lean_dec_ref(v_ctorVal_4786_);
v_tag_4863_ = 1;
struct lean_results_1 _res = {v___y_4814_, v_tag_4863_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___boxed(lean_object* v_ctorVal_4870_, lean_object* v_us_4871_, lean_object* v_numIndices_4872_, lean_object* v_xs_4873_, lean_object* v_type_4874_, lean_object* v___y_4875_, lean_object* v___y_4876_, lean_object* v___y_4877_, lean_object* v___y_4878_, lean_object* v___y_4879_){
_start:
{
lean_object* v_res_4880_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0(v_ctorVal_4870_, v_us_4871_, v_numIndices_4872_, v_xs_4873_, v_type_4874_, v___y_4875_, v___y_4876_, v___y_4877_, v___y_4878_);
v_res_4880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4880_, 0, _res.v0);
}
lean_dec(v___y_4878_);
lean_dec_ref(v___y_4877_);
lean_dec(v___y_4876_);
lean_dec_ref(v___y_4875_);
lean_dec(v_numIndices_4872_);
return v_res_4880_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f(lean_object* v_ctorVal_4881_, lean_object* v_typeInfo_4882_, lean_object* v_a_4883_, lean_object* v_a_4884_, lean_object* v_a_4885_, lean_object* v_a_4886_){
_start:
{
lean_object* v_thmType_4888_; lean_object* v_us_4889_; lean_object* v_numIndices_4890_; lean_object* v___f_4891_; uint8_t v___x_4892_; 
v_thmType_4888_ = lean_ctor_get(v_typeInfo_4882_, 0);
lean_inc_ref(v_thmType_4888_);
v_us_4889_ = lean_ctor_get(v_typeInfo_4882_, 1);
lean_inc(v_us_4889_);
v_numIndices_4890_ = lean_ctor_get(v_typeInfo_4882_, 2);
lean_inc(v_numIndices_4890_);
lean_dec_ref(v_typeInfo_4882_);
v___f_4891_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___boxed), 10, 3);
lean_closure_set(v___f_4891_, 0, v_ctorVal_4881_);
lean_closure_set(v___f_4891_, 1, v_us_4889_);
lean_closure_set(v___f_4891_, 2, v_numIndices_4890_);
v___x_4892_ = 0;
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(v_thmType_4888_, v___f_4891_, v___x_4892_, v___x_4892_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___boxed(lean_object* v_ctorVal_4895_, lean_object* v_typeInfo_4896_, lean_object* v_a_4897_, lean_object* v_a_4898_, lean_object* v_a_4899_, lean_object* v_a_4900_, lean_object* v_a_4901_){
_start:
{
lean_object* v_res_4902_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f(v_ctorVal_4895_, v_typeInfo_4896_, v_a_4897_, v_a_4898_, v_a_4899_, v_a_4900_);
v_res_4902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4902_, 0, _res.v0);
}
lean_dec(v_a_4900_);
lean_dec_ref(v_a_4899_);
lean_dec(v_a_4898_);
lean_dec_ref(v_a_4897_);
return v_res_4902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHInjectiveTheoremNameFor(lean_object* v_ctorName_4905_){
_start:
{
lean_object* v___x_4906_; lean_object* v___x_4907_; 
v___x_4906_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_4907_ = l_Lean_Name_str___override(v_ctorName_4905_, v___x_4906_);
return v___x_4907_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f(lean_object* v_thmName_4908_, lean_object* v_ctorVal_4909_, lean_object* v_a_4910_, lean_object* v_a_4911_, lean_object* v_a_4912_, lean_object* v_a_4913_){
_start:
{
lean_object* v___y_4915_; uint8_t v___y_4916_; 
lean_inc_ref(v_ctorVal_4909_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f(v_ctorVal_4909_, v_a_4910_, v_a_4911_, v_a_4912_, v_a_4913_);
v___y_4915_ = _res.v0;
v___y_4916_ = _res.v1;
}
if (v___y_4916_ == 0)
{
if (lean_obj_tag(v___y_4915_) == 1)
{
lean_object* v_val_4917_; lean_object* v___y_4918_; uint8_t v___y_4919_; 
v_val_4917_ = lean_ctor_get(v___y_4915_, 0);
lean_inc_n(v_val_4917_, 2);
lean_dec_ref_known(v___y_4915_, 1);
lean_inc_ref(v_ctorVal_4909_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f(v_ctorVal_4909_, v_val_4917_, v_a_4910_, v_a_4911_, v_a_4912_, v_a_4913_);
v___y_4918_ = _res.v0;
v___y_4919_ = _res.v1;
}
if (v___y_4919_ == 0)
{
if (lean_obj_tag(v___y_4918_) == 1)
{
lean_object* v_toConstantVal_4920_; lean_object* v_val_4921_; lean_object* v___x_4923_; uint8_t v_isShared_4924_; uint8_t v_isSharedCheck_4951_; 
v_toConstantVal_4920_ = lean_ctor_get(v_ctorVal_4909_, 0);
lean_inc_ref(v_toConstantVal_4920_);
lean_dec_ref(v_ctorVal_4909_);
v_val_4921_ = lean_ctor_get(v___y_4918_, 0);
v_isSharedCheck_4951_ = !lean_is_exclusive(v___y_4918_);
if (v_isSharedCheck_4951_ == 0)
{
v___x_4923_ = v___y_4918_;
v_isShared_4924_ = v_isSharedCheck_4951_;
goto v_resetjp_4922_;
}
else
{
lean_inc(v_val_4921_);
lean_dec(v___y_4918_);
v___x_4923_ = lean_box(0);
v_isShared_4924_ = v_isSharedCheck_4951_;
goto v_resetjp_4922_;
}
v_resetjp_4922_:
{
lean_object* v_levelParams_4925_; lean_object* v___x_4927_; uint8_t v_isShared_4928_; uint8_t v_isSharedCheck_4948_; 
v_levelParams_4925_ = lean_ctor_get(v_toConstantVal_4920_, 1);
v_isSharedCheck_4948_ = !lean_is_exclusive(v_toConstantVal_4920_);
if (v_isSharedCheck_4948_ == 0)
{
lean_object* v_unused_4949_; lean_object* v_unused_4950_; 
v_unused_4949_ = lean_ctor_get(v_toConstantVal_4920_, 2);
lean_dec(v_unused_4949_);
v_unused_4950_ = lean_ctor_get(v_toConstantVal_4920_, 0);
lean_dec(v_unused_4950_);
v___x_4927_ = v_toConstantVal_4920_;
v_isShared_4928_ = v_isSharedCheck_4948_;
goto v_resetjp_4926_;
}
else
{
lean_inc(v_levelParams_4925_);
lean_dec(v_toConstantVal_4920_);
v___x_4927_ = lean_box(0);
v_isShared_4928_ = v_isSharedCheck_4948_;
goto v_resetjp_4926_;
}
v_resetjp_4926_:
{
lean_object* v_thmType_4929_; lean_object* v___x_4931_; uint8_t v_isShared_4932_; uint8_t v_isSharedCheck_4945_; 
v_thmType_4929_ = lean_ctor_get(v_val_4917_, 0);
v_isSharedCheck_4945_ = !lean_is_exclusive(v_val_4917_);
if (v_isSharedCheck_4945_ == 0)
{
lean_object* v_unused_4946_; lean_object* v_unused_4947_; 
v_unused_4946_ = lean_ctor_get(v_val_4917_, 2);
lean_dec(v_unused_4946_);
v_unused_4947_ = lean_ctor_get(v_val_4917_, 1);
lean_dec(v_unused_4947_);
v___x_4931_ = v_val_4917_;
v_isShared_4932_ = v_isSharedCheck_4945_;
goto v_resetjp_4930_;
}
else
{
lean_inc(v_thmType_4929_);
lean_dec(v_val_4917_);
v___x_4931_ = lean_box(0);
v_isShared_4932_ = v_isSharedCheck_4945_;
goto v_resetjp_4930_;
}
v_resetjp_4930_:
{
lean_object* v___x_4934_; 
lean_inc(v_thmName_4908_);
if (v_isShared_4928_ == 0)
{
lean_ctor_set(v___x_4927_, 2, v_thmType_4929_);
lean_ctor_set(v___x_4927_, 0, v_thmName_4908_);
v___x_4934_ = v___x_4927_;
goto v_reusejp_4933_;
}
else
{
lean_object* v_reuseFailAlloc_4944_; 
v_reuseFailAlloc_4944_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4944_, 0, v_thmName_4908_);
lean_ctor_set(v_reuseFailAlloc_4944_, 1, v_levelParams_4925_);
lean_ctor_set(v_reuseFailAlloc_4944_, 2, v_thmType_4929_);
v___x_4934_ = v_reuseFailAlloc_4944_;
goto v_reusejp_4933_;
}
v_reusejp_4933_:
{
lean_object* v___x_4935_; lean_object* v___x_4936_; lean_object* v___x_4938_; 
v___x_4935_ = lean_box(0);
v___x_4936_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4936_, 0, v_thmName_4908_);
lean_ctor_set(v___x_4936_, 1, v___x_4935_);
if (v_isShared_4932_ == 0)
{
lean_ctor_set(v___x_4931_, 2, v___x_4936_);
lean_ctor_set(v___x_4931_, 1, v_val_4921_);
lean_ctor_set(v___x_4931_, 0, v___x_4934_);
v___x_4938_ = v___x_4931_;
goto v_reusejp_4937_;
}
else
{
lean_object* v_reuseFailAlloc_4943_; 
v_reuseFailAlloc_4943_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4943_, 0, v___x_4934_);
lean_ctor_set(v_reuseFailAlloc_4943_, 1, v_val_4921_);
lean_ctor_set(v_reuseFailAlloc_4943_, 2, v___x_4936_);
v___x_4938_ = v_reuseFailAlloc_4943_;
goto v_reusejp_4937_;
}
v_reusejp_4937_:
{
lean_object* v___x_4940_; 
if (v_isShared_4924_ == 0)
{
lean_ctor_set(v___x_4923_, 0, v___x_4938_);
v___x_4940_ = v___x_4923_;
goto v_reusejp_4939_;
}
else
{
lean_object* v_reuseFailAlloc_4942_; 
v_reuseFailAlloc_4942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4942_, 0, v___x_4938_);
v___x_4940_ = v_reuseFailAlloc_4942_;
goto v_reusejp_4939_;
}
v_reusejp_4939_:
{
uint8_t v_tag_4941_; 
v_tag_4941_ = 0;
struct lean_results_1 _res = {v___x_4940_, v_tag_4941_};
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
lean_object* v___x_4952_; uint8_t v_tag_4953_; 
lean_dec(v___y_4918_);
lean_dec(v_val_4917_);
lean_dec_ref(v_ctorVal_4909_);
lean_dec(v_thmName_4908_);
v___x_4952_ = lean_box(0);
v_tag_4953_ = 0;
struct lean_results_1 _res = {v___x_4952_, v_tag_4953_};
return _res;
}
}
else
{
uint8_t v_tag_4954_; 
lean_dec(v_val_4917_);
lean_dec_ref(v_ctorVal_4909_);
lean_dec(v_thmName_4908_);
v_tag_4954_ = 1;
struct lean_results_1 _res = {v___y_4918_, v_tag_4954_};
return _res;
}
}
else
{
lean_object* v___x_4955_; uint8_t v_tag_4956_; 
lean_dec(v___y_4915_);
lean_dec_ref(v_ctorVal_4909_);
lean_dec(v_thmName_4908_);
v___x_4955_ = lean_box(0);
v_tag_4956_ = 0;
struct lean_results_1 _res = {v___x_4955_, v_tag_4956_};
return _res;
}
}
else
{
uint8_t v_tag_4957_; 
lean_dec_ref(v_ctorVal_4909_);
lean_dec(v_thmName_4908_);
v_tag_4957_ = 1;
struct lean_results_1 _res = {v___y_4915_, v_tag_4957_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f___boxed(lean_object* v_thmName_4958_, lean_object* v_ctorVal_4959_, lean_object* v_a_4960_, lean_object* v_a_4961_, lean_object* v_a_4962_, lean_object* v_a_4963_, lean_object* v_a_4964_){
_start:
{
lean_object* v_res_4965_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f(v_thmName_4958_, v_ctorVal_4959_, v_a_4960_, v_a_4961_, v_a_4962_, v_a_4963_);
v_res_4965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4965_, 0, _res.v0);
}
lean_dec(v_a_4963_);
lean_dec_ref(v_a_4962_);
lean_dec(v_a_4961_);
lean_dec_ref(v_a_4960_);
return v_res_4965_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(lean_object* v_x_4966_){
_start:
{
lean_object* v___x_4967_; uint8_t v___x_4968_; 
v___x_4967_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_4968_ = lean_string_dec_eq(v_x_4966_, v___x_4967_);
return v___x_4968_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object* v_x_4969_){
_start:
{
uint8_t v_res_4970_; lean_object* v_r_4971_; 
v_res_4970_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(v_x_4969_);
lean_dec_ref(v_x_4969_);
v_r_4971_ = lean_box(v_res_4970_);
return v_r_4971_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(lean_object* v_env_4972_, lean_object* v_n_4973_){
_start:
{
if (lean_obj_tag(v_n_4973_) == 1)
{
lean_object* v_pre_4974_; lean_object* v_str_4975_; lean_object* v___x_4976_; uint8_t v___x_4977_; 
v_pre_4974_ = lean_ctor_get(v_n_4973_, 0);
v_str_4975_ = lean_ctor_get(v_n_4973_, 1);
v___x_4976_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_4977_ = lean_string_dec_eq(v_str_4975_, v___x_4976_);
if (v___x_4977_ == 0)
{
return v___x_4977_;
}
else
{
uint8_t v___x_4978_; lean_object* v___x_4979_; 
v___x_4978_ = 0;
v___x_4979_ = l_Lean_Environment_find_x3f(v_env_4972_, v_pre_4974_, v___x_4978_);
if (lean_obj_tag(v___x_4979_) == 1)
{
lean_object* v_val_4980_; 
v_val_4980_ = lean_ctor_get(v___x_4979_, 0);
lean_inc(v_val_4980_);
lean_dec_ref_known(v___x_4979_, 1);
if (lean_obj_tag(v_val_4980_) == 6)
{
lean_object* v_val_4981_; lean_object* v_induct_4982_; lean_object* v___x_4983_; 
v_val_4981_ = lean_ctor_get(v_val_4980_, 0);
lean_inc_ref(v_val_4981_);
lean_dec_ref_known(v_val_4980_, 1);
v_induct_4982_ = lean_ctor_get(v_val_4981_, 1);
lean_inc(v_induct_4982_);
lean_dec_ref(v_val_4981_);
v___x_4983_ = l_Lean_Environment_find_x3f(v_env_4972_, v_induct_4982_, v___x_4978_);
lean_dec(v_induct_4982_);
if (lean_obj_tag(v___x_4983_) == 1)
{
lean_object* v_val_4984_; 
v_val_4984_ = lean_ctor_get(v___x_4983_, 0);
lean_inc(v_val_4984_);
lean_dec_ref_known(v___x_4983_, 1);
if (lean_obj_tag(v_val_4984_) == 5)
{
lean_object* v_val_4985_; uint8_t v_hasLargeElim_4986_; 
v_val_4985_ = lean_ctor_get(v_val_4984_, 0);
lean_inc_ref(v_val_4985_);
lean_dec_ref_known(v_val_4984_, 1);
v_hasLargeElim_4986_ = lean_ctor_get_uint8(v_val_4985_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_4985_);
if (v_hasLargeElim_4986_ == 1)
{
return v_hasLargeElim_4986_;
}
else
{
return v___x_4978_;
}
}
else
{
lean_dec(v_val_4984_);
return v___x_4978_;
}
}
else
{
lean_dec(v___x_4983_);
return v___x_4978_;
}
}
else
{
lean_dec(v_val_4980_);
return v___x_4978_;
}
}
else
{
lean_dec(v___x_4979_);
return v___x_4978_;
}
}
}
else
{
uint8_t v___x_4987_; 
v___x_4987_ = 0;
return v___x_4987_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object* v_env_4988_, lean_object* v_n_4989_){
_start:
{
uint8_t v_res_4990_; lean_object* v_r_4991_; 
v_res_4990_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(v_env_4988_, v_n_4989_);
lean_dec(v_n_4989_);
lean_dec_ref(v_env_4988_);
v_r_4991_ = lean_box(v_res_4990_);
return v_r_4991_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_4995_; lean_object* v___f_4996_; 
v___f_4995_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_));
v___f_4996_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_));
return l_Lean_registerReservedNamePredicate(v___f_4995_, v___f_4996_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object* v_a_4999_){
_start:
{
lean_object* v_res_5000_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_();
v_res_5000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5000_, 0, _res.v0);
}
return v_res_5000_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(lean_object* v_thm_5001_, lean_object* v___y_5002_){
_start:
{
lean_object* v___x_5004_; lean_object* v_env_5005_; lean_object* v_toConstantVal_5006_; lean_object* v_value_5007_; lean_object* v_all_5008_; lean_object* v_type_5015_; uint8_t v___x_5016_; 
v___x_5004_ = lean_st_ref_get(v___y_5002_);
v_env_5005_ = lean_ctor_get(v___x_5004_, 0);
lean_inc_ref_n(v_env_5005_, 2);
lean_dec(v___x_5004_);
v_toConstantVal_5006_ = lean_ctor_get(v_thm_5001_, 0);
v_value_5007_ = lean_ctor_get(v_thm_5001_, 1);
v_all_5008_ = lean_ctor_get(v_thm_5001_, 2);
v_type_5015_ = lean_ctor_get(v_toConstantVal_5006_, 2);
v___x_5016_ = l_Lean_Environment_hasUnsafe(v_env_5005_, v_type_5015_);
if (v___x_5016_ == 0)
{
uint8_t v___x_5017_; 
v___x_5017_ = l_Lean_Environment_hasUnsafe(v_env_5005_, v_value_5007_);
if (v___x_5017_ == 0)
{
lean_object* v___x_5018_; uint8_t v_tag_5019_; 
v___x_5018_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5018_, 0, v_thm_5001_);
v_tag_5019_ = 0;
struct lean_results_1 _res = {v___x_5018_, v_tag_5019_};
return _res;
}
else
{
lean_inc(v_all_5008_);
lean_inc_ref(v_value_5007_);
lean_inc_ref(v_toConstantVal_5006_);
lean_dec_ref(v_thm_5001_);
goto v___jp_5009_;
}
}
else
{
lean_inc(v_all_5008_);
lean_inc_ref(v_value_5007_);
lean_inc_ref(v_toConstantVal_5006_);
lean_dec_ref(v_env_5005_);
lean_dec_ref(v_thm_5001_);
goto v___jp_5009_;
}
v___jp_5009_:
{
lean_object* v___x_5010_; uint8_t v___x_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; uint8_t v_tag_5014_; 
v___x_5010_ = lean_box(0);
v___x_5011_ = 0;
v___x_5012_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_5012_, 0, v_toConstantVal_5006_);
lean_ctor_set(v___x_5012_, 1, v_value_5007_);
lean_ctor_set(v___x_5012_, 2, v___x_5010_);
lean_ctor_set(v___x_5012_, 3, v_all_5008_);
lean_ctor_set_uint8(v___x_5012_, sizeof(void*)*4, v___x_5011_);
v___x_5013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5013_, 0, v___x_5012_);
v_tag_5014_ = 0;
struct lean_results_1 _res = {v___x_5013_, v_tag_5014_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v_thm_5020_, lean_object* v___y_5021_, lean_object* v___y_5022_){
_start:
{
lean_object* v_res_5023_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(v_thm_5020_, v___y_5021_);
v_res_5023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5023_, 0, _res.v0);
}
lean_dec(v___y_5021_);
return v_res_5023_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1(lean_object* v_thm_5024_, lean_object* v___y_5025_, lean_object* v___y_5026_, lean_object* v___y_5027_, lean_object* v___y_5028_){
_start:
{
return l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(v_thm_5024_, v___y_5028_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___boxed(lean_object* v_thm_5032_, lean_object* v___y_5033_, lean_object* v___y_5034_, lean_object* v___y_5035_, lean_object* v___y_5036_, lean_object* v___y_5037_){
_start:
{
lean_object* v_res_5038_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1(v_thm_5032_, v___y_5033_, v___y_5034_, v___y_5035_, v___y_5036_);
v_res_5038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5038_, 0, _res.v0);
}
lean_dec(v___y_5036_);
lean_dec_ref(v___y_5035_);
lean_dec(v___y_5034_);
lean_dec_ref(v___y_5033_);
return v_res_5038_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(lean_object* v_val_5039_, uint8_t v___x_5040_, lean_object* v___y_5041_, lean_object* v___y_5042_, lean_object* v___y_5043_, lean_object* v___y_5044_){
_start:
{
lean_object* v___y_5046_; uint8_t v___y_5047_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(v_val_5039_, v___y_5044_);
v___y_5046_ = _res.v0;
v___y_5047_ = _res.v1;
}
return l_Lean_addDecl(v___y_5046_, v___x_5040_, v___y_5043_, v___y_5044_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object* v_val_5050_, lean_object* v___x_5051_, lean_object* v___y_5052_, lean_object* v___y_5053_, lean_object* v___y_5054_, lean_object* v___y_5055_, lean_object* v___y_5056_){
_start:
{
uint8_t v___x_4158__boxed_5057_; lean_object* v_res_5058_; 
v___x_4158__boxed_5057_ = lean_unbox(v___x_5051_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(v_val_5050_, v___x_4158__boxed_5057_, v___y_5052_, v___y_5053_, v___y_5054_, v___y_5055_);
v_res_5058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5058_, 0, _res.v0);
}
lean_dec(v___y_5055_);
lean_dec_ref(v___y_5054_);
lean_dec(v___y_5053_);
lean_dec_ref(v___y_5052_);
return v_res_5058_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(lean_object* v_msg_5059_, lean_object* v_declHint_5060_, lean_object* v___y_5061_){
_start:
{
lean_object* v___x_5063_; lean_object* v___x_5064_; lean_object* v_env_5065_; uint8_t v___x_5066_; 
v___x_5063_ = lean_box(0);
v___x_5064_ = lean_st_ref_get(v___y_5061_);
v_env_5065_ = lean_ctor_get(v___x_5064_, 0);
lean_inc_ref(v_env_5065_);
lean_dec(v___x_5064_);
v___x_5066_ = l_Lean_Name_isAnonymous(v_declHint_5060_);
if (v___x_5066_ == 0)
{
uint8_t v_isExporting_5067_; 
v_isExporting_5067_ = lean_ctor_get_uint8(v_env_5065_, sizeof(void*)*13);
if (v_isExporting_5067_ == 0)
{
uint8_t v_tag_5068_; 
lean_dec_ref(v_env_5065_);
lean_dec(v_declHint_5060_);
v_tag_5068_ = 0;
struct lean_results_1 _res = {v_msg_5059_, v_tag_5068_};
return _res;
}
else
{
lean_object* v___x_5069_; uint8_t v___x_5070_; 
lean_inc_ref(v_env_5065_);
v___x_5069_ = l_Lean_Environment_setExporting(v_env_5065_, v___x_5066_);
v___x_5070_ = l_Lean_Environment_contains(v___x_5069_, v_declHint_5060_, v_isExporting_5067_);
if (v___x_5070_ == 0)
{
uint8_t v_tag_5071_; 
lean_dec_ref(v___x_5069_);
lean_dec_ref(v_env_5065_);
lean_dec(v_declHint_5060_);
v_tag_5071_ = 0;
struct lean_results_1 _res = {v_msg_5059_, v_tag_5071_};
return _res;
}
else
{
lean_object* v___x_5072_; lean_object* v___x_5073_; lean_object* v___x_5074_; lean_object* v___x_5075_; lean_object* v___x_5076_; lean_object* v___x_5077_; lean_object* v___x_5078_; lean_object* v_c_5079_; lean_object* v___x_5080_; 
v___x_5072_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1);
v___x_5073_ = lean_unsigned_to_nat(32u);
v___x_5074_ = lean_mk_empty_array_with_capacity(v___x_5073_);
lean_dec_ref(v___x_5074_);
v___x_5075_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4);
v___x_5076_ = l_Lean_Options_empty;
lean_inc_ref(v___x_5069_);
v___x_5077_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5077_, 0, v___x_5069_);
lean_ctor_set(v___x_5077_, 1, v___x_5072_);
lean_ctor_set(v___x_5077_, 2, v___x_5075_);
lean_ctor_set(v___x_5077_, 3, v___x_5076_);
lean_inc(v_declHint_5060_);
v___x_5078_ = l_Lean_MessageData_ofConstName(v_declHint_5060_, v___x_5066_);
v_c_5079_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_5079_, 0, v___x_5077_);
lean_ctor_set(v_c_5079_, 1, v___x_5078_);
v___x_5080_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_5069_, v_declHint_5060_);
lean_dec_ref(v___x_5069_);
if (!lean_is_scalar(v___x_5080_))
{
lean_object* v_val_5088_; lean_object* v___x_5089_; lean_object* v_modules_5090_; lean_object* v_moduleNames_5091_; lean_object* v_mod_5092_; uint8_t v___x_5105_; 
v_val_5088_ = lean_ctor_get(v___x_5080_, 0);
lean_inc(v_val_5088_);
lean_dec_ref_known(v___x_5080_, 1);
v___x_5089_ = l_Lean_Environment_header(v_env_5065_);
lean_dec_ref(v_env_5065_);
v_modules_5090_ = lean_ctor_get(v___x_5089_, 3);
lean_inc_ref(v_modules_5090_);
v_moduleNames_5091_ = lean_ctor_get(v___x_5089_, 4);
lean_inc_ref(v_moduleNames_5091_);
lean_dec_ref(v___x_5089_);
v_mod_5092_ = lean_array_get(v___x_5063_, v_moduleNames_5091_, v_val_5088_);
lean_dec_ref(v_moduleNames_5091_);
v___x_5105_ = l_Lean_isPrivateName(v_declHint_5060_);
lean_dec(v_declHint_5060_);
if (v___x_5105_ == 0)
{
lean_object* v___x_5106_; uint8_t v___x_5107_; 
v___x_5106_ = lean_array_get_size(v_modules_5090_);
v___x_5107_ = lean_nat_dec_lt(v_val_5088_, v___x_5106_);
if (v___x_5107_ == 0)
{
lean_dec_ref(v_modules_5090_);
lean_dec(v_val_5088_);
goto v___jp_5093_;
}
else
{
lean_object* v___x_5108_; lean_object* v_toImport_5109_; uint8_t v_isExported_5110_; 
v___x_5108_ = lean_array_fget(v_modules_5090_, v_val_5088_);
lean_dec(v_val_5088_);
lean_dec_ref(v_modules_5090_);
v_toImport_5109_ = lean_ctor_get(v___x_5108_, 0);
lean_inc_ref(v_toImport_5109_);
lean_dec(v___x_5108_);
v_isExported_5110_ = lean_ctor_get_uint8(v_toImport_5109_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_5109_);
if (v_isExported_5110_ == 0)
{
goto v___jp_5093_;
}
else
{
lean_object* v___x_5111_; lean_object* v___x_5112_; lean_object* v___x_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; lean_object* v___x_5117_; lean_object* v___x_5118_; lean_object* v___x_5119_; lean_object* v___x_5120_; lean_object* v___x_5121_; lean_object* v___x_5122_; lean_object* v___x_5123_; uint8_t v_tag_5124_; 
v___x_5111_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16);
v___x_5112_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5112_, 0, v___x_5111_);
lean_ctor_set(v___x_5112_, 1, v_c_5079_);
v___x_5113_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18);
v___x_5114_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5114_, 0, v___x_5112_);
lean_ctor_set(v___x_5114_, 1, v___x_5113_);
v___x_5115_ = l_Lean_MessageData_ofName(v_mod_5092_);
lean_inc_ref(v___x_5115_);
v___x_5116_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5116_, 0, v___x_5114_);
lean_ctor_set(v___x_5116_, 1, v___x_5115_);
v___x_5117_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20);
v___x_5118_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5118_, 0, v___x_5116_);
lean_ctor_set(v___x_5118_, 1, v___x_5117_);
v___x_5119_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5119_, 0, v___x_5118_);
lean_ctor_set(v___x_5119_, 1, v___x_5115_);
v___x_5120_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22);
v___x_5121_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5121_, 0, v___x_5119_);
lean_ctor_set(v___x_5121_, 1, v___x_5120_);
v___x_5122_ = l_Lean_MessageData_note(v___x_5121_);
v___x_5123_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5123_, 0, v_msg_5059_);
lean_ctor_set(v___x_5123_, 1, v___x_5122_);
v_tag_5124_ = 0;
struct lean_results_1 _res = {v___x_5123_, v_tag_5124_};
return _res;
}
}
}
else
{
lean_object* v___x_5125_; lean_object* v___x_5126_; lean_object* v___x_5127_; lean_object* v___x_5128_; lean_object* v___x_5129_; lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v___x_5132_; lean_object* v___x_5133_; lean_object* v___x_5134_; uint8_t v_tag_5135_; 
lean_dec_ref(v_modules_5090_);
lean_dec(v_val_5088_);
v___x_5125_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_5126_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5126_, 0, v___x_5125_);
lean_ctor_set(v___x_5126_, 1, v_c_5079_);
v___x_5127_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24);
v___x_5128_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5128_, 0, v___x_5126_);
lean_ctor_set(v___x_5128_, 1, v___x_5127_);
v___x_5129_ = l_Lean_MessageData_ofName(v_mod_5092_);
v___x_5130_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5130_, 0, v___x_5128_);
lean_ctor_set(v___x_5130_, 1, v___x_5129_);
v___x_5131_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26);
v___x_5132_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5132_, 0, v___x_5130_);
lean_ctor_set(v___x_5132_, 1, v___x_5131_);
v___x_5133_ = l_Lean_MessageData_note(v___x_5132_);
v___x_5134_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5134_, 0, v_msg_5059_);
lean_ctor_set(v___x_5134_, 1, v___x_5133_);
v_tag_5135_ = 0;
struct lean_results_1 _res = {v___x_5134_, v_tag_5135_};
return _res;
}
v___jp_5093_:
{
lean_object* v___x_5094_; lean_object* v___x_5095_; lean_object* v___x_5096_; lean_object* v___x_5097_; lean_object* v___x_5098_; lean_object* v___x_5099_; lean_object* v___x_5100_; lean_object* v___x_5101_; lean_object* v___x_5102_; lean_object* v___x_5103_; uint8_t v_tag_5104_; 
v___x_5094_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10);
v___x_5095_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5095_, 0, v___x_5094_);
lean_ctor_set(v___x_5095_, 1, v_c_5079_);
v___x_5096_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12);
v___x_5097_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5097_, 0, v___x_5095_);
lean_ctor_set(v___x_5097_, 1, v___x_5096_);
v___x_5098_ = l_Lean_MessageData_ofName(v_mod_5092_);
v___x_5099_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5099_, 0, v___x_5097_);
lean_ctor_set(v___x_5099_, 1, v___x_5098_);
v___x_5100_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14);
v___x_5101_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5101_, 0, v___x_5099_);
lean_ctor_set(v___x_5101_, 1, v___x_5100_);
v___x_5102_ = l_Lean_MessageData_note(v___x_5101_);
v___x_5103_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5103_, 0, v_msg_5059_);
lean_ctor_set(v___x_5103_, 1, v___x_5102_);
v_tag_5104_ = 0;
struct lean_results_1 _res = {v___x_5103_, v_tag_5104_};
return _res;
}
}
else
{
lean_object* v___x_5081_; lean_object* v___x_5082_; lean_object* v___x_5083_; lean_object* v___x_5084_; lean_object* v___x_5085_; lean_object* v___x_5086_; uint8_t v_tag_5087_; 
lean_dec_ref(v_env_5065_);
lean_dec(v_declHint_5060_);
v___x_5081_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_5082_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5082_, 0, v___x_5081_);
lean_ctor_set(v___x_5082_, 1, v_c_5079_);
v___x_5083_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8);
v___x_5084_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5084_, 0, v___x_5082_);
lean_ctor_set(v___x_5084_, 1, v___x_5083_);
v___x_5085_ = l_Lean_MessageData_note(v___x_5084_);
v___x_5086_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5086_, 0, v_msg_5059_);
lean_ctor_set(v___x_5086_, 1, v___x_5085_);
v_tag_5087_ = 0;
struct lean_results_1 _res = {v___x_5086_, v_tag_5087_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_5136_; 
lean_dec_ref(v_env_5065_);
lean_dec(v_declHint_5060_);
v_tag_5136_ = 0;
struct lean_results_1 _res = {v_msg_5059_, v_tag_5136_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_msg_5137_, lean_object* v_declHint_5138_, lean_object* v___y_5139_, lean_object* v___y_5140_){
_start:
{
lean_object* v_res_5141_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(v_msg_5137_, v_declHint_5138_, v___y_5139_);
v_res_5141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5141_, 0, _res.v0);
}
lean_dec(v___y_5139_);
return v_res_5141_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object* v_msg_5142_, lean_object* v_declHint_5143_, lean_object* v___y_5144_, lean_object* v___y_5145_){
_start:
{
lean_object* v___y_5147_; uint8_t v___y_5148_; lean_object* v___x_5149_; lean_object* v___x_5150_; uint8_t v_tag_5151_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(v_msg_5142_, v_declHint_5143_, v___y_5145_);
v___y_5147_ = _res.v0;
v___y_5148_ = _res.v1;
}
v___x_5149_ = l_Lean_unknownIdentifierMessageTag;
v___x_5150_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_5150_, 0, v___x_5149_);
lean_ctor_set(v___x_5150_, 1, v___y_5147_);
v_tag_5151_ = 0;
struct lean_results_1 _res = {v___x_5150_, v_tag_5151_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_5152_, lean_object* v_declHint_5153_, lean_object* v___y_5154_, lean_object* v___y_5155_, lean_object* v___y_5156_){
_start:
{
lean_object* v_res_5157_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_5152_, v_declHint_5153_, v___y_5154_, v___y_5155_);
v_res_5157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5157_, 0, _res.v0);
}
lean_dec(v___y_5155_);
lean_dec_ref(v___y_5154_);
return v_res_5157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9(lean_object* v_msgData_5158_, lean_object* v___y_5159_, lean_object* v___y_5160_){
_start:
{
lean_object* v___x_5162_; lean_object* v_toCold_5163_; lean_object* v_env_5164_; lean_object* v_options_5165_; uint8_t v___x_5166_; lean_object* v_env_5167_; lean_object* v___x_5168_; lean_object* v___x_5169_; lean_object* v___x_5170_; lean_object* v___x_5171_; lean_object* v___x_5172_; lean_object* v___x_5173_; uint8_t v_tag_5174_; 
v___x_5162_ = lean_st_ref_get(v___y_5160_);
v_toCold_5163_ = lean_ctor_get(v___y_5159_, 0);
v_env_5164_ = lean_ctor_get(v___x_5162_, 0);
lean_inc_ref(v_env_5164_);
lean_dec(v___x_5162_);
v_options_5165_ = lean_ctor_get(v_toCold_5163_, 2);
v___x_5166_ = 0;
v_env_5167_ = l_Lean_Environment_setRecordingDeps(v_env_5164_, v___x_5166_);
v___x_5168_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1);
v___x_5169_ = lean_unsigned_to_nat(32u);
v___x_5170_ = lean_mk_empty_array_with_capacity(v___x_5169_);
lean_dec_ref(v___x_5170_);
v___x_5171_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4);
lean_inc_ref(v_options_5165_);
v___x_5172_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5172_, 0, v_env_5167_);
lean_ctor_set(v___x_5172_, 1, v___x_5168_);
lean_ctor_set(v___x_5172_, 2, v___x_5171_);
lean_ctor_set(v___x_5172_, 3, v_options_5165_);
v___x_5173_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5173_, 0, v___x_5172_);
lean_ctor_set(v___x_5173_, 1, v_msgData_5158_);
v_tag_5174_ = 0;
struct lean_results_1 _res = {v___x_5173_, v_tag_5174_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9___boxed(lean_object* v_msgData_5175_, lean_object* v___y_5176_, lean_object* v___y_5177_, lean_object* v___y_5178_){
_start:
{
lean_object* v_res_5179_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9(v_msgData_5175_, v___y_5176_, v___y_5177_);
v_res_5179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5179_, 0, _res.v0);
}
lean_dec(v___y_5177_);
lean_dec_ref(v___y_5176_);
return v_res_5179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(lean_object* v_msg_5180_, lean_object* v___y_5181_, lean_object* v___y_5182_){
_start:
{
lean_object* v_ref_5184_; lean_object* v___y_5185_; uint8_t v___y_5186_; lean_object* v___x_5187_; uint8_t v_tag_5188_; 
v_ref_5184_ = lean_ctor_get(v___y_5181_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9(v_msg_5180_, v___y_5181_, v___y_5182_);
v___y_5185_ = _res.v0;
v___y_5186_ = _res.v1;
}
lean_inc(v_ref_5184_);
v___x_5187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5187_, 0, v_ref_5184_);
lean_ctor_set(v___x_5187_, 1, v___y_5185_);
v_tag_5188_ = 1;
struct lean_results_1 _res = {v___x_5187_, v_tag_5188_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg___boxed(lean_object* v_msg_5189_, lean_object* v___y_5190_, lean_object* v___y_5191_, lean_object* v___y_5192_){
_start:
{
lean_object* v_res_5193_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(v_msg_5189_, v___y_5190_, v___y_5191_);
v_res_5193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5193_, 0, _res.v0);
}
lean_dec(v___y_5191_);
lean_dec_ref(v___y_5190_);
return v_res_5193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(lean_object* v_ref_5194_, lean_object* v_msg_5195_, lean_object* v___y_5196_, lean_object* v___y_5197_){
_start:
{
lean_object* v_toCold_5199_; lean_object* v_currRecDepth_5200_; lean_object* v_ref_5201_; uint16_t v_optionFlags_5202_; uint8_t v_suppressElabErrors_5203_; uint8_t v_checkDeprecated_5204_; uint8_t v_isRecordingDeps_5205_; lean_object* v_ref_5206_; lean_object* v___x_5207_; lean_object* v___y_5208_; uint8_t v___y_5209_; 
v_toCold_5199_ = lean_ctor_get(v___y_5196_, 0);
v_currRecDepth_5200_ = lean_ctor_get(v___y_5196_, 1);
v_ref_5201_ = lean_ctor_get(v___y_5196_, 2);
v_optionFlags_5202_ = lean_ctor_get_uint16(v___y_5196_, sizeof(void*)*3);
v_suppressElabErrors_5203_ = lean_ctor_get_uint8(v___y_5196_, sizeof(void*)*3 + 2);
v_checkDeprecated_5204_ = lean_ctor_get_uint8(v___y_5196_, sizeof(void*)*3 + 3);
v_isRecordingDeps_5205_ = lean_ctor_get_uint8(v___y_5196_, sizeof(void*)*3 + 4);
v_ref_5206_ = l_Lean_replaceRef(v_ref_5194_, v_ref_5201_);
lean_inc(v_currRecDepth_5200_);
lean_inc_ref(v_toCold_5199_);
v___x_5207_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_5207_, 0, v_toCold_5199_);
lean_ctor_set(v___x_5207_, 1, v_currRecDepth_5200_);
lean_ctor_set(v___x_5207_, 2, v_ref_5206_);
lean_ctor_set_uint16(v___x_5207_, sizeof(void*)*3, v_optionFlags_5202_);
lean_ctor_set_uint8(v___x_5207_, sizeof(void*)*3 + 2, v_suppressElabErrors_5203_);
lean_ctor_set_uint8(v___x_5207_, sizeof(void*)*3 + 3, v_checkDeprecated_5204_);
lean_ctor_set_uint8(v___x_5207_, sizeof(void*)*3 + 4, v_isRecordingDeps_5205_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(v_msg_5195_, v___x_5207_, v___y_5197_);
v___y_5208_ = _res.v0;
v___y_5209_ = _res.v1;
}
lean_dec_ref_known(v___x_5207_, 3);
struct lean_results_1 _res = {v___y_5208_, v___y_5209_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg___boxed(lean_object* v_ref_5210_, lean_object* v_msg_5211_, lean_object* v___y_5212_, lean_object* v___y_5213_, lean_object* v___y_5214_){
_start:
{
lean_object* v_res_5215_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(v_ref_5210_, v_msg_5211_, v___y_5212_, v___y_5213_);
v_res_5215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5215_, 0, _res.v0);
}
lean_dec(v___y_5213_);
lean_dec_ref(v___y_5212_);
lean_dec(v_ref_5210_);
return v_res_5215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_ref_5216_, lean_object* v_msg_5217_, lean_object* v_declHint_5218_, lean_object* v___y_5219_, lean_object* v___y_5220_){
_start:
{
lean_object* v___y_5222_; uint8_t v___y_5223_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_5217_, v_declHint_5218_, v___y_5219_, v___y_5220_);
v___y_5222_ = _res.v0;
v___y_5223_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(v_ref_5216_, v___y_5222_, v___y_5219_, v___y_5220_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_ref_5226_, lean_object* v_msg_5227_, lean_object* v_declHint_5228_, lean_object* v___y_5229_, lean_object* v___y_5230_, lean_object* v___y_5231_){
_start:
{
lean_object* v_res_5232_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_ref_5226_, v_msg_5227_, v_declHint_5228_, v___y_5229_, v___y_5230_);
v_res_5232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5232_, 0, _res.v0);
}
lean_dec(v___y_5230_);
lean_dec_ref(v___y_5229_);
lean_dec(v_ref_5226_);
return v_res_5232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_ref_5233_, lean_object* v_constName_5234_, lean_object* v___y_5235_, lean_object* v___y_5236_){
_start:
{
lean_object* v___x_5238_; uint8_t v___x_5239_; lean_object* v___x_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; lean_object* v___x_5243_; 
v___x_5238_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1);
v___x_5239_ = 0;
lean_inc(v_constName_5234_);
v___x_5240_ = l_Lean_MessageData_ofConstName(v_constName_5234_, v___x_5239_);
v___x_5241_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5241_, 0, v___x_5238_);
lean_ctor_set(v___x_5241_, 1, v___x_5240_);
v___x_5242_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_5243_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5243_, 0, v___x_5241_);
lean_ctor_set(v___x_5243_, 1, v___x_5242_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_ref_5233_, v___x_5243_, v_constName_5234_, v___y_5235_, v___y_5236_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object* v_ref_5246_, lean_object* v_constName_5247_, lean_object* v___y_5248_, lean_object* v___y_5249_, lean_object* v___y_5250_){
_start:
{
lean_object* v_res_5251_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(v_ref_5246_, v_constName_5247_, v___y_5248_, v___y_5249_);
v_res_5251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5251_, 0, _res.v0);
}
lean_dec(v___y_5249_);
lean_dec_ref(v___y_5248_);
lean_dec(v_ref_5246_);
return v_res_5251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(lean_object* v_constName_5252_, lean_object* v___y_5253_, lean_object* v___y_5254_){
_start:
{
lean_object* v_ref_5256_; 
v_ref_5256_ = lean_ctor_get(v___y_5253_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(v_ref_5256_, v_constName_5252_, v___y_5253_, v___y_5254_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_constName_5259_, lean_object* v___y_5260_, lean_object* v___y_5261_, lean_object* v___y_5262_){
_start:
{
lean_object* v_res_5263_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_constName_5259_, v___y_5260_, v___y_5261_);
v_res_5263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5263_, 0, _res.v0);
}
lean_dec(v___y_5261_);
lean_dec_ref(v___y_5260_);
return v_res_5263_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_constName_5264_, lean_object* v___y_5265_, lean_object* v___y_5266_){
_start:
{
lean_object* v___x_5268_; lean_object* v_env_5269_; uint8_t v___x_5270_; lean_object* v___x_5271_; 
v___x_5268_ = lean_st_ref_get(v___y_5266_);
v_env_5269_ = lean_ctor_get(v___x_5268_, 0);
lean_inc_ref(v_env_5269_);
lean_dec(v___x_5268_);
v___x_5270_ = 0;
v___x_5271_ = l_Lean_Environment_find_x3f(v_env_5269_, v_constName_5264_, v___x_5270_);
lean_dec_ref(v_env_5269_);
if (!lean_is_scalar(v___x_5271_))
{
lean_object* v_val_5274_; uint8_t v_tag_5275_; 
lean_dec(v_constName_5264_);
v_val_5274_ = lean_ctor_get(v___x_5271_, 0);
lean_inc(v_val_5274_);
lean_dec_ref_known(v___x_5271_, 1);
v_tag_5275_ = 0;
struct lean_results_1 _res = {v_val_5274_, v_tag_5275_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_constName_5264_, v___y_5265_, v___y_5266_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_constName_5276_, lean_object* v___y_5277_, lean_object* v___y_5278_, lean_object* v___y_5279_){
_start:
{
lean_object* v_res_5280_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0(v_constName_5276_, v___y_5277_, v___y_5278_);
v_res_5280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5280_, 0, _res.v0);
}
lean_dec(v___y_5278_);
lean_dec_ref(v___y_5277_);
return v_res_5280_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0(lean_object* v_declName_5281_, lean_object* v___y_5282_, lean_object* v___y_5283_){
_start:
{
lean_object* v___y_5285_; uint8_t v___y_5286_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0(v_declName_5281_, v___y_5282_, v___y_5283_);
v___y_5285_ = _res.v0;
v___y_5286_ = _res.v1;
}
if (v___y_5286_ == 0)
{
if (lean_obj_tag(v___y_5285_) == 5)
{
lean_object* v_val_5287_; uint8_t v_hasLargeElim_5288_; uint8_t v_tag_5289_; lean_object* v___x_5290_; 
v_val_5287_ = lean_ctor_get(v___y_5285_, 0);
lean_inc_ref(v_val_5287_);
lean_dec_ref_known(v___y_5285_, 1);
v_hasLargeElim_5288_ = lean_ctor_get_uint8(v_val_5287_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_5287_);
v_tag_5289_ = 0;
v___x_5290_ = lean_box(v_hasLargeElim_5288_);
struct lean_results_1 _res = {v___x_5290_, v_tag_5289_};
return _res;
}
else
{
uint8_t v___x_5291_; uint8_t v_tag_5292_; lean_object* v___x_5293_; 
lean_dec(v___y_5285_);
v___x_5291_ = 0;
v_tag_5292_ = 0;
v___x_5293_ = lean_box(v___x_5291_);
struct lean_results_1 _res = {v___x_5293_, v_tag_5292_};
return _res;
}
}
else
{
uint8_t v_tag_5294_; 
v_tag_5294_ = 1;
struct lean_results_1 _res = {v___y_5285_, v_tag_5294_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0___boxed(lean_object* v_declName_5295_, lean_object* v___y_5296_, lean_object* v___y_5297_, lean_object* v___y_5298_){
_start:
{
lean_object* v_res_5299_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0(v_declName_5295_, v___y_5296_, v___y_5297_);
v_res_5299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5299_, 0, _res.v0);
}
lean_dec(v___y_5297_);
lean_dec_ref(v___y_5296_);
return v_res_5299_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5302_; lean_object* v___x_5303_; lean_object* v___x_5304_; 
v___x_5302_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_5303_ = lean_unsigned_to_nat(0u);
v___x_5304_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_5304_, 0, v___x_5303_);
lean_ctor_set(v___x_5304_, 1, v___x_5303_);
lean_ctor_set(v___x_5304_, 2, v___x_5303_);
lean_ctor_set(v___x_5304_, 3, v___x_5303_);
lean_ctor_set(v___x_5304_, 4, v___x_5302_);
lean_ctor_set(v___x_5304_, 5, v___x_5302_);
lean_ctor_set(v___x_5304_, 6, v___x_5302_);
lean_ctor_set(v___x_5304_, 7, v___x_5302_);
lean_ctor_set(v___x_5304_, 8, v___x_5302_);
lean_ctor_set(v___x_5304_, 9, v___x_5302_);
lean_ctor_set(v___x_5304_, 10, v___x_5302_);
return v___x_5304_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5305_; lean_object* v___x_5306_; 
v___x_5305_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_5306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5306_, 0, v___x_5305_);
lean_ctor_set(v___x_5306_, 1, v___x_5305_);
return v___x_5306_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5307_; lean_object* v___x_5308_; lean_object* v___x_5309_; 
v___x_5307_ = lean_unsigned_to_nat(0u);
v___x_5308_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_5309_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5309_, 0, v___x_5308_);
lean_ctor_set(v___x_5309_, 1, v___x_5308_);
lean_ctor_set(v___x_5309_, 2, v___x_5307_);
return v___x_5309_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5310_; lean_object* v___x_5311_; lean_object* v___x_5312_; lean_object* v___x_5313_; lean_object* v___x_5314_; lean_object* v___x_5315_; lean_object* v___x_5316_; 
v___x_5310_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
v___x_5311_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6);
v___x_5312_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_5313_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_5314_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_5315_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
v___x_5316_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_5316_, 0, v___x_5315_);
lean_ctor_set(v___x_5316_, 1, v___x_5314_);
lean_ctor_set(v___x_5316_, 2, v___x_5313_);
lean_ctor_set(v___x_5316_, 3, v___x_5314_);
lean_ctor_set(v___x_5316_, 4, v___x_5314_);
lean_ctor_set(v___x_5316_, 5, v___x_5314_);
lean_ctor_set(v___x_5316_, 6, v___x_5312_);
lean_ctor_set(v___x_5316_, 7, v___x_5311_);
lean_ctor_set(v___x_5316_, 8, v___x_5310_);
return v___x_5316_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5317_; lean_object* v___x_5318_; 
v___x_5317_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_5318_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5318_, 0, v___x_5317_);
lean_ctor_set(v___x_5318_, 1, v___x_5317_);
lean_ctor_set(v___x_5318_, 2, v___x_5317_);
lean_ctor_set(v___x_5318_, 3, v___x_5317_);
lean_ctor_set(v___x_5318_, 4, v___x_5317_);
return v___x_5318_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(lean_object* v___x_5319_, lean_object* v_name_5320_, lean_object* v___y_5321_, lean_object* v___y_5322_){
_start:
{
if (lean_obj_tag(v_name_5320_) == 1)
{
lean_object* v_pre_5332_; lean_object* v_str_5333_; lean_object* v___x_5334_; uint8_t v___x_5335_; 
v_pre_5332_ = lean_ctor_get(v_name_5320_, 0);
lean_inc(v_pre_5332_);
v_str_5333_ = lean_ctor_get(v_name_5320_, 1);
v___x_5334_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_5335_ = lean_string_dec_eq(v_str_5333_, v___x_5334_);
if (v___x_5335_ == 0)
{
lean_dec_ref_known(v_name_5320_, 2);
lean_dec(v_pre_5332_);
lean_dec(v___x_5319_);
goto v___jp_5328_;
}
else
{
lean_object* v___x_5336_; lean_object* v_env_5337_; uint8_t v___x_5338_; lean_object* v___x_5339_; 
v___x_5336_ = lean_st_ref_get(v___y_5322_);
v_env_5337_ = lean_ctor_get(v___x_5336_, 0);
lean_inc_ref(v_env_5337_);
lean_dec(v___x_5336_);
v___x_5338_ = 0;
v___x_5339_ = l_Lean_Environment_find_x3f(v_env_5337_, v_pre_5332_, v___x_5338_);
lean_dec_ref(v_env_5337_);
if (lean_obj_tag(v___x_5339_) == 1)
{
lean_object* v_val_5340_; 
v_val_5340_ = lean_ctor_get(v___x_5339_, 0);
lean_inc(v_val_5340_);
lean_dec_ref_known(v___x_5339_, 1);
if (lean_obj_tag(v_val_5340_) == 6)
{
lean_object* v_val_5341_; lean_object* v_induct_5342_; lean_object* v___y_5343_; uint8_t v___y_5344_; 
v_val_5341_ = lean_ctor_get(v_val_5340_, 0);
lean_inc_ref(v_val_5341_);
lean_dec_ref_known(v_val_5340_, 1);
v_induct_5342_ = lean_ctor_get(v_val_5341_, 1);
lean_inc(v_induct_5342_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0(v_induct_5342_, v___y_5321_, v___y_5322_);
v___y_5343_ = _res.v0;
v___y_5344_ = _res.v1;
}
if (v___y_5344_ == 0)
{
uint8_t v___x_5345_; 
v___x_5345_ = lean_unbox(v___y_5343_);
if (v___x_5345_ == 0)
{
lean_dec_ref(v_val_5341_);
lean_dec(v_pre_5332_);
lean_dec_ref_known(v_name_5320_, 2);
lean_dec(v___x_5319_);
struct lean_results_1 _res = {v___y_5343_, v___y_5344_};
return _res;
}
else
{
uint8_t v___x_5346_; uint8_t v___x_5347_; uint8_t v___x_5348_; lean_object* v___x_5349_; uint8_t v___x_5350_; uint8_t v___x_5351_; uint8_t v___x_5352_; uint8_t v___x_5353_; uint8_t v___x_5354_; uint8_t v___x_5355_; uint8_t v___x_5356_; uint8_t v___x_5357_; uint8_t v___x_5358_; uint8_t v___x_5359_; uint8_t v___x_5360_; uint64_t v___x_5361_; lean_object* v___x_5362_; lean_object* v___x_5363_; lean_object* v___x_5364_; lean_object* v___x_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; lean_object* v___x_5368_; lean_object* v___x_5369_; lean_object* v___x_5370_; lean_object* v___x_5371_; lean_object* v___x_5372_; lean_object* v___x_5373_; uint8_t v_a_5375_; lean_object* v___y_5379_; uint8_t v___y_5380_; 
v___x_5346_ = 1;
v___x_5347_ = 0;
v___x_5348_ = 2;
v___x_5349_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_5349_, 0, v___x_5338_);
lean_ctor_set_uint8(v___x_5349_, 1, v___x_5338_);
lean_ctor_set_uint8(v___x_5349_, 2, v___x_5338_);
lean_ctor_set_uint8(v___x_5349_, 3, v___x_5338_);
lean_ctor_set_uint8(v___x_5349_, 4, v___x_5338_);
v___x_5350_ = lean_unbox(v___y_5343_);
lean_ctor_set_uint8(v___x_5349_, 5, v___x_5350_);
v___x_5351_ = lean_unbox(v___y_5343_);
lean_ctor_set_uint8(v___x_5349_, 6, v___x_5351_);
lean_ctor_set_uint8(v___x_5349_, 7, v___x_5338_);
v___x_5352_ = lean_unbox(v___y_5343_);
lean_ctor_set_uint8(v___x_5349_, 8, v___x_5352_);
lean_ctor_set_uint8(v___x_5349_, 9, v___x_5346_);
lean_ctor_set_uint8(v___x_5349_, 10, v___x_5347_);
v___x_5353_ = lean_unbox(v___y_5343_);
lean_ctor_set_uint8(v___x_5349_, 11, v___x_5353_);
v___x_5354_ = lean_unbox(v___y_5343_);
lean_ctor_set_uint8(v___x_5349_, 12, v___x_5354_);
v___x_5355_ = lean_unbox(v___y_5343_);
lean_ctor_set_uint8(v___x_5349_, 13, v___x_5355_);
lean_ctor_set_uint8(v___x_5349_, 14, v___x_5348_);
v___x_5356_ = lean_unbox(v___y_5343_);
lean_ctor_set_uint8(v___x_5349_, 15, v___x_5356_);
v___x_5357_ = lean_unbox(v___y_5343_);
lean_ctor_set_uint8(v___x_5349_, 16, v___x_5357_);
v___x_5358_ = lean_unbox(v___y_5343_);
lean_ctor_set_uint8(v___x_5349_, 17, v___x_5358_);
v___x_5359_ = lean_unbox(v___y_5343_);
lean_ctor_set_uint8(v___x_5349_, 18, v___x_5359_);
lean_ctor_set_uint8(v___x_5349_, 19, v___x_5338_);
v___x_5360_ = lean_unbox(v___y_5343_);
lean_dec(v___y_5343_);
lean_ctor_set_uint8(v___x_5349_, 20, v___x_5360_);
v___x_5361_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_5349_);
v___x_5362_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_5362_, 0, v___x_5349_);
lean_ctor_set_uint64(v___x_5362_, sizeof(void*)*1, v___x_5361_);
v___x_5363_ = lean_unsigned_to_nat(0u);
v___x_5364_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3);
v___x_5365_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_5366_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_));
v___x_5367_ = lean_box(0);
lean_inc(v___x_5319_);
v___x_5368_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_5368_, 0, v___x_5362_);
lean_ctor_set(v___x_5368_, 1, v___x_5319_);
lean_ctor_set(v___x_5368_, 2, v___x_5365_);
lean_ctor_set(v___x_5368_, 3, v___x_5366_);
lean_ctor_set(v___x_5368_, 4, v___x_5367_);
lean_ctor_set(v___x_5368_, 5, v___x_5363_);
lean_ctor_set(v___x_5368_, 6, v___x_5367_);
lean_ctor_set_uint8(v___x_5368_, sizeof(void*)*7, v___x_5338_);
lean_ctor_set_uint8(v___x_5368_, sizeof(void*)*7 + 1, v___x_5338_);
lean_ctor_set_uint8(v___x_5368_, sizeof(void*)*7 + 2, v___x_5338_);
lean_ctor_set_uint8(v___x_5368_, sizeof(void*)*7 + 3, v___x_5335_);
v___x_5369_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_5370_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_5371_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_5372_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5372_, 0, v___x_5369_);
lean_ctor_set(v___x_5372_, 1, v___x_5370_);
lean_ctor_set(v___x_5372_, 2, v___x_5319_);
lean_ctor_set(v___x_5372_, 3, v___x_5364_);
lean_ctor_set(v___x_5372_, 4, v___x_5371_);
v___x_5373_ = lean_st_mk_ref(v___x_5372_);
lean_inc_ref(v_name_5320_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f(v_name_5320_, v_val_5341_, v___x_5368_, v___x_5373_, v___y_5321_, v___y_5322_);
v___y_5379_ = _res.v0;
v___y_5380_ = _res.v1;
}
if (v___y_5380_ == 0)
{
if (lean_obj_tag(v___y_5379_) == 1)
{
lean_object* v_val_5381_; lean_object* v___x_5382_; lean_object* v___f_5383_; lean_object* v___y_5384_; uint8_t v___y_5385_; 
v_val_5381_ = lean_ctor_get(v___y_5379_, 0);
lean_inc(v_val_5381_);
lean_dec_ref_known(v___y_5379_, 1);
v___x_5382_ = lean_box(v___x_5338_);
v___f_5383_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed), 7, 2);
lean_closure_set(v___f_5383_, 0, v_val_5381_);
lean_closure_set(v___f_5383_, 1, v___x_5382_);
{
struct lean_results_1 _res = l_Lean_Meta_realizeConst(v_pre_5332_, v_name_5320_, v___f_5383_, v___x_5368_, v___x_5373_, v___y_5321_, v___y_5322_);
v___y_5384_ = _res.v0;
v___y_5385_ = _res.v1;
}
lean_dec_ref_known(v___x_5368_, 7);
if (v___y_5385_ == 0)
{
lean_dec(v___y_5384_);
v_a_5375_ = v___x_5335_;
goto v___jp_5374_;
}
else
{
uint8_t v_tag_5386_; 
lean_dec(v___x_5373_);
v_tag_5386_ = 1;
struct lean_results_1 _res = {v___y_5384_, v_tag_5386_};
return _res;
}
}
else
{
lean_dec(v___y_5379_);
lean_dec_ref_known(v___x_5368_, 7);
lean_dec(v_pre_5332_);
lean_dec_ref_known(v_name_5320_, 2);
v_a_5375_ = v___x_5338_;
goto v___jp_5374_;
}
}
else
{
uint8_t v_tag_5387_; 
lean_dec(v___x_5373_);
lean_dec_ref_known(v___x_5368_, 7);
lean_dec(v_pre_5332_);
lean_dec_ref_known(v_name_5320_, 2);
v_tag_5387_ = 1;
struct lean_results_1 _res = {v___y_5379_, v_tag_5387_};
return _res;
}
v___jp_5374_:
{
lean_object* v___x_5376_; uint8_t v_tag_5377_; lean_object* v___x_5378_; 
v___x_5376_ = lean_st_ref_get(v___x_5373_);
lean_dec(v___x_5373_);
lean_dec(v___x_5376_);
v_tag_5377_ = 0;
v___x_5378_ = lean_box(v_a_5375_);
struct lean_results_1 _res = {v___x_5378_, v_tag_5377_};
return _res;
}
}
}
else
{
lean_dec_ref(v_val_5341_);
lean_dec(v_pre_5332_);
lean_dec_ref_known(v_name_5320_, 2);
lean_dec(v___x_5319_);
struct lean_results_1 _res = {v___y_5343_, v___y_5344_};
return _res;
}
}
else
{
lean_dec(v_val_5340_);
lean_dec_ref_known(v_name_5320_, 2);
lean_dec(v_pre_5332_);
lean_dec(v___x_5319_);
goto v___jp_5324_;
}
}
else
{
lean_dec(v___x_5339_);
lean_dec(v_pre_5332_);
lean_dec_ref_known(v_name_5320_, 2);
lean_dec(v___x_5319_);
goto v___jp_5324_;
}
}
}
else
{
lean_dec(v_name_5320_);
lean_dec(v___x_5319_);
goto v___jp_5328_;
}
v___jp_5324_:
{
uint8_t v___x_5325_; uint8_t v_tag_5326_; lean_object* v___x_5327_; 
v___x_5325_ = 0;
v_tag_5326_ = 0;
v___x_5327_ = lean_box(v___x_5325_);
struct lean_results_1 _res = {v___x_5327_, v_tag_5326_};
return _res;
}
v___jp_5328_:
{
uint8_t v___x_5329_; uint8_t v_tag_5330_; lean_object* v___x_5331_; 
v___x_5329_ = 0;
v_tag_5330_ = 0;
v___x_5331_ = lean_box(v___x_5329_);
struct lean_results_1 _res = {v___x_5331_, v_tag_5330_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object* v___x_5388_, lean_object* v_name_5389_, lean_object* v___y_5390_, lean_object* v___y_5391_, lean_object* v___y_5392_){
_start:
{
lean_object* v_res_5393_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(v___x_5388_, v_name_5389_, v___y_5390_, v___y_5391_);
v_res_5393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5393_, 0, _res.v0);
}
lean_dec(v___y_5391_);
lean_dec_ref(v___y_5390_);
return v_res_5393_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_5397_; 
v___f_5397_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_));
return l_Lean_registerReservedNameAction(v___f_5397_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object* v_a_5400_){
_start:
{
lean_object* v_res_5401_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_();
v_res_5401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5401_, 0, _res.v0);
}
return v_res_5401_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2(lean_object* v_00_u03b1_5402_, lean_object* v_constName_5403_, lean_object* v___y_5404_, lean_object* v___y_5405_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_constName_5403_, v___y_5404_, v___y_5405_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_5409_, lean_object* v_constName_5410_, lean_object* v___y_5411_, lean_object* v___y_5412_, lean_object* v___y_5413_){
_start:
{
lean_object* v_res_5414_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2(v_00_u03b1_5409_, v_constName_5410_, v___y_5411_, v___y_5412_);
v_res_5414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5414_, 0, _res.v0);
}
lean_dec(v___y_5412_);
lean_dec_ref(v___y_5411_);
return v_res_5414_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b1_5415_, lean_object* v_ref_5416_, lean_object* v_constName_5417_, lean_object* v___y_5418_, lean_object* v___y_5419_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(v_ref_5416_, v_constName_5417_, v___y_5418_, v___y_5419_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_00_u03b1_5423_, lean_object* v_ref_5424_, lean_object* v_constName_5425_, lean_object* v___y_5426_, lean_object* v___y_5427_, lean_object* v___y_5428_){
_start:
{
lean_object* v_res_5429_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3(v_00_u03b1_5423_, v_ref_5424_, v_constName_5425_, v___y_5426_, v___y_5427_);
v_res_5429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5429_, 0, _res.v0);
}
lean_dec(v___y_5427_);
lean_dec_ref(v___y_5426_);
lean_dec(v_ref_5424_);
return v_res_5429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b1_5430_, lean_object* v_ref_5431_, lean_object* v_msg_5432_, lean_object* v_declHint_5433_, lean_object* v___y_5434_, lean_object* v___y_5435_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_ref_5431_, v_msg_5432_, v_declHint_5433_, v___y_5434_, v___y_5435_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___boxed(lean_object* v_00_u03b1_5439_, lean_object* v_ref_5440_, lean_object* v_msg_5441_, lean_object* v_declHint_5442_, lean_object* v___y_5443_, lean_object* v___y_5444_, lean_object* v___y_5445_){
_start:
{
lean_object* v_res_5446_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4(v_00_u03b1_5439_, v_ref_5440_, v_msg_5441_, v_declHint_5442_, v___y_5443_, v___y_5444_);
v_res_5446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5446_, 0, _res.v0);
}
lean_dec(v___y_5444_);
lean_dec_ref(v___y_5443_);
lean_dec(v_ref_5440_);
return v_res_5446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6(lean_object* v_msg_5447_, lean_object* v_declHint_5448_, lean_object* v___y_5449_, lean_object* v___y_5450_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(v_msg_5447_, v_declHint_5448_, v___y_5450_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___boxed(lean_object* v_msg_5454_, lean_object* v_declHint_5455_, lean_object* v___y_5456_, lean_object* v___y_5457_, lean_object* v___y_5458_){
_start:
{
lean_object* v_res_5459_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6(v_msg_5454_, v_declHint_5455_, v___y_5456_, v___y_5457_);
v_res_5459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5459_, 0, _res.v0);
}
lean_dec(v___y_5457_);
lean_dec_ref(v___y_5456_);
return v_res_5459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6(lean_object* v_00_u03b1_5460_, lean_object* v_ref_5461_, lean_object* v_msg_5462_, lean_object* v___y_5463_, lean_object* v___y_5464_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(v_ref_5461_, v_msg_5462_, v___y_5463_, v___y_5464_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___boxed(lean_object* v_00_u03b1_5468_, lean_object* v_ref_5469_, lean_object* v_msg_5470_, lean_object* v___y_5471_, lean_object* v___y_5472_, lean_object* v___y_5473_){
_start:
{
lean_object* v_res_5474_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6(v_00_u03b1_5468_, v_ref_5469_, v_msg_5470_, v___y_5471_, v___y_5472_);
v_res_5474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5474_, 0, _res.v0);
}
lean_dec(v___y_5472_);
lean_dec_ref(v___y_5471_);
lean_dec(v_ref_5469_);
return v_res_5474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8(lean_object* v_00_u03b1_5475_, lean_object* v_msg_5476_, lean_object* v___y_5477_, lean_object* v___y_5478_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(v_msg_5476_, v___y_5477_, v___y_5478_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___boxed(lean_object* v_00_u03b1_5482_, lean_object* v_msg_5483_, lean_object* v___y_5484_, lean_object* v___y_5485_, lean_object* v___y_5486_){
_start:
{
lean_object* v_res_5487_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8(v_00_u03b1_5482_, v_msg_5483_, v___y_5484_, v___y_5485_);
v_res_5487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5487_, 0, _res.v0);
}
lean_dec(v___y_5485_);
lean_dec_ref(v___y_5484_);
return v_res_5487_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_SameCtorUtils(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Attr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Injective(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_SameCtorUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_genInjectivity = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_genInjectivity);
lean_dec_ref(res);
res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Injective(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
lean_object* initialize_Lean_Meta_SameCtorUtils(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Attr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Injective(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_SameCtorUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Injective(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Injective(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Injective(builtin);
}
#ifdef __cplusplus
}
#endif
