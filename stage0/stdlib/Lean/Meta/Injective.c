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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_IO_CancelToken_isSet(lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Meta_mkAndIntroN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Meta_mkNoConfusion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_io_mono_nanos_now();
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
lean_object* l_Lean_Meta_addSimpTheorem(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_Meta_introSubstEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_applyN(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Meta_occursOrInType(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isArrow(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_mkArrowN(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
lean_object* l_Lean_MVarId_intros(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_splitAndCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_assumptionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
lean_object* l_Lean_Meta_realizeConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_registerReservedNameAction(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerReservedNamePredicate(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_Meta_isInductivePredicate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___lam__1(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg();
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
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2;
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_elimOptParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_elimOptParam___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_elimOptParam___closed__0 = (const lean_object*)&l_Lean_Meta_elimOptParam___closed__0_value;
static const lean_closure_object l_Lean_Meta_elimOptParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_elimOptParam___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_elimOptParam___closed__1 = (const lean_object*)&l_Lean_Meta_elimOptParam___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0;
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "generating `"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1;
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__2 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "propIntro"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(189, 136, 38, 165, 207, 169, 133, 34)}};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unexpected constructor type for `"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_genInjectivity;
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__1(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_mkInjectiveTheorems___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkInjectiveTheorems___closed__0;
static lean_once_cell_t l_Lean_Meta_mkInjectiveTheorems___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkInjectiveTheorems___closed__1;
static const lean_array_object l_Lean_Meta_mkInjectiveTheorems___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_mkInjectiveTheorems___closed__2 = (const lean_object*)&l_Lean_Meta_mkInjectiveTheorems___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_getCtorAppIndices_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0_value)}};
static const lean_object* l_Lean_Meta_getCtorAppIndices_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_getCtorAppIndices_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_getCtorAppIndices_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getCtorAppIndices_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "failed to generate heterogeneous injectivity theorem for `"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "noConfusion"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hinj"};
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0 = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkHInjectiveTheoremNameFor(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___lam__0(lean_object* v_e_51_, lean_object* v___y_52_, lean_object* v___y_53_){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; uint8_t v___x_57_; 
v___x_55_ = ((lean_object*)(l_Lean_Meta_elimOptParam___lam__0___closed__1));
v___x_56_ = lean_unsigned_to_nat(2u);
v___x_57_ = l_Lean_Expr_isAppOfArity(v_e_51_, v___x_55_, v___x_56_);
if (v___x_57_ == 0)
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = ((lean_object*)(l_Lean_Meta_elimOptParam___lam__0___closed__2));
v___x_59_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_59_, 0, v___x_58_);
return v___x_59_;
}
else
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_60_ = l_Lean_Expr_getAppNumArgs(v_e_51_);
v___x_61_ = lean_unsigned_to_nat(1u);
v___x_62_ = lean_nat_sub(v___x_60_, v___x_61_);
lean_dec(v___x_60_);
v___x_63_ = l_Lean_Expr_getRevArg_x21(v_e_51_, v___x_62_);
v___x_64_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
v___x_65_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_65_, 0, v___x_64_);
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___lam__0___boxed(lean_object* v_e_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_Lean_Meta_elimOptParam___lam__0(v_e_66_, v___y_67_, v___y_68_);
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
lean_dec_ref(v_e_66_);
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___lam__1(lean_object* v_e_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_75_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_75_, 0, v_e_71_);
v___x_76_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___lam__1___boxed(lean_object* v_e_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l_Lean_Meta_elimOptParam___lam__1(v_e_77_, v___y_78_, v___y_79_);
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
return v_res_81_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___redArg(lean_object* v_a_82_, lean_object* v_x_83_){
_start:
{
if (lean_obj_tag(v_x_83_) == 0)
{
uint8_t v___x_84_; 
v___x_84_ = 0;
return v___x_84_;
}
else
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
if (lean_obj_tag(v_x_94_) == 0)
{
return v_x_93_;
}
else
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
lean_object* v_es_126_; lean_object* v___x_127_; lean_object* v_source_128_; lean_object* v_target_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v_es_126_ = lean_array_fget(v_source_122_, v_i_121_);
v___x_127_ = lean_box(0);
v_source_128_ = lean_array_fset(v_source_122_, v_i_121_, v___x_127_);
v_target_129_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_target_123_, v_es_126_);
v___x_130_ = lean_unsigned_to_nat(1u);
v___x_131_ = lean_nat_add(v_i_121_, v___x_130_);
lean_dec(v_i_121_);
v_i_121_ = v___x_131_;
v_source_122_ = v_source_128_;
v_target_123_ = v_target_129_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10___redArg(lean_object* v_data_133_){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v_nbuckets_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_134_ = lean_array_get_size(v_data_133_);
v___x_135_ = lean_unsigned_to_nat(2u);
v_nbuckets_136_ = lean_nat_mul(v___x_134_, v___x_135_);
v___x_137_ = lean_unsigned_to_nat(0u);
v___x_138_ = lean_box(0);
v___x_139_ = lean_mk_array(v_nbuckets_136_, v___x_138_);
v___x_140_ = lean_array_propagate_mark(v_data_133_, v___x_139_);
v___x_141_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v___x_137_, v_data_133_, v___x_140_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11___redArg(lean_object* v_a_142_, lean_object* v_b_143_, lean_object* v_x_144_){
_start:
{
if (lean_obj_tag(v_x_144_) == 0)
{
lean_dec(v_b_143_);
lean_dec_ref(v_a_142_);
return v_x_144_;
}
else
{
lean_object* v_key_145_; lean_object* v_value_146_; lean_object* v_tail_147_; lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_159_; 
v_key_145_ = lean_ctor_get(v_x_144_, 0);
v_value_146_ = lean_ctor_get(v_x_144_, 1);
v_tail_147_ = lean_ctor_get(v_x_144_, 2);
v_isSharedCheck_159_ = !lean_is_exclusive(v_x_144_);
if (v_isSharedCheck_159_ == 0)
{
v___x_149_ = v_x_144_;
v_isShared_150_ = v_isSharedCheck_159_;
goto v_resetjp_148_;
}
else
{
lean_inc(v_tail_147_);
lean_inc(v_value_146_);
lean_inc(v_key_145_);
lean_dec(v_x_144_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_159_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
uint8_t v___x_151_; 
v___x_151_ = l_Lean_ExprStructEq_beq(v_key_145_, v_a_142_);
if (v___x_151_ == 0)
{
lean_object* v___x_152_; lean_object* v___x_154_; 
v___x_152_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11___redArg(v_a_142_, v_b_143_, v_tail_147_);
if (v_isShared_150_ == 0)
{
lean_ctor_set(v___x_149_, 2, v___x_152_);
v___x_154_ = v___x_149_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_key_145_);
lean_ctor_set(v_reuseFailAlloc_155_, 1, v_value_146_);
lean_ctor_set(v_reuseFailAlloc_155_, 2, v___x_152_);
v___x_154_ = v_reuseFailAlloc_155_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
return v___x_154_;
}
}
else
{
lean_object* v___x_157_; 
lean_dec(v_value_146_);
lean_dec(v_key_145_);
if (v_isShared_150_ == 0)
{
lean_ctor_set(v___x_149_, 1, v_b_143_);
lean_ctor_set(v___x_149_, 0, v_a_142_);
v___x_157_ = v___x_149_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_158_; 
v_reuseFailAlloc_158_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_158_, 0, v_a_142_);
lean_ctor_set(v_reuseFailAlloc_158_, 1, v_b_143_);
lean_ctor_set(v_reuseFailAlloc_158_, 2, v_tail_147_);
v___x_157_ = v_reuseFailAlloc_158_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
return v___x_157_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5___redArg(lean_object* v_m_160_, lean_object* v_a_161_, lean_object* v_b_162_){
_start:
{
lean_object* v_size_163_; lean_object* v_buckets_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_207_; 
v_size_163_ = lean_ctor_get(v_m_160_, 0);
v_buckets_164_ = lean_ctor_get(v_m_160_, 1);
v_isSharedCheck_207_ = !lean_is_exclusive(v_m_160_);
if (v_isSharedCheck_207_ == 0)
{
v___x_166_ = v_m_160_;
v_isShared_167_ = v_isSharedCheck_207_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_buckets_164_);
lean_inc(v_size_163_);
lean_dec(v_m_160_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_207_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_168_; uint64_t v___x_169_; uint64_t v___x_170_; uint64_t v___x_171_; uint64_t v_fold_172_; uint64_t v___x_173_; uint64_t v___x_174_; uint64_t v___x_175_; size_t v___x_176_; size_t v___x_177_; size_t v___x_178_; size_t v___x_179_; size_t v___x_180_; lean_object* v_bkt_181_; uint8_t v___x_182_; 
v___x_168_ = lean_array_get_size(v_buckets_164_);
v___x_169_ = l_Lean_ExprStructEq_hash(v_a_161_);
v___x_170_ = 32ULL;
v___x_171_ = lean_uint64_shift_right(v___x_169_, v___x_170_);
v_fold_172_ = lean_uint64_xor(v___x_169_, v___x_171_);
v___x_173_ = 16ULL;
v___x_174_ = lean_uint64_shift_right(v_fold_172_, v___x_173_);
v___x_175_ = lean_uint64_xor(v_fold_172_, v___x_174_);
v___x_176_ = lean_uint64_to_usize(v___x_175_);
v___x_177_ = lean_usize_of_nat(v___x_168_);
v___x_178_ = ((size_t)1ULL);
v___x_179_ = lean_usize_sub(v___x_177_, v___x_178_);
v___x_180_ = lean_usize_land(v___x_176_, v___x_179_);
v_bkt_181_ = lean_array_uget_borrowed(v_buckets_164_, v___x_180_);
v___x_182_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___redArg(v_a_161_, v_bkt_181_);
if (v___x_182_ == 0)
{
lean_object* v___x_183_; lean_object* v_size_x27_184_; lean_object* v___x_185_; lean_object* v_buckets_x27_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; uint8_t v___x_192_; 
v___x_183_ = lean_unsigned_to_nat(1u);
v_size_x27_184_ = lean_nat_add(v_size_163_, v___x_183_);
lean_dec(v_size_163_);
lean_inc(v_bkt_181_);
v___x_185_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_185_, 0, v_a_161_);
lean_ctor_set(v___x_185_, 1, v_b_162_);
lean_ctor_set(v___x_185_, 2, v_bkt_181_);
v_buckets_x27_186_ = lean_array_uset(v_buckets_164_, v___x_180_, v___x_185_);
v___x_187_ = lean_unsigned_to_nat(4u);
v___x_188_ = lean_nat_mul(v_size_x27_184_, v___x_187_);
v___x_189_ = lean_unsigned_to_nat(3u);
v___x_190_ = lean_nat_div(v___x_188_, v___x_189_);
lean_dec(v___x_188_);
v___x_191_ = lean_array_get_size(v_buckets_x27_186_);
v___x_192_ = lean_nat_dec_le(v___x_190_, v___x_191_);
lean_dec(v___x_190_);
if (v___x_192_ == 0)
{
lean_object* v_val_193_; lean_object* v___x_195_; 
v_val_193_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10___redArg(v_buckets_x27_186_);
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 1, v_val_193_);
lean_ctor_set(v___x_166_, 0, v_size_x27_184_);
v___x_195_ = v___x_166_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_size_x27_184_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v_val_193_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
return v___x_195_;
}
}
else
{
lean_object* v___x_198_; 
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 1, v_buckets_x27_186_);
lean_ctor_set(v___x_166_, 0, v_size_x27_184_);
v___x_198_ = v___x_166_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v_size_x27_184_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v_buckets_x27_186_);
v___x_198_ = v_reuseFailAlloc_199_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
return v___x_198_;
}
}
}
else
{
lean_object* v___x_200_; lean_object* v_buckets_x27_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_205_; 
lean_inc(v_bkt_181_);
v___x_200_ = lean_box(0);
v_buckets_x27_201_ = lean_array_uset(v_buckets_164_, v___x_180_, v___x_200_);
v___x_202_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11___redArg(v_a_161_, v_b_162_, v_bkt_181_);
v___x_203_ = lean_array_uset(v_buckets_x27_201_, v___x_180_, v___x_202_);
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 1, v___x_203_);
v___x_205_ = v___x_166_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v_size_163_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__2(lean_object* v_a_208_, lean_object* v_e_209_, lean_object* v_a_210_){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_212_ = lean_st_ref_take(v_a_208_);
v___x_213_ = lean_box(0);
v___x_214_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5___redArg(v___x_212_, v_e_209_, v_a_210_);
v___x_215_ = lean_st_ref_put(v_a_208_, v___x_214_);
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__2___boxed(lean_object* v_a_216_, lean_object* v_e_217_, lean_object* v_a_218_, lean_object* v___y_219_){
_start:
{
lean_object* v_res_220_; 
v_res_220_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__2(v_a_216_, v_e_217_, v_a_218_);
lean_dec(v_a_216_);
return v_res_220_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_221_, lean_object* v_x_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = lean_apply_1(v_x_222_, lean_box(0));
v___x_227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_227_, 0, v___x_226_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_228_, lean_object* v_x_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(v_00_u03b1_228_, v_x_229_, v___y_230_, v___y_231_);
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
return v_res_233_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_234_ = lean_box(0);
v___x_235_ = l_Lean_interruptExceptionId;
v___x_236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_236_, 0, v___x_235_);
lean_ctor_set(v___x_236_, 1, v___x_234_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0);
v___x_239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object* v___y_240_){
_start:
{
lean_object* v_res_241_; 
v_res_241_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg();
return v_res_241_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_247_ = l_Lean_maxRecDepthErrorMessage;
v___x_248_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_248_, 0, v___x_247_);
return v___x_248_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__3);
v___x_250_ = l_Lean_MessageData_ofFormat(v___x_249_);
return v___x_250_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_251_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4);
v___x_252_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__2));
v___x_253_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_253_, 0, v___x_252_);
lean_ctor_set(v___x_253_, 1, v___x_251_);
return v___x_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(lean_object* v_ref_254_){
_start:
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_256_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_257_, 0, v_ref_254_);
lean_ctor_set(v___x_257_, 1, v___x_256_);
v___x_258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_258_, 0, v___x_257_);
return v___x_258_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object* v_ref_259_, lean_object* v___y_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_259_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(lean_object* v_x_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v___y_268_; lean_object* v___y_278_; uint16_t v___y_279_; uint8_t v___y_280_; lean_object* v___y_281_; lean_object* v___y_282_; uint8_t v___y_283_; uint8_t v___y_284_; lean_object* v_toCold_289_; lean_object* v_currRecDepth_290_; lean_object* v_ref_291_; uint16_t v_optionFlags_292_; uint8_t v_suppressElabErrors_293_; uint8_t v_checkDeprecated_294_; uint8_t v_isRecordingDeps_295_; lean_object* v_maxRecDepth_296_; lean_object* v_cancelTk_x3f_297_; 
v_toCold_289_ = lean_ctor_get(v___y_264_, 0);
v_currRecDepth_290_ = lean_ctor_get(v___y_264_, 1);
v_ref_291_ = lean_ctor_get(v___y_264_, 2);
v_optionFlags_292_ = lean_ctor_get_uint16(v___y_264_, sizeof(void*)*3);
v_suppressElabErrors_293_ = lean_ctor_get_uint8(v___y_264_, sizeof(void*)*3 + 2);
v_checkDeprecated_294_ = lean_ctor_get_uint8(v___y_264_, sizeof(void*)*3 + 3);
v_isRecordingDeps_295_ = lean_ctor_get_uint8(v___y_264_, sizeof(void*)*3 + 4);
v_maxRecDepth_296_ = lean_ctor_get(v_toCold_289_, 3);
v_cancelTk_x3f_297_ = lean_ctor_get(v_toCold_289_, 10);
if (lean_obj_tag(v_cancelTk_x3f_297_) == 1)
{
lean_object* v_val_303_; uint8_t v___x_304_; 
v_val_303_ = lean_ctor_get(v_cancelTk_x3f_297_, 0);
v___x_304_ = l_IO_CancelToken_isSet(v_val_303_);
if (v___x_304_ == 0)
{
goto v___jp_298_;
}
else
{
lean_object* v___x_305_; lean_object* v_a_306_; lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_313_; 
lean_dec_ref(v_x_262_);
v___x_305_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg();
v_a_306_ = lean_ctor_get(v___x_305_, 0);
v_isSharedCheck_313_ = !lean_is_exclusive(v___x_305_);
if (v_isSharedCheck_313_ == 0)
{
v___x_308_ = v___x_305_;
v_isShared_309_ = v_isSharedCheck_313_;
goto v_resetjp_307_;
}
else
{
lean_inc(v_a_306_);
lean_dec(v___x_305_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_313_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
lean_object* v___x_311_; 
if (v_isShared_309_ == 0)
{
v___x_311_ = v___x_308_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v_a_306_);
v___x_311_ = v_reuseFailAlloc_312_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
return v___x_311_;
}
}
}
}
else
{
goto v___jp_298_;
}
v___jp_267_:
{
if (lean_obj_tag(v___y_268_) == 0)
{
return v___y_268_;
}
else
{
lean_object* v_a_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_276_; 
v_a_269_ = lean_ctor_get(v___y_268_, 0);
v_isSharedCheck_276_ = !lean_is_exclusive(v___y_268_);
if (v_isSharedCheck_276_ == 0)
{
v___x_271_ = v___y_268_;
v_isShared_272_ = v_isSharedCheck_276_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_a_269_);
lean_dec(v___y_268_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_276_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v___x_274_; 
if (v_isShared_272_ == 0)
{
v___x_274_ = v___x_271_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_275_; 
v_reuseFailAlloc_275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_275_, 0, v_a_269_);
v___x_274_ = v_reuseFailAlloc_275_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
return v___x_274_;
}
}
}
}
v___jp_277_:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_285_ = lean_unsigned_to_nat(1u);
v___x_286_ = lean_nat_add(v___y_281_, v___x_285_);
lean_inc_ref(v___y_282_);
v___x_287_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_287_, 0, v___y_282_);
lean_ctor_set(v___x_287_, 1, v___x_286_);
lean_ctor_set(v___x_287_, 2, v___y_278_);
lean_ctor_set_uint16(v___x_287_, sizeof(void*)*3, v___y_279_);
lean_ctor_set_uint8(v___x_287_, sizeof(void*)*3 + 2, v___y_280_);
lean_ctor_set_uint8(v___x_287_, sizeof(void*)*3 + 3, v___y_284_);
lean_ctor_set_uint8(v___x_287_, sizeof(void*)*3 + 4, v___y_283_);
lean_inc(v___y_265_);
lean_inc(v___y_263_);
v___x_288_ = lean_apply_4(v_x_262_, v___y_263_, v___x_287_, v___y_265_, lean_box(0));
v___y_268_ = v___x_288_;
goto v___jp_267_;
}
v___jp_298_:
{
lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_299_ = lean_unsigned_to_nat(0u);
v___x_300_ = lean_nat_dec_eq(v_maxRecDepth_296_, v___x_299_);
if (v___x_300_ == 0)
{
uint8_t v___x_301_; 
v___x_301_ = lean_nat_dec_eq(v_currRecDepth_290_, v_maxRecDepth_296_);
if (v___x_301_ == 0)
{
lean_inc(v_ref_291_);
v___y_278_ = v_ref_291_;
v___y_279_ = v_optionFlags_292_;
v___y_280_ = v_suppressElabErrors_293_;
v___y_281_ = v_currRecDepth_290_;
v___y_282_ = v_toCold_289_;
v___y_283_ = v_isRecordingDeps_295_;
v___y_284_ = v_checkDeprecated_294_;
goto v___jp_277_;
}
else
{
lean_object* v___x_302_; 
lean_dec_ref(v_x_262_);
lean_inc(v_ref_291_);
v___x_302_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_291_);
v___y_268_ = v___x_302_;
goto v___jp_267_;
}
}
else
{
lean_inc(v_ref_291_);
v___y_278_ = v_ref_291_;
v___y_279_ = v_optionFlags_292_;
v___y_280_ = v_suppressElabErrors_293_;
v___y_281_ = v_currRecDepth_290_;
v___y_282_ = v_toCold_289_;
v___y_283_ = v_isRecordingDeps_295_;
v___y_284_ = v_checkDeprecated_294_;
goto v___jp_277_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(v_x_314_, v___y_315_, v___y_316_, v___y_317_);
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
lean_dec(v___y_315_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_320_, lean_object* v_x_321_){
_start:
{
if (lean_obj_tag(v_x_321_) == 0)
{
lean_object* v___x_322_; 
v___x_322_ = lean_box(0);
return v___x_322_;
}
else
{
lean_object* v_key_323_; lean_object* v_value_324_; lean_object* v_tail_325_; uint8_t v___x_326_; 
v_key_323_ = lean_ctor_get(v_x_321_, 0);
v_value_324_ = lean_ctor_get(v_x_321_, 1);
v_tail_325_ = lean_ctor_get(v_x_321_, 2);
v___x_326_ = l_Lean_ExprStructEq_beq(v_key_323_, v_a_320_);
if (v___x_326_ == 0)
{
v_x_321_ = v_tail_325_;
goto _start;
}
else
{
lean_object* v___x_328_; 
lean_inc(v_value_324_);
v___x_328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_328_, 0, v_value_324_);
return v___x_328_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_329_, lean_object* v_x_330_){
_start:
{
lean_object* v_res_331_; 
v_res_331_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(v_a_329_, v_x_330_);
lean_dec(v_x_330_);
lean_dec_ref(v_a_329_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(lean_object* v_m_332_, lean_object* v_a_333_){
_start:
{
lean_object* v_buckets_334_; lean_object* v___x_335_; uint64_t v___x_336_; uint64_t v___x_337_; uint64_t v___x_338_; uint64_t v_fold_339_; uint64_t v___x_340_; uint64_t v___x_341_; uint64_t v___x_342_; size_t v___x_343_; size_t v___x_344_; size_t v___x_345_; size_t v___x_346_; size_t v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; 
v_buckets_334_ = lean_ctor_get(v_m_332_, 1);
v___x_335_ = lean_array_get_size(v_buckets_334_);
v___x_336_ = l_Lean_ExprStructEq_hash(v_a_333_);
v___x_337_ = 32ULL;
v___x_338_ = lean_uint64_shift_right(v___x_336_, v___x_337_);
v_fold_339_ = lean_uint64_xor(v___x_336_, v___x_338_);
v___x_340_ = 16ULL;
v___x_341_ = lean_uint64_shift_right(v_fold_339_, v___x_340_);
v___x_342_ = lean_uint64_xor(v_fold_339_, v___x_341_);
v___x_343_ = lean_uint64_to_usize(v___x_342_);
v___x_344_ = lean_usize_of_nat(v___x_335_);
v___x_345_ = ((size_t)1ULL);
v___x_346_ = lean_usize_sub(v___x_344_, v___x_345_);
v___x_347_ = lean_usize_land(v___x_343_, v___x_346_);
v___x_348_ = lean_array_uget_borrowed(v_buckets_334_, v___x_347_);
v___x_349_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(v_a_333_, v___x_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_350_, lean_object* v_a_351_){
_start:
{
lean_object* v_res_352_; 
v_res_352_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(v_m_350_, v_a_351_);
lean_dec_ref(v_a_351_);
lean_dec_ref(v_m_350_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3(lean_object* v_pre_354_, lean_object* v_post_355_, size_t v_sz_356_, size_t v_i_357_, lean_object* v_bs_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_){
_start:
{
uint8_t v___x_363_; 
v___x_363_ = lean_usize_dec_lt(v_i_357_, v_sz_356_);
if (v___x_363_ == 0)
{
lean_object* v___x_364_; 
lean_dec_ref(v_post_355_);
lean_dec_ref(v_pre_354_);
v___x_364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_364_, 0, v_bs_358_);
return v___x_364_;
}
else
{
lean_object* v_v_365_; lean_object* v___x_366_; lean_object* v_bs_x27_367_; lean_object* v___x_368_; 
v_v_365_ = lean_array_uget(v_bs_358_, v_i_357_);
v___x_366_ = lean_unsigned_to_nat(0u);
v_bs_x27_367_ = lean_array_uset(v_bs_358_, v_i_357_, v___x_366_);
lean_inc_ref(v_post_355_);
lean_inc_ref(v_pre_354_);
v___x_368_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_354_, v_post_355_, v_v_365_, v___y_359_, v___y_360_, v___y_361_);
if (lean_obj_tag(v___x_368_) == 0)
{
lean_object* v_a_369_; size_t v___x_370_; size_t v___x_371_; lean_object* v___x_372_; 
v_a_369_ = lean_ctor_get(v___x_368_, 0);
lean_inc(v_a_369_);
lean_dec_ref_known(v___x_368_, 1);
v___x_370_ = ((size_t)1ULL);
v___x_371_ = lean_usize_add(v_i_357_, v___x_370_);
v___x_372_ = lean_array_uset(v_bs_x27_367_, v_i_357_, v_a_369_);
v_i_357_ = v___x_371_;
v_bs_358_ = v___x_372_;
goto _start;
}
else
{
lean_object* v_a_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_381_; 
lean_dec_ref(v_bs_x27_367_);
lean_dec_ref(v_post_355_);
lean_dec_ref(v_pre_354_);
v_a_374_ = lean_ctor_get(v___x_368_, 0);
v_isSharedCheck_381_ = !lean_is_exclusive(v___x_368_);
if (v_isSharedCheck_381_ == 0)
{
v___x_376_ = v___x_368_;
v_isShared_377_ = v_isSharedCheck_381_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_a_374_);
lean_dec(v___x_368_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_381_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___x_379_; 
if (v_isShared_377_ == 0)
{
v___x_379_ = v___x_376_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_a_374_);
v___x_379_ = v_reuseFailAlloc_380_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
return v___x_379_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1(lean_object* v___x_384_, lean_object* v_pre_385_, lean_object* v_e_386_, lean_object* v_post_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
lean_object* v___x_392_; 
v___x_392_ = l_Lean_Core_checkSystem(v___x_384_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_392_) == 0)
{
lean_object* v___x_393_; 
lean_dec_ref_known(v___x_392_, 1);
lean_inc_ref(v_pre_385_);
lean_inc(v___y_390_);
lean_inc_ref(v___y_389_);
lean_inc_ref(v_e_386_);
v___x_393_ = lean_apply_4(v_pre_385_, v_e_386_, v___y_389_, v___y_390_, lean_box(0));
if (lean_obj_tag(v___x_393_) == 0)
{
lean_object* v_a_394_; lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_528_; 
v_a_394_ = lean_ctor_get(v___x_393_, 0);
v_isSharedCheck_528_ = !lean_is_exclusive(v___x_393_);
if (v_isSharedCheck_528_ == 0)
{
v___x_396_ = v___x_393_;
v_isShared_397_ = v_isSharedCheck_528_;
goto v_resetjp_395_;
}
else
{
lean_inc(v_a_394_);
lean_dec(v___x_393_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_528_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
lean_object* v___y_399_; lean_object* v_f_400_; lean_object* v_args_401_; lean_object* v___y_419_; 
switch(lean_obj_tag(v_a_394_))
{
case 0:
{
lean_object* v_e_518_; lean_object* v___x_520_; 
lean_dec_ref(v_post_387_);
lean_dec_ref(v_e_386_);
lean_dec_ref(v_pre_385_);
v_e_518_ = lean_ctor_get(v_a_394_, 0);
lean_inc_ref(v_e_518_);
lean_dec_ref_known(v_a_394_, 1);
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 0, v_e_518_);
v___x_520_ = v___x_396_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v_e_518_);
v___x_520_ = v_reuseFailAlloc_521_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
return v___x_520_;
}
}
case 1:
{
lean_object* v_e_522_; lean_object* v___x_523_; 
lean_del_object(v___x_396_);
lean_dec_ref(v_e_386_);
v_e_522_ = lean_ctor_get(v_a_394_, 0);
lean_inc_ref(v_e_522_);
lean_dec_ref_known(v_a_394_, 1);
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_523_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_385_, v_post_387_, v_e_522_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_523_) == 0)
{
lean_object* v_a_524_; lean_object* v___x_525_; 
v_a_524_ = lean_ctor_get(v___x_523_, 0);
lean_inc(v_a_524_);
lean_dec_ref_known(v___x_523_, 1);
v___x_525_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v_a_524_, v___y_388_, v___y_389_, v___y_390_);
return v___x_525_;
}
else
{
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
return v___x_523_;
}
}
default: 
{
lean_object* v_e_x3f_526_; 
lean_del_object(v___x_396_);
v_e_x3f_526_ = lean_ctor_get(v_a_394_, 0);
lean_inc(v_e_x3f_526_);
lean_dec_ref_known(v_a_394_, 1);
if (lean_obj_tag(v_e_x3f_526_) == 0)
{
v___y_419_ = v_e_386_;
goto v___jp_418_;
}
else
{
lean_object* v_val_527_; 
lean_dec_ref(v_e_386_);
v_val_527_ = lean_ctor_get(v_e_x3f_526_, 0);
lean_inc(v_val_527_);
lean_dec_ref_known(v_e_x3f_526_, 1);
v___y_419_ = v_val_527_;
goto v___jp_418_;
}
}
}
v___jp_398_:
{
lean_object* v___x_402_; 
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_402_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_385_, v_post_387_, v_f_400_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_402_) == 0)
{
lean_object* v_a_403_; size_t v_sz_404_; size_t v___x_405_; lean_object* v___x_406_; 
v_a_403_ = lean_ctor_get(v___x_402_, 0);
lean_inc(v_a_403_);
lean_dec_ref_known(v___x_402_, 1);
v_sz_404_ = lean_array_size(v_args_401_);
v___x_405_ = ((size_t)0ULL);
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_406_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3(v_pre_385_, v_post_387_, v_sz_404_, v___x_405_, v_args_401_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_406_) == 0)
{
lean_object* v_a_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v_a_407_ = lean_ctor_get(v___x_406_, 0);
lean_inc(v_a_407_);
lean_dec_ref_known(v___x_406_, 1);
v___x_408_ = l_Lean_Expr_updateAppN(v___y_399_, v_a_403_, v_a_407_);
lean_dec(v_a_407_);
lean_dec_ref(v___y_399_);
v___x_409_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_408_, v___y_388_, v___y_389_, v___y_390_);
return v___x_409_;
}
else
{
lean_object* v_a_410_; lean_object* v___x_412_; uint8_t v_isShared_413_; uint8_t v_isSharedCheck_417_; 
lean_dec(v_a_403_);
lean_dec_ref(v___y_399_);
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
v_a_410_ = lean_ctor_get(v___x_406_, 0);
v_isSharedCheck_417_ = !lean_is_exclusive(v___x_406_);
if (v_isSharedCheck_417_ == 0)
{
v___x_412_ = v___x_406_;
v_isShared_413_ = v_isSharedCheck_417_;
goto v_resetjp_411_;
}
else
{
lean_inc(v_a_410_);
lean_dec(v___x_406_);
v___x_412_ = lean_box(0);
v_isShared_413_ = v_isSharedCheck_417_;
goto v_resetjp_411_;
}
v_resetjp_411_:
{
lean_object* v___x_415_; 
if (v_isShared_413_ == 0)
{
v___x_415_ = v___x_412_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v_a_410_);
v___x_415_ = v_reuseFailAlloc_416_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
return v___x_415_;
}
}
}
}
else
{
lean_dec_ref(v_args_401_);
lean_dec_ref(v___y_399_);
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
return v___x_402_;
}
}
v___jp_418_:
{
switch(lean_obj_tag(v___y_419_))
{
case 7:
{
lean_object* v_binderName_420_; lean_object* v_binderType_421_; lean_object* v_body_422_; uint8_t v_binderInfo_423_; lean_object* v___x_424_; 
v_binderName_420_ = lean_ctor_get(v___y_419_, 0);
v_binderType_421_ = lean_ctor_get(v___y_419_, 1);
v_body_422_ = lean_ctor_get(v___y_419_, 2);
v_binderInfo_423_ = lean_ctor_get_uint8(v___y_419_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_421_);
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_424_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_385_, v_post_387_, v_binderType_421_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_424_) == 0)
{
lean_object* v_a_425_; lean_object* v___x_426_; 
v_a_425_ = lean_ctor_get(v___x_424_, 0);
lean_inc(v_a_425_);
lean_dec_ref_known(v___x_424_, 1);
lean_inc_ref(v_body_422_);
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_426_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_385_, v_post_387_, v_body_422_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_426_) == 0)
{
lean_object* v_a_427_; size_t v___x_428_; size_t v___x_429_; uint8_t v___x_430_; 
v_a_427_ = lean_ctor_get(v___x_426_, 0);
lean_inc(v_a_427_);
lean_dec_ref_known(v___x_426_, 1);
v___x_428_ = lean_ptr_addr(v_binderType_421_);
v___x_429_ = lean_ptr_addr(v_a_425_);
v___x_430_ = lean_usize_dec_eq(v___x_428_, v___x_429_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; lean_object* v___x_432_; 
lean_inc(v_binderName_420_);
lean_dec_ref_known(v___y_419_, 3);
v___x_431_ = l_Lean_Expr_forallE___override(v_binderName_420_, v_a_425_, v_a_427_, v_binderInfo_423_);
v___x_432_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_431_, v___y_388_, v___y_389_, v___y_390_);
return v___x_432_;
}
else
{
size_t v___x_433_; size_t v___x_434_; uint8_t v___x_435_; 
v___x_433_ = lean_ptr_addr(v_body_422_);
v___x_434_ = lean_ptr_addr(v_a_427_);
v___x_435_ = lean_usize_dec_eq(v___x_433_, v___x_434_);
if (v___x_435_ == 0)
{
lean_object* v___x_436_; lean_object* v___x_437_; 
lean_inc(v_binderName_420_);
lean_dec_ref_known(v___y_419_, 3);
v___x_436_ = l_Lean_Expr_forallE___override(v_binderName_420_, v_a_425_, v_a_427_, v_binderInfo_423_);
v___x_437_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_436_, v___y_388_, v___y_389_, v___y_390_);
return v___x_437_;
}
else
{
uint8_t v___x_438_; 
v___x_438_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_423_, v_binderInfo_423_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; lean_object* v___x_440_; 
lean_inc(v_binderName_420_);
lean_dec_ref_known(v___y_419_, 3);
v___x_439_ = l_Lean_Expr_forallE___override(v_binderName_420_, v_a_425_, v_a_427_, v_binderInfo_423_);
v___x_440_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_439_, v___y_388_, v___y_389_, v___y_390_);
return v___x_440_;
}
else
{
lean_object* v___x_441_; 
lean_dec(v_a_427_);
lean_dec(v_a_425_);
v___x_441_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___y_419_, v___y_388_, v___y_389_, v___y_390_);
return v___x_441_;
}
}
}
}
else
{
lean_dec(v_a_425_);
lean_dec_ref_known(v___y_419_, 3);
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
return v___x_426_;
}
}
else
{
lean_dec_ref_known(v___y_419_, 3);
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
return v___x_424_;
}
}
case 6:
{
lean_object* v_binderName_442_; lean_object* v_binderType_443_; lean_object* v_body_444_; uint8_t v_binderInfo_445_; lean_object* v___x_446_; 
v_binderName_442_ = lean_ctor_get(v___y_419_, 0);
v_binderType_443_ = lean_ctor_get(v___y_419_, 1);
v_body_444_ = lean_ctor_get(v___y_419_, 2);
v_binderInfo_445_ = lean_ctor_get_uint8(v___y_419_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_443_);
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_446_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_385_, v_post_387_, v_binderType_443_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_446_) == 0)
{
lean_object* v_a_447_; lean_object* v___x_448_; 
v_a_447_ = lean_ctor_get(v___x_446_, 0);
lean_inc(v_a_447_);
lean_dec_ref_known(v___x_446_, 1);
lean_inc_ref(v_body_444_);
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_448_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_385_, v_post_387_, v_body_444_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_448_) == 0)
{
lean_object* v_a_449_; size_t v___x_450_; size_t v___x_451_; uint8_t v___x_452_; 
v_a_449_ = lean_ctor_get(v___x_448_, 0);
lean_inc(v_a_449_);
lean_dec_ref_known(v___x_448_, 1);
v___x_450_ = lean_ptr_addr(v_binderType_443_);
v___x_451_ = lean_ptr_addr(v_a_447_);
v___x_452_ = lean_usize_dec_eq(v___x_450_, v___x_451_);
if (v___x_452_ == 0)
{
lean_object* v___x_453_; lean_object* v___x_454_; 
lean_inc(v_binderName_442_);
lean_dec_ref_known(v___y_419_, 3);
v___x_453_ = l_Lean_Expr_lam___override(v_binderName_442_, v_a_447_, v_a_449_, v_binderInfo_445_);
v___x_454_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_453_, v___y_388_, v___y_389_, v___y_390_);
return v___x_454_;
}
else
{
size_t v___x_455_; size_t v___x_456_; uint8_t v___x_457_; 
v___x_455_ = lean_ptr_addr(v_body_444_);
v___x_456_ = lean_ptr_addr(v_a_449_);
v___x_457_ = lean_usize_dec_eq(v___x_455_, v___x_456_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; lean_object* v___x_459_; 
lean_inc(v_binderName_442_);
lean_dec_ref_known(v___y_419_, 3);
v___x_458_ = l_Lean_Expr_lam___override(v_binderName_442_, v_a_447_, v_a_449_, v_binderInfo_445_);
v___x_459_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_458_, v___y_388_, v___y_389_, v___y_390_);
return v___x_459_;
}
else
{
uint8_t v___x_460_; 
v___x_460_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_445_, v_binderInfo_445_);
if (v___x_460_ == 0)
{
lean_object* v___x_461_; lean_object* v___x_462_; 
lean_inc(v_binderName_442_);
lean_dec_ref_known(v___y_419_, 3);
v___x_461_ = l_Lean_Expr_lam___override(v_binderName_442_, v_a_447_, v_a_449_, v_binderInfo_445_);
v___x_462_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_461_, v___y_388_, v___y_389_, v___y_390_);
return v___x_462_;
}
else
{
lean_object* v___x_463_; 
lean_dec(v_a_449_);
lean_dec(v_a_447_);
v___x_463_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___y_419_, v___y_388_, v___y_389_, v___y_390_);
return v___x_463_;
}
}
}
}
else
{
lean_dec(v_a_447_);
lean_dec_ref_known(v___y_419_, 3);
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
return v___x_448_;
}
}
else
{
lean_dec_ref_known(v___y_419_, 3);
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
return v___x_446_;
}
}
case 8:
{
lean_object* v_declName_464_; lean_object* v_type_465_; lean_object* v_value_466_; lean_object* v_body_467_; uint8_t v_nondep_468_; lean_object* v___x_469_; 
v_declName_464_ = lean_ctor_get(v___y_419_, 0);
v_type_465_ = lean_ctor_get(v___y_419_, 1);
v_value_466_ = lean_ctor_get(v___y_419_, 2);
v_body_467_ = lean_ctor_get(v___y_419_, 3);
v_nondep_468_ = lean_ctor_get_uint8(v___y_419_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_465_);
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_469_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_385_, v_post_387_, v_type_465_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_469_) == 0)
{
lean_object* v_a_470_; lean_object* v___x_471_; 
v_a_470_ = lean_ctor_get(v___x_469_, 0);
lean_inc(v_a_470_);
lean_dec_ref_known(v___x_469_, 1);
lean_inc_ref(v_value_466_);
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_471_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_385_, v_post_387_, v_value_466_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_471_) == 0)
{
lean_object* v_a_472_; lean_object* v___x_473_; 
v_a_472_ = lean_ctor_get(v___x_471_, 0);
lean_inc(v_a_472_);
lean_dec_ref_known(v___x_471_, 1);
lean_inc_ref(v_body_467_);
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_473_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_385_, v_post_387_, v_body_467_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_473_) == 0)
{
lean_object* v_a_474_; size_t v___x_475_; size_t v___x_476_; uint8_t v___x_477_; 
v_a_474_ = lean_ctor_get(v___x_473_, 0);
lean_inc(v_a_474_);
lean_dec_ref_known(v___x_473_, 1);
v___x_475_ = lean_ptr_addr(v_type_465_);
v___x_476_ = lean_ptr_addr(v_a_470_);
v___x_477_ = lean_usize_dec_eq(v___x_475_, v___x_476_);
if (v___x_477_ == 0)
{
lean_object* v___x_478_; lean_object* v___x_479_; 
lean_inc(v_declName_464_);
lean_dec_ref_known(v___y_419_, 4);
v___x_478_ = l_Lean_Expr_letE___override(v_declName_464_, v_a_470_, v_a_472_, v_a_474_, v_nondep_468_);
v___x_479_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_478_, v___y_388_, v___y_389_, v___y_390_);
return v___x_479_;
}
else
{
size_t v___x_480_; size_t v___x_481_; uint8_t v___x_482_; 
v___x_480_ = lean_ptr_addr(v_value_466_);
v___x_481_ = lean_ptr_addr(v_a_472_);
v___x_482_ = lean_usize_dec_eq(v___x_480_, v___x_481_);
if (v___x_482_ == 0)
{
lean_object* v___x_483_; lean_object* v___x_484_; 
lean_inc(v_declName_464_);
lean_dec_ref_known(v___y_419_, 4);
v___x_483_ = l_Lean_Expr_letE___override(v_declName_464_, v_a_470_, v_a_472_, v_a_474_, v_nondep_468_);
v___x_484_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_483_, v___y_388_, v___y_389_, v___y_390_);
return v___x_484_;
}
else
{
size_t v___x_485_; size_t v___x_486_; uint8_t v___x_487_; 
v___x_485_ = lean_ptr_addr(v_body_467_);
v___x_486_ = lean_ptr_addr(v_a_474_);
v___x_487_ = lean_usize_dec_eq(v___x_485_, v___x_486_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; lean_object* v___x_489_; 
lean_inc(v_declName_464_);
lean_dec_ref_known(v___y_419_, 4);
v___x_488_ = l_Lean_Expr_letE___override(v_declName_464_, v_a_470_, v_a_472_, v_a_474_, v_nondep_468_);
v___x_489_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_488_, v___y_388_, v___y_389_, v___y_390_);
return v___x_489_;
}
else
{
lean_object* v___x_490_; 
lean_dec(v_a_474_);
lean_dec(v_a_472_);
lean_dec(v_a_470_);
v___x_490_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___y_419_, v___y_388_, v___y_389_, v___y_390_);
return v___x_490_;
}
}
}
}
else
{
lean_dec(v_a_472_);
lean_dec(v_a_470_);
lean_dec_ref_known(v___y_419_, 4);
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
return v___x_473_;
}
}
else
{
lean_dec(v_a_470_);
lean_dec_ref_known(v___y_419_, 4);
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
return v___x_471_;
}
}
else
{
lean_dec_ref_known(v___y_419_, 4);
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
return v___x_469_;
}
}
case 5:
{
lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_491_ = l_Lean_Expr_getAppFn(v___y_419_);
v___x_492_ = l_Lean_Expr_isApp(v___y_419_);
if (v___x_492_ == 0)
{
lean_object* v___x_493_; 
v___x_493_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___y_399_ = v___y_419_;
v_f_400_ = v___x_491_;
v_args_401_ = v___x_493_;
goto v___jp_398_;
}
else
{
lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_494_ = l_Lean_Expr_getAppNumArgs(v___y_419_);
v___x_495_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_494_, v___y_419_);
lean_dec(v___x_494_);
v___y_399_ = v___y_419_;
v_f_400_ = v___x_491_;
v_args_401_ = v___x_495_;
goto v___jp_398_;
}
}
case 10:
{
lean_object* v_data_496_; lean_object* v_expr_497_; lean_object* v___x_498_; 
v_data_496_ = lean_ctor_get(v___y_419_, 0);
v_expr_497_ = lean_ctor_get(v___y_419_, 1);
lean_inc_ref(v_expr_497_);
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_498_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_385_, v_post_387_, v_expr_497_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_498_) == 0)
{
lean_object* v_a_499_; size_t v___x_500_; size_t v___x_501_; uint8_t v___x_502_; 
v_a_499_ = lean_ctor_get(v___x_498_, 0);
lean_inc(v_a_499_);
lean_dec_ref_known(v___x_498_, 1);
v___x_500_ = lean_ptr_addr(v_expr_497_);
v___x_501_ = lean_ptr_addr(v_a_499_);
v___x_502_ = lean_usize_dec_eq(v___x_500_, v___x_501_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; lean_object* v___x_504_; 
lean_inc(v_data_496_);
lean_dec_ref_known(v___y_419_, 2);
v___x_503_ = l_Lean_Expr_mdata___override(v_data_496_, v_a_499_);
v___x_504_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_503_, v___y_388_, v___y_389_, v___y_390_);
return v___x_504_;
}
else
{
lean_object* v___x_505_; 
lean_dec(v_a_499_);
v___x_505_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___y_419_, v___y_388_, v___y_389_, v___y_390_);
return v___x_505_;
}
}
else
{
lean_dec_ref_known(v___y_419_, 2);
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
return v___x_498_;
}
}
case 11:
{
lean_object* v_typeName_506_; lean_object* v_idx_507_; lean_object* v_struct_508_; lean_object* v___x_509_; 
v_typeName_506_ = lean_ctor_get(v___y_419_, 0);
v_idx_507_ = lean_ctor_get(v___y_419_, 1);
v_struct_508_ = lean_ctor_get(v___y_419_, 2);
lean_inc_ref(v_struct_508_);
lean_inc_ref(v_post_387_);
lean_inc_ref(v_pre_385_);
v___x_509_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_385_, v_post_387_, v_struct_508_, v___y_388_, v___y_389_, v___y_390_);
if (lean_obj_tag(v___x_509_) == 0)
{
lean_object* v_a_510_; size_t v___x_511_; size_t v___x_512_; uint8_t v___x_513_; 
v_a_510_ = lean_ctor_get(v___x_509_, 0);
lean_inc(v_a_510_);
lean_dec_ref_known(v___x_509_, 1);
v___x_511_ = lean_ptr_addr(v_struct_508_);
v___x_512_ = lean_ptr_addr(v_a_510_);
v___x_513_ = lean_usize_dec_eq(v___x_511_, v___x_512_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; lean_object* v___x_515_; 
lean_inc(v_idx_507_);
lean_inc(v_typeName_506_);
lean_dec_ref_known(v___y_419_, 3);
v___x_514_ = l_Lean_Expr_proj___override(v_typeName_506_, v_idx_507_, v_a_510_);
v___x_515_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___x_514_, v___y_388_, v___y_389_, v___y_390_);
return v___x_515_;
}
else
{
lean_object* v___x_516_; 
lean_dec(v_a_510_);
v___x_516_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___y_419_, v___y_388_, v___y_389_, v___y_390_);
return v___x_516_;
}
}
else
{
lean_dec_ref_known(v___y_419_, 3);
lean_dec_ref(v_post_387_);
lean_dec_ref(v_pre_385_);
return v___x_509_;
}
}
default: 
{
lean_object* v___x_517_; 
v___x_517_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_385_, v_post_387_, v___y_419_, v___y_388_, v___y_389_, v___y_390_);
return v___x_517_;
}
}
}
}
}
else
{
lean_object* v_a_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_536_; 
lean_dec_ref(v_post_387_);
lean_dec_ref(v_e_386_);
lean_dec_ref(v_pre_385_);
v_a_529_ = lean_ctor_get(v___x_393_, 0);
v_isSharedCheck_536_ = !lean_is_exclusive(v___x_393_);
if (v_isSharedCheck_536_ == 0)
{
v___x_531_ = v___x_393_;
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_a_529_);
lean_dec(v___x_393_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_534_; 
if (v_isShared_532_ == 0)
{
v___x_534_ = v___x_531_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_a_529_);
v___x_534_ = v_reuseFailAlloc_535_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
return v___x_534_;
}
}
}
}
else
{
lean_object* v_a_537_; lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_544_; 
lean_dec_ref(v_post_387_);
lean_dec_ref(v_e_386_);
lean_dec_ref(v_pre_385_);
v_a_537_ = lean_ctor_get(v___x_392_, 0);
v_isSharedCheck_544_ = !lean_is_exclusive(v___x_392_);
if (v_isSharedCheck_544_ == 0)
{
v___x_539_ = v___x_392_;
v_isShared_540_ = v_isSharedCheck_544_;
goto v_resetjp_538_;
}
else
{
lean_inc(v_a_537_);
lean_dec(v___x_392_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_544_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
lean_object* v___x_542_; 
if (v_isShared_540_ == 0)
{
v___x_542_ = v___x_539_;
goto v_reusejp_541_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v_a_537_);
v___x_542_ = v_reuseFailAlloc_543_;
goto v_reusejp_541_;
}
v_reusejp_541_:
{
return v___x_542_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___boxed(lean_object* v___x_545_, lean_object* v_pre_546_, lean_object* v_e_547_, lean_object* v_post_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1(v___x_545_, v_pre_546_, v_e_547_, v_post_548_, v___y_549_, v___y_550_, v___y_551_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v___y_549_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(lean_object* v_pre_554_, lean_object* v_post_555_, lean_object* v_e_556_, lean_object* v_a_557_, lean_object* v___y_558_, lean_object* v___y_559_){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; 
lean_inc(v_a_557_);
v___x_561_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_561_, 0, lean_box(0));
lean_closure_set(v___x_561_, 1, lean_box(0));
lean_closure_set(v___x_561_, 2, v_a_557_);
v___x_562_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(lean_box(0), v___x_561_, v___y_558_, v___y_559_);
if (lean_obj_tag(v___x_562_) == 0)
{
lean_object* v_a_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_594_; 
v_a_563_ = lean_ctor_get(v___x_562_, 0);
v_isSharedCheck_594_ = !lean_is_exclusive(v___x_562_);
if (v_isSharedCheck_594_ == 0)
{
v___x_565_ = v___x_562_;
v_isShared_566_ = v_isSharedCheck_594_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_a_563_);
lean_dec(v___x_562_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_594_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v___x_567_; 
v___x_567_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(v_a_563_, v_e_556_);
lean_dec(v_a_563_);
if (lean_obj_tag(v___x_567_) == 0)
{
lean_object* v___x_568_; lean_object* v___f_569_; lean_object* v___x_570_; 
lean_del_object(v___x_565_);
v___x_568_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___closed__0));
lean_inc_ref(v_e_556_);
v___f_569_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v___f_569_, 0, v___x_568_);
lean_closure_set(v___f_569_, 1, v_pre_554_);
lean_closure_set(v___f_569_, 2, v_e_556_);
lean_closure_set(v___f_569_, 3, v_post_555_);
v___x_570_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(v___f_569_, v_a_557_, v___y_558_, v___y_559_);
if (lean_obj_tag(v___x_570_) == 0)
{
lean_object* v_a_571_; lean_object* v___f_572_; lean_object* v___x_573_; 
v_a_571_ = lean_ctor_get(v___x_570_, 0);
lean_inc_n(v_a_571_, 2);
lean_dec_ref_known(v___x_570_, 1);
lean_inc(v_a_557_);
v___f_572_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_572_, 0, v_a_557_);
lean_closure_set(v___f_572_, 1, v_e_556_);
lean_closure_set(v___f_572_, 2, v_a_571_);
v___x_573_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(lean_box(0), v___f_572_, v___y_558_, v___y_559_);
if (lean_obj_tag(v___x_573_) == 0)
{
lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_580_; 
v_isSharedCheck_580_ = !lean_is_exclusive(v___x_573_);
if (v_isSharedCheck_580_ == 0)
{
lean_object* v_unused_581_; 
v_unused_581_ = lean_ctor_get(v___x_573_, 0);
lean_dec(v_unused_581_);
v___x_575_ = v___x_573_;
v_isShared_576_ = v_isSharedCheck_580_;
goto v_resetjp_574_;
}
else
{
lean_dec(v___x_573_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_580_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_578_; 
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v_a_571_);
v___x_578_ = v___x_575_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v_a_571_);
v___x_578_ = v_reuseFailAlloc_579_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
return v___x_578_;
}
}
}
else
{
lean_object* v_a_582_; lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_589_; 
lean_dec(v_a_571_);
v_a_582_ = lean_ctor_get(v___x_573_, 0);
v_isSharedCheck_589_ = !lean_is_exclusive(v___x_573_);
if (v_isSharedCheck_589_ == 0)
{
v___x_584_ = v___x_573_;
v_isShared_585_ = v_isSharedCheck_589_;
goto v_resetjp_583_;
}
else
{
lean_inc(v_a_582_);
lean_dec(v___x_573_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_589_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_587_; 
if (v_isShared_585_ == 0)
{
v___x_587_ = v___x_584_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v_a_582_);
v___x_587_ = v_reuseFailAlloc_588_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
return v___x_587_;
}
}
}
}
else
{
lean_dec_ref(v_e_556_);
return v___x_570_;
}
}
else
{
lean_object* v_val_590_; lean_object* v___x_592_; 
lean_dec_ref(v_e_556_);
lean_dec_ref(v_post_555_);
lean_dec_ref(v_pre_554_);
v_val_590_ = lean_ctor_get(v___x_567_, 0);
lean_inc(v_val_590_);
lean_dec_ref_known(v___x_567_, 1);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 0, v_val_590_);
v___x_592_ = v___x_565_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_val_590_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
}
}
else
{
lean_object* v_a_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_602_; 
lean_dec_ref(v_e_556_);
lean_dec_ref(v_post_555_);
lean_dec_ref(v_pre_554_);
v_a_595_ = lean_ctor_get(v___x_562_, 0);
v_isSharedCheck_602_ = !lean_is_exclusive(v___x_562_);
if (v_isSharedCheck_602_ == 0)
{
v___x_597_ = v___x_562_;
v_isShared_598_ = v_isSharedCheck_602_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_a_595_);
lean_dec(v___x_562_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_602_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_600_; 
if (v_isShared_598_ == 0)
{
v___x_600_ = v___x_597_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v_a_595_);
v___x_600_ = v_reuseFailAlloc_601_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
return v___x_600_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(lean_object* v_pre_603_, lean_object* v_post_604_, lean_object* v_e_605_, lean_object* v_a_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
lean_object* v___x_610_; 
lean_inc_ref(v_post_604_);
lean_inc(v___y_608_);
lean_inc_ref(v___y_607_);
lean_inc_ref(v_e_605_);
v___x_610_ = lean_apply_4(v_post_604_, v_e_605_, v___y_607_, v___y_608_, lean_box(0));
if (lean_obj_tag(v___x_610_) == 0)
{
lean_object* v_a_611_; lean_object* v___x_613_; uint8_t v_isShared_614_; uint8_t v_isSharedCheck_629_; 
v_a_611_ = lean_ctor_get(v___x_610_, 0);
v_isSharedCheck_629_ = !lean_is_exclusive(v___x_610_);
if (v_isSharedCheck_629_ == 0)
{
v___x_613_ = v___x_610_;
v_isShared_614_ = v_isSharedCheck_629_;
goto v_resetjp_612_;
}
else
{
lean_inc(v_a_611_);
lean_dec(v___x_610_);
v___x_613_ = lean_box(0);
v_isShared_614_ = v_isSharedCheck_629_;
goto v_resetjp_612_;
}
v_resetjp_612_:
{
switch(lean_obj_tag(v_a_611_))
{
case 0:
{
lean_object* v_e_615_; lean_object* v___x_617_; 
lean_dec_ref(v_e_605_);
lean_dec_ref(v_post_604_);
lean_dec_ref(v_pre_603_);
v_e_615_ = lean_ctor_get(v_a_611_, 0);
lean_inc_ref(v_e_615_);
lean_dec_ref_known(v_a_611_, 1);
if (v_isShared_614_ == 0)
{
lean_ctor_set(v___x_613_, 0, v_e_615_);
v___x_617_ = v___x_613_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v_e_615_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
return v___x_617_;
}
}
case 1:
{
lean_object* v_e_619_; lean_object* v___x_620_; 
lean_del_object(v___x_613_);
lean_dec_ref(v_e_605_);
v_e_619_ = lean_ctor_get(v_a_611_, 0);
lean_inc_ref(v_e_619_);
lean_dec_ref_known(v_a_611_, 1);
v___x_620_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_603_, v_post_604_, v_e_619_, v_a_606_, v___y_607_, v___y_608_);
return v___x_620_;
}
default: 
{
lean_object* v_e_x3f_621_; 
lean_dec_ref(v_post_604_);
lean_dec_ref(v_pre_603_);
v_e_x3f_621_ = lean_ctor_get(v_a_611_, 0);
lean_inc(v_e_x3f_621_);
lean_dec_ref_known(v_a_611_, 1);
if (lean_obj_tag(v_e_x3f_621_) == 0)
{
lean_object* v___x_623_; 
if (v_isShared_614_ == 0)
{
lean_ctor_set(v___x_613_, 0, v_e_605_);
v___x_623_ = v___x_613_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v_e_605_);
v___x_623_ = v_reuseFailAlloc_624_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
return v___x_623_;
}
}
else
{
lean_object* v_val_625_; lean_object* v___x_627_; 
lean_dec_ref(v_e_605_);
v_val_625_ = lean_ctor_get(v_e_x3f_621_, 0);
lean_inc(v_val_625_);
lean_dec_ref_known(v_e_x3f_621_, 1);
if (v_isShared_614_ == 0)
{
lean_ctor_set(v___x_613_, 0, v_val_625_);
v___x_627_ = v___x_613_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_628_; 
v_reuseFailAlloc_628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_628_, 0, v_val_625_);
v___x_627_ = v_reuseFailAlloc_628_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
return v___x_627_;
}
}
}
}
}
}
else
{
lean_object* v_a_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_637_; 
lean_dec_ref(v_e_605_);
lean_dec_ref(v_post_604_);
lean_dec_ref(v_pre_603_);
v_a_630_ = lean_ctor_get(v___x_610_, 0);
v_isSharedCheck_637_ = !lean_is_exclusive(v___x_610_);
if (v_isSharedCheck_637_ == 0)
{
v___x_632_ = v___x_610_;
v_isShared_633_ = v_isSharedCheck_637_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_a_630_);
lean_dec(v___x_610_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_637_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v___x_635_; 
if (v_isShared_633_ == 0)
{
v___x_635_ = v___x_632_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_636_; 
v_reuseFailAlloc_636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_636_, 0, v_a_630_);
v___x_635_ = v_reuseFailAlloc_636_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
return v___x_635_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_638_, lean_object* v_post_639_, lean_object* v_e_640_, lean_object* v_a_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_638_, v_post_639_, v_e_640_, v_a_641_, v___y_642_, v___y_643_);
lean_dec(v___y_643_);
lean_dec_ref(v___y_642_);
lean_dec(v_a_641_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_646_, lean_object* v_post_647_, lean_object* v_sz_648_, lean_object* v_i_649_, lean_object* v_bs_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
size_t v_sz_boxed_655_; size_t v_i_boxed_656_; lean_object* v_res_657_; 
v_sz_boxed_655_ = lean_unbox_usize(v_sz_648_);
lean_dec(v_sz_648_);
v_i_boxed_656_ = lean_unbox_usize(v_i_649_);
lean_dec(v_i_649_);
v_res_657_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3(v_pre_646_, v_post_647_, v_sz_boxed_655_, v_i_boxed_656_, v_bs_650_, v___y_651_, v___y_652_, v___y_653_);
lean_dec(v___y_653_);
lean_dec_ref(v___y_652_);
lean_dec(v___y_651_);
return v_res_657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___boxed(lean_object* v_pre_658_, lean_object* v_post_659_, lean_object* v_e_660_, lean_object* v_a_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_658_, v_post_659_, v_e_660_, v_a_661_, v___y_662_, v___y_663_);
lean_dec(v___y_663_);
lean_dec_ref(v___y_662_);
lean_dec(v_a_661_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(lean_object* v_00_u03b1_666_, lean_object* v_x_667_, lean_object* v___y_668_, lean_object* v___y_669_){
_start:
{
lean_object* v___x_671_; lean_object* v___x_672_; 
v___x_671_ = lean_apply_1(v_x_667_, lean_box(0));
v___x_672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_672_, 0, v___x_671_);
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0___boxed(lean_object* v_00_u03b1_673_, lean_object* v_x_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
lean_object* v_res_678_; 
v_res_678_ = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(v_00_u03b1_673_, v_x_674_, v___y_675_, v___y_676_);
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
return v_res_678_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0(void){
_start:
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_679_ = lean_box(0);
v___x_680_ = lean_unsigned_to_nat(16u);
v___x_681_ = lean_mk_array(v___x_680_, v___x_679_);
return v___x_681_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1(void){
_start:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_682_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0, &l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0_once, _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0);
v___x_683_ = lean_unsigned_to_nat(0u);
v___x_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_684_, 0, v___x_683_);
lean_ctor_set(v___x_684_, 1, v___x_682_);
return v___x_684_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2(void){
_start:
{
lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_685_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1, &l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1_once, _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1);
v___x_686_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_686_, 0, lean_box(0));
lean_closure_set(v___x_686_, 1, lean_box(0));
lean_closure_set(v___x_686_, 2, v___x_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0(lean_object* v_input_687_, lean_object* v_pre_688_, lean_object* v_post_689_, lean_object* v___y_690_, lean_object* v___y_691_){
_start:
{
lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v_a_695_; lean_object* v___x_696_; 
v___x_693_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2, &l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2_once, _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2);
v___x_694_ = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(lean_box(0), v___x_693_, v___y_690_, v___y_691_);
v_a_695_ = lean_ctor_get(v___x_694_, 0);
lean_inc(v_a_695_);
lean_dec_ref(v___x_694_);
v___x_696_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_688_, v_post_689_, v_input_687_, v_a_695_, v___y_690_, v___y_691_);
if (lean_obj_tag(v___x_696_) == 0)
{
lean_object* v_a_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_706_; 
v_a_697_ = lean_ctor_get(v___x_696_, 0);
lean_inc(v_a_697_);
lean_dec_ref_known(v___x_696_, 1);
v___x_698_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_698_, 0, lean_box(0));
lean_closure_set(v___x_698_, 1, lean_box(0));
lean_closure_set(v___x_698_, 2, v_a_695_);
v___x_699_ = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(lean_box(0), v___x_698_, v___y_690_, v___y_691_);
v_isSharedCheck_706_ = !lean_is_exclusive(v___x_699_);
if (v_isSharedCheck_706_ == 0)
{
lean_object* v_unused_707_; 
v_unused_707_ = lean_ctor_get(v___x_699_, 0);
lean_dec(v_unused_707_);
v___x_701_ = v___x_699_;
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
else
{
lean_dec(v___x_699_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_704_; 
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 0, v_a_697_);
v___x_704_ = v___x_701_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_a_697_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
return v___x_704_;
}
}
}
else
{
lean_dec(v_a_695_);
return v___x_696_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___boxed(lean_object* v_input_708_, lean_object* v_pre_709_, lean_object* v_post_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_){
_start:
{
lean_object* v_res_714_; 
v_res_714_ = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0(v_input_708_, v_pre_709_, v_post_710_, v___y_711_, v___y_712_);
lean_dec(v___y_712_);
lean_dec_ref(v___y_711_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam(lean_object* v_type_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v___f_721_; lean_object* v___f_722_; lean_object* v___x_723_; 
v___f_721_ = ((lean_object*)(l_Lean_Meta_elimOptParam___closed__0));
v___f_722_ = ((lean_object*)(l_Lean_Meta_elimOptParam___closed__1));
v___x_723_ = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0(v_type_717_, v___f_721_, v___f_722_, v_a_718_, v_a_719_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___boxed(lean_object* v_type_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = l_Lean_Meta_elimOptParam(v_type_724_, v_a_725_, v_a_726_);
lean_dec(v_a_726_);
lean_dec_ref(v_a_725_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_729_, lean_object* v_m_730_, lean_object* v_a_731_){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(v_m_730_, v_a_731_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_733_, lean_object* v_m_734_, lean_object* v_a_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1(v_00_u03b2_733_, v_m_734_, v_a_735_);
lean_dec_ref(v_a_735_);
lean_dec_ref(v_m_734_);
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_737_, lean_object* v_ref_738_, lean_object* v___y_739_, lean_object* v___y_740_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_738_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_743_, lean_object* v_ref_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_){
_start:
{
lean_object* v_res_748_; 
v_res_748_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_743_, v_ref_744_, v___y_745_, v___y_746_);
lean_dec(v___y_746_);
lean_dec_ref(v___y_745_);
return v_res_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_749_, lean_object* v___y_750_, lean_object* v___y_751_){
_start:
{
lean_object* v___x_753_; 
v___x_753_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg();
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_){
_start:
{
lean_object* v_res_758_; 
v_res_758_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_754_, v___y_755_, v___y_756_);
lean_dec(v___y_756_);
lean_dec_ref(v___y_755_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_759_, lean_object* v_x_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(v_x_760_, v___y_761_, v___y_762_, v___y_763_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_766_, lean_object* v_x_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_){
_start:
{
lean_object* v_res_772_; 
v_res_772_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4(v_00_u03b1_766_, v_x_767_, v___y_768_, v___y_769_, v___y_770_);
lean_dec(v___y_770_);
lean_dec_ref(v___y_769_);
lean_dec(v___y_768_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_773_, lean_object* v_m_774_, lean_object* v_a_775_, lean_object* v_b_776_){
_start:
{
lean_object* v___x_777_; 
v___x_777_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5___redArg(v_m_774_, v_a_775_, v_b_776_);
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_778_, lean_object* v_a_779_, lean_object* v_x_780_){
_start:
{
lean_object* v___x_781_; 
v___x_781_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(v_a_779_, v_x_780_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_782_, lean_object* v_a_783_, lean_object* v_x_784_){
_start:
{
lean_object* v_res_785_; 
v_res_785_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_782_, v_a_783_, v_x_784_);
lean_dec(v_x_784_);
lean_dec_ref(v_a_783_);
return v_res_785_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_786_, lean_object* v_a_787_, lean_object* v_x_788_){
_start:
{
uint8_t v___x_789_; 
v___x_789_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___redArg(v_a_787_, v_x_788_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_790_, lean_object* v_a_791_, lean_object* v_x_792_){
_start:
{
uint8_t v_res_793_; lean_object* v_r_794_; 
v_res_793_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_790_, v_a_791_, v_x_792_);
lean_dec(v_x_792_);
lean_dec_ref(v_a_791_);
v_r_794_ = lean_box(v_res_793_);
return v_r_794_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_795_, lean_object* v_data_796_){
_start:
{
lean_object* v___x_797_; 
v___x_797_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10___redArg(v_data_796_);
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_798_, lean_object* v_a_799_, lean_object* v_b_800_, lean_object* v_x_801_){
_start:
{
lean_object* v___x_802_; 
v___x_802_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11___redArg(v_a_799_, v_b_800_, v_x_801_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_803_, lean_object* v_i_804_, lean_object* v_source_805_, lean_object* v_target_806_){
_start:
{
lean_object* v___x_807_; 
v___x_807_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_804_, v_source_805_, v_target_806_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_808_, lean_object* v_x_809_, lean_object* v_x_810_){
_start:
{
lean_object* v___x_811_; 
v___x_811_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_809_, v_x_810_);
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0(uint8_t v_skipIfPropOrEq_812_, lean_object* v_as_813_, size_t v_sz_814_, size_t v_i_815_, lean_object* v_b_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_){
_start:
{
lean_object* v_a_823_; uint8_t v___x_827_; 
v___x_827_ = lean_usize_dec_lt(v_i_815_, v_sz_814_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; 
v___x_828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_828_, 0, v_b_816_);
return v___x_828_;
}
else
{
lean_object* v_snd_829_; lean_object* v_fst_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_908_; 
v_snd_829_ = lean_ctor_get(v_b_816_, 1);
v_fst_830_ = lean_ctor_get(v_b_816_, 0);
v_isSharedCheck_908_ = !lean_is_exclusive(v_b_816_);
if (v_isSharedCheck_908_ == 0)
{
v___x_832_ = v_b_816_;
v_isShared_833_ = v_isSharedCheck_908_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_snd_829_);
lean_inc(v_fst_830_);
lean_dec(v_b_816_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_908_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
lean_object* v_array_834_; lean_object* v_start_835_; lean_object* v_stop_836_; uint8_t v___x_837_; 
v_array_834_ = lean_ctor_get(v_snd_829_, 0);
v_start_835_ = lean_ctor_get(v_snd_829_, 1);
v_stop_836_ = lean_ctor_get(v_snd_829_, 2);
v___x_837_ = lean_nat_dec_lt(v_start_835_, v_stop_836_);
if (v___x_837_ == 0)
{
lean_object* v___x_839_; 
if (v_isShared_833_ == 0)
{
v___x_839_ = v___x_832_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v_fst_830_);
lean_ctor_set(v_reuseFailAlloc_841_, 1, v_snd_829_);
v___x_839_ = v_reuseFailAlloc_841_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
lean_object* v___x_840_; 
v___x_840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_840_, 0, v___x_839_);
return v___x_840_;
}
}
else
{
lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_904_; 
lean_inc(v_stop_836_);
lean_inc(v_start_835_);
lean_inc_ref(v_array_834_);
v_isSharedCheck_904_ = !lean_is_exclusive(v_snd_829_);
if (v_isSharedCheck_904_ == 0)
{
lean_object* v_unused_905_; lean_object* v_unused_906_; lean_object* v_unused_907_; 
v_unused_905_ = lean_ctor_get(v_snd_829_, 2);
lean_dec(v_unused_905_);
v_unused_906_ = lean_ctor_get(v_snd_829_, 1);
lean_dec(v_unused_906_);
v_unused_907_ = lean_ctor_get(v_snd_829_, 0);
lean_dec(v_unused_907_);
v___x_843_ = v_snd_829_;
v_isShared_844_ = v_isSharedCheck_904_;
goto v_resetjp_842_;
}
else
{
lean_dec(v_snd_829_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_904_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v_a_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_850_; 
v_a_845_ = lean_array_uget_borrowed(v_as_813_, v_i_815_);
v___x_846_ = lean_array_fget(v_array_834_, v_start_835_);
v___x_847_ = lean_unsigned_to_nat(1u);
v___x_848_ = lean_nat_add(v_start_835_, v___x_847_);
lean_dec(v_start_835_);
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 1, v___x_848_);
v___x_850_ = v___x_843_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v_array_834_);
lean_ctor_set(v_reuseFailAlloc_903_, 1, v___x_848_);
lean_ctor_set(v_reuseFailAlloc_903_, 2, v_stop_836_);
v___x_850_ = v_reuseFailAlloc_903_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
lean_object* v___x_851_; 
lean_inc(v_a_845_);
v___x_851_ = lean_infer_type(v_a_845_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
if (lean_obj_tag(v___x_851_) == 0)
{
if (v_skipIfPropOrEq_812_ == 0)
{
lean_object* v___x_852_; 
lean_dec_ref_known(v___x_851_, 1);
lean_inc(v_a_845_);
v___x_852_ = l_Lean_Meta_mkEqHEq(v_a_845_, v___x_846_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
if (lean_obj_tag(v___x_852_) == 0)
{
lean_object* v_a_853_; lean_object* v___x_854_; lean_object* v___x_856_; 
v_a_853_ = lean_ctor_get(v___x_852_, 0);
lean_inc(v_a_853_);
lean_dec_ref_known(v___x_852_, 1);
v___x_854_ = lean_array_push(v_fst_830_, v_a_853_);
if (v_isShared_833_ == 0)
{
lean_ctor_set(v___x_832_, 1, v___x_850_);
lean_ctor_set(v___x_832_, 0, v___x_854_);
v___x_856_ = v___x_832_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v___x_854_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v___x_850_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
v_a_823_ = v___x_856_;
goto v___jp_822_;
}
}
else
{
lean_object* v_a_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_865_; 
lean_dec_ref(v___x_850_);
lean_del_object(v___x_832_);
lean_dec(v_fst_830_);
v_a_858_ = lean_ctor_get(v___x_852_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v___x_852_);
if (v_isSharedCheck_865_ == 0)
{
v___x_860_ = v___x_852_;
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_a_858_);
lean_dec(v___x_852_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v___x_863_; 
if (v_isShared_861_ == 0)
{
v___x_863_ = v___x_860_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v_a_858_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
return v___x_863_;
}
}
}
}
else
{
lean_object* v_a_866_; lean_object* v___x_867_; 
v_a_866_ = lean_ctor_get(v___x_851_, 0);
lean_inc(v_a_866_);
lean_dec_ref_known(v___x_851_, 1);
v___x_867_ = l_Lean_Meta_isProp(v_a_866_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
if (lean_obj_tag(v___x_867_) == 0)
{
lean_object* v_a_868_; uint8_t v___x_873_; 
v_a_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_a_868_);
lean_dec_ref_known(v___x_867_, 1);
v___x_873_ = lean_unbox(v_a_868_);
lean_dec(v_a_868_);
if (v___x_873_ == 0)
{
uint8_t v___x_874_; 
v___x_874_ = lean_expr_eqv(v_a_845_, v___x_846_);
if (v___x_874_ == 0)
{
lean_object* v___x_875_; 
lean_del_object(v___x_832_);
lean_inc(v_a_845_);
v___x_875_ = l_Lean_Meta_mkEqHEq(v_a_845_, v___x_846_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
if (lean_obj_tag(v___x_875_) == 0)
{
lean_object* v_a_876_; lean_object* v___x_877_; lean_object* v___x_878_; 
v_a_876_ = lean_ctor_get(v___x_875_, 0);
lean_inc(v_a_876_);
lean_dec_ref_known(v___x_875_, 1);
v___x_877_ = lean_array_push(v_fst_830_, v_a_876_);
v___x_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_878_, 0, v___x_877_);
lean_ctor_set(v___x_878_, 1, v___x_850_);
v_a_823_ = v___x_878_;
goto v___jp_822_;
}
else
{
lean_object* v_a_879_; lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_886_; 
lean_dec_ref(v___x_850_);
lean_dec(v_fst_830_);
v_a_879_ = lean_ctor_get(v___x_875_, 0);
v_isSharedCheck_886_ = !lean_is_exclusive(v___x_875_);
if (v_isSharedCheck_886_ == 0)
{
v___x_881_ = v___x_875_;
v_isShared_882_ = v_isSharedCheck_886_;
goto v_resetjp_880_;
}
else
{
lean_inc(v_a_879_);
lean_dec(v___x_875_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_886_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v___x_884_; 
if (v_isShared_882_ == 0)
{
v___x_884_ = v___x_881_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v_a_879_);
v___x_884_ = v_reuseFailAlloc_885_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
return v___x_884_;
}
}
}
}
else
{
lean_dec(v___x_846_);
goto v___jp_869_;
}
}
else
{
lean_dec(v___x_846_);
goto v___jp_869_;
}
v___jp_869_:
{
lean_object* v___x_871_; 
if (v_isShared_833_ == 0)
{
lean_ctor_set(v___x_832_, 1, v___x_850_);
v___x_871_ = v___x_832_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v_fst_830_);
lean_ctor_set(v_reuseFailAlloc_872_, 1, v___x_850_);
v___x_871_ = v_reuseFailAlloc_872_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
v_a_823_ = v___x_871_;
goto v___jp_822_;
}
}
}
else
{
lean_object* v_a_887_; lean_object* v___x_889_; uint8_t v_isShared_890_; uint8_t v_isSharedCheck_894_; 
lean_dec_ref(v___x_850_);
lean_dec(v___x_846_);
lean_del_object(v___x_832_);
lean_dec(v_fst_830_);
v_a_887_ = lean_ctor_get(v___x_867_, 0);
v_isSharedCheck_894_ = !lean_is_exclusive(v___x_867_);
if (v_isSharedCheck_894_ == 0)
{
v___x_889_ = v___x_867_;
v_isShared_890_ = v_isSharedCheck_894_;
goto v_resetjp_888_;
}
else
{
lean_inc(v_a_887_);
lean_dec(v___x_867_);
v___x_889_ = lean_box(0);
v_isShared_890_ = v_isSharedCheck_894_;
goto v_resetjp_888_;
}
v_resetjp_888_:
{
lean_object* v___x_892_; 
if (v_isShared_890_ == 0)
{
v___x_892_ = v___x_889_;
goto v_reusejp_891_;
}
else
{
lean_object* v_reuseFailAlloc_893_; 
v_reuseFailAlloc_893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_893_, 0, v_a_887_);
v___x_892_ = v_reuseFailAlloc_893_;
goto v_reusejp_891_;
}
v_reusejp_891_:
{
return v___x_892_;
}
}
}
}
}
else
{
lean_object* v_a_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_902_; 
lean_dec_ref(v___x_850_);
lean_dec(v___x_846_);
lean_del_object(v___x_832_);
lean_dec(v_fst_830_);
v_a_895_ = lean_ctor_get(v___x_851_, 0);
v_isSharedCheck_902_ = !lean_is_exclusive(v___x_851_);
if (v_isSharedCheck_902_ == 0)
{
v___x_897_ = v___x_851_;
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_a_895_);
lean_dec(v___x_851_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v___x_900_; 
if (v_isShared_898_ == 0)
{
v___x_900_ = v___x_897_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_a_895_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
return v___x_900_;
}
}
}
}
}
}
}
}
v___jp_822_:
{
size_t v___x_824_; size_t v___x_825_; 
v___x_824_ = ((size_t)1ULL);
v___x_825_ = lean_usize_add(v_i_815_, v___x_824_);
v_i_815_ = v___x_825_;
v_b_816_ = v_a_823_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0___boxed(lean_object* v_skipIfPropOrEq_909_, lean_object* v_as_910_, lean_object* v_sz_911_, lean_object* v_i_912_, lean_object* v_b_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_){
_start:
{
uint8_t v_skipIfPropOrEq_boxed_919_; size_t v_sz_boxed_920_; size_t v_i_boxed_921_; lean_object* v_res_922_; 
v_skipIfPropOrEq_boxed_919_ = lean_unbox(v_skipIfPropOrEq_909_);
v_sz_boxed_920_ = lean_unbox_usize(v_sz_911_);
lean_dec(v_sz_911_);
v_i_boxed_921_ = lean_unbox_usize(v_i_912_);
lean_dec(v_i_912_);
v_res_922_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0(v_skipIfPropOrEq_boxed_919_, v_as_910_, v_sz_boxed_920_, v_i_boxed_921_, v_b_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
lean_dec(v___y_917_);
lean_dec_ref(v___y_916_);
lean_dec(v___y_915_);
lean_dec_ref(v___y_914_);
lean_dec_ref(v_as_910_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(lean_object* v_args1_923_, lean_object* v_args2_924_, uint8_t v_skipIfPropOrEq_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_){
_start:
{
lean_object* v___x_931_; lean_object* v_eqs_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; size_t v_sz_936_; size_t v___x_937_; lean_object* v___x_938_; 
v___x_931_ = lean_unsigned_to_nat(0u);
v_eqs_932_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_933_ = lean_array_get_size(v_args2_924_);
v___x_934_ = l_Array_toSubarray___redArg(v_args2_924_, v___x_931_, v___x_933_);
v___x_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_935_, 0, v_eqs_932_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v_sz_936_ = lean_array_size(v_args1_923_);
v___x_937_ = ((size_t)0ULL);
v___x_938_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0(v_skipIfPropOrEq_925_, v_args1_923_, v_sz_936_, v___x_937_, v___x_935_, v_a_926_, v_a_927_, v_a_928_, v_a_929_);
if (lean_obj_tag(v___x_938_) == 0)
{
lean_object* v_a_939_; lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_947_; 
v_a_939_ = lean_ctor_get(v___x_938_, 0);
v_isSharedCheck_947_ = !lean_is_exclusive(v___x_938_);
if (v_isSharedCheck_947_ == 0)
{
v___x_941_ = v___x_938_;
v_isShared_942_ = v_isSharedCheck_947_;
goto v_resetjp_940_;
}
else
{
lean_inc(v_a_939_);
lean_dec(v___x_938_);
v___x_941_ = lean_box(0);
v_isShared_942_ = v_isSharedCheck_947_;
goto v_resetjp_940_;
}
v_resetjp_940_:
{
lean_object* v_fst_943_; lean_object* v___x_945_; 
v_fst_943_ = lean_ctor_get(v_a_939_, 0);
lean_inc(v_fst_943_);
lean_dec(v_a_939_);
if (v_isShared_942_ == 0)
{
lean_ctor_set(v___x_941_, 0, v_fst_943_);
v___x_945_ = v___x_941_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_946_; 
v_reuseFailAlloc_946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_946_, 0, v_fst_943_);
v___x_945_ = v_reuseFailAlloc_946_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
return v___x_945_;
}
}
}
else
{
lean_object* v_a_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_955_; 
v_a_948_ = lean_ctor_get(v___x_938_, 0);
v_isSharedCheck_955_ = !lean_is_exclusive(v___x_938_);
if (v_isSharedCheck_955_ == 0)
{
v___x_950_ = v___x_938_;
v_isShared_951_ = v_isSharedCheck_955_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_a_948_);
lean_dec(v___x_938_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_955_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v___x_953_; 
if (v_isShared_951_ == 0)
{
v___x_953_ = v___x_950_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v_a_948_);
v___x_953_ = v_reuseFailAlloc_954_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
return v___x_953_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs___boxed(lean_object* v_args1_956_, lean_object* v_args2_957_, lean_object* v_skipIfPropOrEq_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_){
_start:
{
uint8_t v_skipIfPropOrEq_boxed_964_; lean_object* v_res_965_; 
v_skipIfPropOrEq_boxed_964_ = lean_unbox(v_skipIfPropOrEq_958_);
v_res_965_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v_args1_956_, v_args2_957_, v_skipIfPropOrEq_boxed_964_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
lean_dec(v_a_962_);
lean_dec_ref(v_a_961_);
lean_dec(v_a_960_);
lean_dec_ref(v_a_959_);
lean_dec_ref(v_args1_956_);
return v_res_965_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1(void){
_start:
{
lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_967_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__0));
v___x_968_ = l_Lean_stringToMessageData(v___x_967_);
return v___x_968_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3(void){
_start:
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__2));
v___x_971_ = l_Lean_stringToMessageData(v___x_970_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(lean_object* v_ctorName_972_){
_start:
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; 
v___x_973_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1);
v___x_974_ = l_Lean_MessageData_ofName(v_ctorName_972_);
v___x_975_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_975_, 0, v___x_973_);
lean_ctor_set(v___x_975_, 1, v___x_974_);
v___x_976_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3);
v___x_977_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_977_, 0, v___x_975_);
lean_ctor_set(v___x_977_, 1, v___x_976_);
return v___x_977_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(lean_object* v_msgData_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_){
_start:
{
lean_object* v___x_984_; lean_object* v_env_985_; uint8_t v___x_986_; lean_object* v_env_987_; lean_object* v___x_988_; lean_object* v_toCold_989_; lean_object* v_mctx_990_; lean_object* v_lctx_991_; lean_object* v_options_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_984_ = lean_st_ref_get(v___y_982_);
v_env_985_ = lean_ctor_get(v___x_984_, 0);
lean_inc_ref(v_env_985_);
lean_dec(v___x_984_);
v___x_986_ = 0;
v_env_987_ = l_Lean_Environment_setRecordingDeps(v_env_985_, v___x_986_);
v___x_988_ = lean_st_ref_get(v___y_980_);
v_toCold_989_ = lean_ctor_get(v___y_981_, 0);
v_mctx_990_ = lean_ctor_get(v___x_988_, 0);
lean_inc_ref(v_mctx_990_);
lean_dec(v___x_988_);
v_lctx_991_ = lean_ctor_get(v___y_979_, 2);
v_options_992_ = lean_ctor_get(v_toCold_989_, 2);
lean_inc_ref(v_options_992_);
lean_inc_ref(v_lctx_991_);
v___x_993_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_993_, 0, v_env_987_);
lean_ctor_set(v___x_993_, 1, v_mctx_990_);
lean_ctor_set(v___x_993_, 2, v_lctx_991_);
lean_ctor_set(v___x_993_, 3, v_options_992_);
v___x_994_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_994_, 0, v___x_993_);
lean_ctor_set(v___x_994_, 1, v_msgData_978_);
v___x_995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_995_, 0, v___x_994_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0___boxed(lean_object* v_msgData_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_){
_start:
{
lean_object* v_res_1002_; 
v_res_1002_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msgData_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
return v_res_1002_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(lean_object* v_msg_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_){
_start:
{
lean_object* v_ref_1009_; lean_object* v___x_1010_; lean_object* v_a_1011_; lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1019_; 
v_ref_1009_ = lean_ctor_get(v___y_1006_, 2);
v___x_1010_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msg_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_);
v_a_1011_ = lean_ctor_get(v___x_1010_, 0);
v_isSharedCheck_1019_ = !lean_is_exclusive(v___x_1010_);
if (v_isSharedCheck_1019_ == 0)
{
v___x_1013_ = v___x_1010_;
v_isShared_1014_ = v_isSharedCheck_1019_;
goto v_resetjp_1012_;
}
else
{
lean_inc(v_a_1011_);
lean_dec(v___x_1010_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1019_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
lean_object* v___x_1015_; lean_object* v___x_1017_; 
lean_inc(v_ref_1009_);
v___x_1015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1015_, 0, v_ref_1009_);
lean_ctor_set(v___x_1015_, 1, v_a_1011_);
if (v_isShared_1014_ == 0)
{
lean_ctor_set_tag(v___x_1013_, 1);
lean_ctor_set(v___x_1013_, 0, v___x_1015_);
v___x_1017_ = v___x_1013_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v___x_1015_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
return v___x_1017_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg___boxed(lean_object* v_msg_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
lean_object* v_res_1026_; 
v_res_1026_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v_msg_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
lean_dec(v___y_1024_);
lean_dec_ref(v___y_1023_);
lean_dec(v___y_1022_);
lean_dec_ref(v___y_1021_);
return v_res_1026_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(lean_object* v_ctorName_1027_, lean_object* v_mvarId_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_){
_start:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1034_ = l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(v_ctorName_1027_);
v___x_1035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1035_, 0, v_mvarId_1028_);
v___x_1036_ = l_Lean_indentD(v___x_1035_);
v___x_1037_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___x_1034_);
lean_ctor_set(v___x_1037_, 1, v___x_1036_);
v___x_1038_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_1037_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_);
return v___x_1038_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg___boxed(lean_object* v_ctorName_1039_, lean_object* v_mvarId_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_){
_start:
{
lean_object* v_res_1046_; 
v_res_1046_ = l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(v_ctorName_1039_, v_mvarId_1040_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_);
lean_dec(v_a_1044_);
lean_dec_ref(v_a_1043_);
lean_dec(v_a_1042_);
lean_dec_ref(v_a_1041_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure(lean_object* v_00_u03b1_1047_, lean_object* v_ctorName_1048_, lean_object* v_mvarId_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v___x_1055_; 
v___x_1055_ = l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(v_ctorName_1048_, v_mvarId_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___boxed(lean_object* v_00_u03b1_1056_, lean_object* v_ctorName_1057_, lean_object* v_mvarId_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure(v_00_u03b1_1056_, v_ctorName_1057_, v_mvarId_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_);
lean_dec(v_a_1062_);
lean_dec_ref(v_a_1061_);
lean_dec(v_a_1060_);
lean_dec_ref(v_a_1059_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0(lean_object* v_00_u03b1_1065_, lean_object* v_msg_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v___x_1072_; 
v___x_1072_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v_msg_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_);
return v___x_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___boxed(lean_object* v_00_u03b1_1073_, lean_object* v_msg_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v_res_1080_; 
v_res_1080_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0(v_00_u03b1_1073_, v_msg_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_);
lean_dec(v___y_1078_);
lean_dec_ref(v___y_1077_);
lean_dec(v___y_1076_);
lean_dec_ref(v___y_1075_);
return v_res_1080_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0(lean_object* v_ctorName_1081_, lean_object* v_as_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_){
_start:
{
if (lean_obj_tag(v_as_1082_) == 0)
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
lean_dec(v_ctorName_1081_);
v___x_1088_ = lean_box(0);
v___x_1089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
return v___x_1089_;
}
else
{
lean_object* v_head_1090_; lean_object* v_tail_1091_; lean_object* v___x_1092_; 
v_head_1090_ = lean_ctor_get(v_as_1082_, 0);
lean_inc_n(v_head_1090_, 2);
v_tail_1091_ = lean_ctor_get(v_as_1082_, 1);
lean_inc(v_tail_1091_);
lean_dec_ref_known(v_as_1082_, 2);
v___x_1092_ = l_Lean_MVarId_assumptionCore(v_head_1090_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
if (lean_obj_tag(v___x_1092_) == 0)
{
lean_object* v_a_1093_; uint8_t v___x_1094_; 
v_a_1093_ = lean_ctor_get(v___x_1092_, 0);
lean_inc(v_a_1093_);
lean_dec_ref_known(v___x_1092_, 1);
v___x_1094_ = lean_unbox(v_a_1093_);
lean_dec(v_a_1093_);
if (v___x_1094_ == 0)
{
lean_object* v___x_1095_; 
lean_dec(v_tail_1091_);
v___x_1095_ = l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(v_ctorName_1081_, v_head_1090_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
return v___x_1095_;
}
else
{
lean_dec(v_head_1090_);
v_as_1082_ = v_tail_1091_;
goto _start;
}
}
else
{
lean_object* v_a_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1104_; 
lean_dec(v_tail_1091_);
lean_dec(v_head_1090_);
lean_dec(v_ctorName_1081_);
v_a_1097_ = lean_ctor_get(v___x_1092_, 0);
v_isSharedCheck_1104_ = !lean_is_exclusive(v___x_1092_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1099_ = v___x_1092_;
v_isShared_1100_ = v_isSharedCheck_1104_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_a_1097_);
lean_dec(v___x_1092_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1104_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v___x_1102_; 
if (v_isShared_1100_ == 0)
{
v___x_1102_ = v___x_1099_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v_a_1097_);
v___x_1102_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
return v___x_1102_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0___boxed(lean_object* v_ctorName_1105_, lean_object* v_as_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
lean_object* v_res_1112_; 
v_res_1112_ = l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0(v_ctorName_1105_, v_as_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v___y_1108_);
lean_dec_ref(v___y_1107_);
return v_res_1112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption(lean_object* v_mvarId_1113_, lean_object* v_ctorName_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_){
_start:
{
lean_object* v___x_1120_; 
v___x_1120_ = l_Lean_MVarId_splitAndCore(v_mvarId_1113_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_);
if (lean_obj_tag(v___x_1120_) == 0)
{
lean_object* v_a_1121_; lean_object* v___x_1122_; 
v_a_1121_ = lean_ctor_get(v___x_1120_, 0);
lean_inc(v_a_1121_);
lean_dec_ref_known(v___x_1120_, 1);
v___x_1122_ = l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0(v_ctorName_1114_, v_a_1121_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_);
return v___x_1122_;
}
else
{
lean_object* v_a_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1130_; 
lean_dec(v_ctorName_1114_);
v_a_1123_ = lean_ctor_get(v___x_1120_, 0);
v_isSharedCheck_1130_ = !lean_is_exclusive(v___x_1120_);
if (v_isSharedCheck_1130_ == 0)
{
v___x_1125_ = v___x_1120_;
v_isShared_1126_ = v_isSharedCheck_1130_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_a_1123_);
lean_dec(v___x_1120_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1130_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v___x_1128_; 
if (v_isShared_1126_ == 0)
{
v___x_1128_ = v___x_1125_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v_a_1123_);
v___x_1128_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
return v___x_1128_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption___boxed(lean_object* v_mvarId_1131_, lean_object* v_ctorName_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_){
_start:
{
lean_object* v_res_1138_; 
v_res_1138_ = l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption(v_mvarId_1131_, v_ctorName_1132_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_);
lean_dec(v_a_1136_);
lean_dec_ref(v_a_1135_);
lean_dec(v_a_1134_);
lean_dec_ref(v_a_1133_);
return v_res_1138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheoremNameFor(lean_object* v_ctorName_1142_){
_start:
{
lean_object* v___x_1143_; lean_object* v___x_1144_; 
v___x_1143_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheoremNameFor___closed__1));
v___x_1144_ = l_Lean_Name_append(v_ctorName_1142_, v___x_1143_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveEqTheoremNameFor(lean_object* v_ctorName_1148_){
_start:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; 
v___x_1149_ = ((lean_object*)(l_Lean_Meta_mkInjectiveEqTheoremNameFor___closed__1));
v___x_1150_ = l_Lean_Name_append(v_ctorName_1148_, v___x_1149_);
return v___x_1150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0(lean_object* v_k_1151_, lean_object* v_b_1152_, lean_object* v_c_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v___x_1159_; 
lean_inc(v___y_1157_);
lean_inc_ref(v___y_1156_);
lean_inc(v___y_1155_);
lean_inc_ref(v___y_1154_);
v___x_1159_ = lean_apply_7(v_k_1151_, v_b_1152_, v_c_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, lean_box(0));
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed(lean_object* v_k_1160_, lean_object* v_b_1161_, lean_object* v_c_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_){
_start:
{
lean_object* v_res_1168_; 
v_res_1168_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0(v_k_1160_, v_b_1161_, v_c_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
lean_dec(v___y_1164_);
lean_dec_ref(v___y_1163_);
return v_res_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(lean_object* v_type_1169_, lean_object* v_k_1170_, uint8_t v_cleanupAnnotations_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
lean_object* v___f_1177_; uint8_t v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___f_1177_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1177_, 0, v_k_1170_);
v___x_1178_ = 0;
v___x_1179_ = lean_box(0);
v___x_1180_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_1178_, v___x_1179_, v_type_1169_, v___f_1177_, v_cleanupAnnotations_1171_, v___x_1178_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
if (lean_obj_tag(v___x_1180_) == 0)
{
lean_object* v_a_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1188_; 
v_a_1181_ = lean_ctor_get(v___x_1180_, 0);
v_isSharedCheck_1188_ = !lean_is_exclusive(v___x_1180_);
if (v_isSharedCheck_1188_ == 0)
{
v___x_1183_ = v___x_1180_;
v_isShared_1184_ = v_isSharedCheck_1188_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_a_1181_);
lean_dec(v___x_1180_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1188_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v___x_1186_; 
if (v_isShared_1184_ == 0)
{
v___x_1186_ = v___x_1183_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v_a_1181_);
v___x_1186_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
return v___x_1186_;
}
}
}
else
{
lean_object* v_a_1189_; lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1196_; 
v_a_1189_ = lean_ctor_get(v___x_1180_, 0);
v_isSharedCheck_1196_ = !lean_is_exclusive(v___x_1180_);
if (v_isSharedCheck_1196_ == 0)
{
v___x_1191_ = v___x_1180_;
v_isShared_1192_ = v_isSharedCheck_1196_;
goto v_resetjp_1190_;
}
else
{
lean_inc(v_a_1189_);
lean_dec(v___x_1180_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1196_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v___x_1194_; 
if (v_isShared_1192_ == 0)
{
v___x_1194_ = v___x_1191_;
goto v_reusejp_1193_;
}
else
{
lean_object* v_reuseFailAlloc_1195_; 
v_reuseFailAlloc_1195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1195_, 0, v_a_1189_);
v___x_1194_ = v_reuseFailAlloc_1195_;
goto v_reusejp_1193_;
}
v_reusejp_1193_:
{
return v___x_1194_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___boxed(lean_object* v_type_1197_, lean_object* v_k_1198_, lean_object* v_cleanupAnnotations_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1205_; lean_object* v_res_1206_; 
v_cleanupAnnotations_boxed_1205_ = lean_unbox(v_cleanupAnnotations_1199_);
v_res_1206_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v_type_1197_, v_k_1198_, v_cleanupAnnotations_boxed_1205_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_);
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1202_);
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
return v_res_1206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1(lean_object* v_00_u03b1_1207_, lean_object* v_type_1208_, lean_object* v_k_1209_, uint8_t v_cleanupAnnotations_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_){
_start:
{
lean_object* v___x_1216_; 
v___x_1216_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v_type_1208_, v_k_1209_, v_cleanupAnnotations_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___boxed(lean_object* v_00_u03b1_1217_, lean_object* v_type_1218_, lean_object* v_k_1219_, lean_object* v_cleanupAnnotations_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1226_; lean_object* v_res_1227_; 
v_cleanupAnnotations_boxed_1226_ = lean_unbox(v_cleanupAnnotations_1220_);
v_res_1227_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1(v_00_u03b1_1217_, v_type_1218_, v_k_1219_, v_cleanupAnnotations_boxed_1226_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_);
lean_dec(v___y_1224_);
lean_dec_ref(v___y_1223_);
lean_dec(v___y_1222_);
lean_dec_ref(v___y_1221_);
return v_res_1227_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; 
v___x_1228_ = lean_unsigned_to_nat(32u);
v___x_1229_ = lean_mk_empty_array_with_capacity(v___x_1228_);
v___x_1230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1230_, 0, v___x_1229_);
return v___x_1230_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1(void){
_start:
{
size_t v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1231_ = ((size_t)5ULL);
v___x_1232_ = lean_unsigned_to_nat(0u);
v___x_1233_ = lean_unsigned_to_nat(32u);
v___x_1234_ = lean_mk_empty_array_with_capacity(v___x_1233_);
v___x_1235_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0);
v___x_1236_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1236_, 0, v___x_1235_);
lean_ctor_set(v___x_1236_, 1, v___x_1234_);
lean_ctor_set(v___x_1236_, 2, v___x_1232_);
lean_ctor_set(v___x_1236_, 3, v___x_1232_);
lean_ctor_set_usize(v___x_1236_, 4, v___x_1231_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(lean_object* v___y_1237_){
_start:
{
lean_object* v___x_1239_; lean_object* v_traceState_1240_; lean_object* v_traces_1241_; lean_object* v___x_1242_; lean_object* v_traceState_1243_; lean_object* v_env_1244_; lean_object* v_nextMacroScope_1245_; lean_object* v_ngen_1246_; lean_object* v_auxDeclNGen_1247_; lean_object* v_cache_1248_; lean_object* v_recordedDeps_1249_; lean_object* v_messages_1250_; lean_object* v_infoState_1251_; lean_object* v_snapshotTasks_1252_; lean_object* v___x_1254_; uint8_t v_isShared_1255_; uint8_t v_isSharedCheck_1271_; 
v___x_1239_ = lean_st_ref_get(v___y_1237_);
v_traceState_1240_ = lean_ctor_get(v___x_1239_, 4);
lean_inc_ref(v_traceState_1240_);
lean_dec(v___x_1239_);
v_traces_1241_ = lean_ctor_get(v_traceState_1240_, 0);
lean_inc_ref(v_traces_1241_);
lean_dec_ref(v_traceState_1240_);
v___x_1242_ = lean_st_ref_take(v___y_1237_);
v_traceState_1243_ = lean_ctor_get(v___x_1242_, 4);
v_env_1244_ = lean_ctor_get(v___x_1242_, 0);
v_nextMacroScope_1245_ = lean_ctor_get(v___x_1242_, 1);
v_ngen_1246_ = lean_ctor_get(v___x_1242_, 2);
v_auxDeclNGen_1247_ = lean_ctor_get(v___x_1242_, 3);
v_cache_1248_ = lean_ctor_get(v___x_1242_, 5);
v_recordedDeps_1249_ = lean_ctor_get(v___x_1242_, 6);
v_messages_1250_ = lean_ctor_get(v___x_1242_, 7);
v_infoState_1251_ = lean_ctor_get(v___x_1242_, 8);
v_snapshotTasks_1252_ = lean_ctor_get(v___x_1242_, 9);
v_isSharedCheck_1271_ = !lean_is_exclusive(v___x_1242_);
if (v_isSharedCheck_1271_ == 0)
{
v___x_1254_ = v___x_1242_;
v_isShared_1255_ = v_isSharedCheck_1271_;
goto v_resetjp_1253_;
}
else
{
lean_inc(v_snapshotTasks_1252_);
lean_inc(v_infoState_1251_);
lean_inc(v_messages_1250_);
lean_inc(v_recordedDeps_1249_);
lean_inc(v_cache_1248_);
lean_inc(v_traceState_1243_);
lean_inc(v_auxDeclNGen_1247_);
lean_inc(v_ngen_1246_);
lean_inc(v_nextMacroScope_1245_);
lean_inc(v_env_1244_);
lean_dec(v___x_1242_);
v___x_1254_ = lean_box(0);
v_isShared_1255_ = v_isSharedCheck_1271_;
goto v_resetjp_1253_;
}
v_resetjp_1253_:
{
uint64_t v_tid_1256_; lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1269_; 
v_tid_1256_ = lean_ctor_get_uint64(v_traceState_1243_, sizeof(void*)*1);
v_isSharedCheck_1269_ = !lean_is_exclusive(v_traceState_1243_);
if (v_isSharedCheck_1269_ == 0)
{
lean_object* v_unused_1270_; 
v_unused_1270_ = lean_ctor_get(v_traceState_1243_, 0);
lean_dec(v_unused_1270_);
v___x_1258_ = v_traceState_1243_;
v_isShared_1259_ = v_isSharedCheck_1269_;
goto v_resetjp_1257_;
}
else
{
lean_dec(v_traceState_1243_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1269_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v___x_1260_; lean_object* v___x_1262_; 
v___x_1260_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1);
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 0, v___x_1260_);
v___x_1262_ = v___x_1258_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v___x_1260_);
lean_ctor_set_uint64(v_reuseFailAlloc_1268_, sizeof(void*)*1, v_tid_1256_);
v___x_1262_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
lean_object* v___x_1264_; 
if (v_isShared_1255_ == 0)
{
lean_ctor_set(v___x_1254_, 4, v___x_1262_);
v___x_1264_ = v___x_1254_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1267_; 
v_reuseFailAlloc_1267_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1267_, 0, v_env_1244_);
lean_ctor_set(v_reuseFailAlloc_1267_, 1, v_nextMacroScope_1245_);
lean_ctor_set(v_reuseFailAlloc_1267_, 2, v_ngen_1246_);
lean_ctor_set(v_reuseFailAlloc_1267_, 3, v_auxDeclNGen_1247_);
lean_ctor_set(v_reuseFailAlloc_1267_, 4, v___x_1262_);
lean_ctor_set(v_reuseFailAlloc_1267_, 5, v_cache_1248_);
lean_ctor_set(v_reuseFailAlloc_1267_, 6, v_recordedDeps_1249_);
lean_ctor_set(v_reuseFailAlloc_1267_, 7, v_messages_1250_);
lean_ctor_set(v_reuseFailAlloc_1267_, 8, v_infoState_1251_);
lean_ctor_set(v_reuseFailAlloc_1267_, 9, v_snapshotTasks_1252_);
v___x_1264_ = v_reuseFailAlloc_1267_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; 
v___x_1265_ = lean_st_ref_put(v___y_1237_, v___x_1264_);
v___x_1266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1266_, 0, v_traces_1241_);
return v___x_1266_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___boxed(lean_object* v___y_1272_, lean_object* v___y_1273_){
_start:
{
lean_object* v_res_1274_; 
v_res_1274_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v___y_1272_);
lean_dec(v___y_1272_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5(lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_){
_start:
{
lean_object* v___x_1280_; 
v___x_1280_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v___y_1278_);
return v___x_1280_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___boxed(lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_){
_start:
{
lean_object* v_res_1286_; 
v_res_1286_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5(v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_);
lean_dec(v___y_1284_);
lean_dec_ref(v___y_1283_);
lean_dec(v___y_1282_);
lean_dec_ref(v___y_1281_);
return v_res_1286_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(lean_object* v_opts_1287_, lean_object* v_opt_1288_){
_start:
{
lean_object* v_name_1289_; lean_object* v_defValue_1290_; lean_object* v_map_1291_; lean_object* v___x_1292_; 
v_name_1289_ = lean_ctor_get(v_opt_1288_, 0);
v_defValue_1290_ = lean_ctor_get(v_opt_1288_, 1);
v_map_1291_ = lean_ctor_get(v_opts_1287_, 0);
v___x_1292_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1291_, v_name_1289_);
if (lean_obj_tag(v___x_1292_) == 0)
{
uint8_t v___x_1293_; 
v___x_1293_ = lean_unbox(v_defValue_1290_);
return v___x_1293_;
}
else
{
lean_object* v_val_1294_; 
v_val_1294_ = lean_ctor_get(v___x_1292_, 0);
lean_inc(v_val_1294_);
lean_dec_ref_known(v___x_1292_, 1);
if (lean_obj_tag(v_val_1294_) == 1)
{
uint8_t v_v_1295_; 
v_v_1295_ = lean_ctor_get_uint8(v_val_1294_, 0);
lean_dec_ref_known(v_val_1294_, 0);
return v_v_1295_;
}
else
{
uint8_t v___x_1296_; 
lean_dec(v_val_1294_);
v___x_1296_ = lean_unbox(v_defValue_1290_);
return v___x_1296_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6___boxed(lean_object* v_opts_1297_, lean_object* v_opt_1298_){
_start:
{
uint8_t v_res_1299_; lean_object* v_r_1300_; 
v_res_1299_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_opts_1297_, v_opt_1298_);
lean_dec_ref(v_opt_1298_);
lean_dec_ref(v_opts_1297_);
v_r_1300_ = lean_box(v_res_1299_);
return v_r_1300_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0(lean_object* v_as_1307_, size_t v_sz_1308_, size_t v_i_1309_, lean_object* v_b_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
lean_object* v_a_1317_; uint8_t v___x_1321_; 
v___x_1321_ = lean_usize_dec_lt(v_i_1309_, v_sz_1308_);
if (v___x_1321_ == 0)
{
lean_object* v___x_1322_; 
v___x_1322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1322_, 0, v_b_1310_);
return v___x_1322_;
}
else
{
uint8_t v___x_1323_; lean_object* v_a_1324_; lean_object* v_proofs_1326_; lean_object* v___x_1328_; 
v___x_1323_ = 0;
v_a_1324_ = lean_array_uget_borrowed(v_as_1307_, v_i_1309_);
lean_inc(v_a_1324_);
v___x_1328_ = lean_infer_type(v_a_1324_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_);
if (lean_obj_tag(v___x_1328_) == 0)
{
lean_object* v_a_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; uint8_t v___x_1332_; 
v_a_1329_ = lean_ctor_get(v___x_1328_, 0);
lean_inc(v_a_1329_);
lean_dec_ref_known(v___x_1328_, 1);
v___x_1330_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__1));
v___x_1331_ = lean_unsigned_to_nat(3u);
v___x_1332_ = l_Lean_Expr_isAppOfArity(v_a_1329_, v___x_1330_, v___x_1331_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1333_; lean_object* v___x_1334_; uint8_t v___x_1335_; 
v___x_1333_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__3));
v___x_1334_ = lean_unsigned_to_nat(4u);
v___x_1335_ = l_Lean_Expr_isAppOfArity(v_a_1329_, v___x_1333_, v___x_1334_);
if (v___x_1335_ == 0)
{
lean_dec(v_a_1329_);
v_proofs_1326_ = v_b_1310_;
goto v___jp_1325_;
}
else
{
lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; uint8_t v___x_1340_; 
v___x_1336_ = l_Lean_Expr_appFn_x21(v_a_1329_);
v___x_1337_ = l_Lean_Expr_appFn_x21(v___x_1336_);
v___x_1338_ = l_Lean_Expr_appArg_x21(v___x_1337_);
v___x_1339_ = l_Lean_Expr_appArg_x21(v_a_1329_);
lean_dec(v_a_1329_);
v___x_1340_ = lean_expr_eqv(v___x_1338_, v___x_1339_);
lean_dec_ref(v___x_1339_);
lean_dec_ref(v___x_1338_);
if (v___x_1340_ == 0)
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; 
v___x_1341_ = l_Lean_Expr_appFn_x21(v___x_1337_);
lean_dec_ref(v___x_1337_);
v___x_1342_ = l_Lean_Expr_appArg_x21(v___x_1341_);
lean_dec_ref(v___x_1341_);
v___x_1343_ = l_Lean_Expr_appArg_x21(v___x_1336_);
lean_dec_ref(v___x_1336_);
v___x_1344_ = l_Lean_Meta_isExprDefEq(v___x_1342_, v___x_1343_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_);
if (lean_obj_tag(v___x_1344_) == 0)
{
lean_object* v_a_1345_; uint8_t v___x_1346_; 
v_a_1345_ = lean_ctor_get(v___x_1344_, 0);
lean_inc(v_a_1345_);
lean_dec_ref_known(v___x_1344_, 1);
v___x_1346_ = lean_unbox(v_a_1345_);
lean_dec(v_a_1345_);
if (v___x_1346_ == 0)
{
v_proofs_1326_ = v_b_1310_;
goto v___jp_1325_;
}
else
{
lean_object* v___x_1347_; 
lean_inc(v_a_1324_);
v___x_1347_ = l_Lean_Meta_mkEqOfHEq(v_a_1324_, v___x_1323_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_);
if (lean_obj_tag(v___x_1347_) == 0)
{
lean_object* v_a_1348_; lean_object* v___x_1349_; 
v_a_1348_ = lean_ctor_get(v___x_1347_, 0);
lean_inc(v_a_1348_);
lean_dec_ref_known(v___x_1347_, 1);
v___x_1349_ = lean_array_push(v_b_1310_, v_a_1348_);
v_a_1317_ = v___x_1349_;
goto v___jp_1316_;
}
else
{
lean_object* v_a_1350_; lean_object* v___x_1352_; uint8_t v_isShared_1353_; uint8_t v_isSharedCheck_1357_; 
lean_dec_ref(v_b_1310_);
v_a_1350_ = lean_ctor_get(v___x_1347_, 0);
v_isSharedCheck_1357_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1352_ = v___x_1347_;
v_isShared_1353_ = v_isSharedCheck_1357_;
goto v_resetjp_1351_;
}
else
{
lean_inc(v_a_1350_);
lean_dec(v___x_1347_);
v___x_1352_ = lean_box(0);
v_isShared_1353_ = v_isSharedCheck_1357_;
goto v_resetjp_1351_;
}
v_resetjp_1351_:
{
lean_object* v___x_1355_; 
if (v_isShared_1353_ == 0)
{
v___x_1355_ = v___x_1352_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_a_1350_);
v___x_1355_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
return v___x_1355_;
}
}
}
}
}
else
{
lean_object* v_a_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1365_; 
lean_dec_ref(v_b_1310_);
v_a_1358_ = lean_ctor_get(v___x_1344_, 0);
v_isSharedCheck_1365_ = !lean_is_exclusive(v___x_1344_);
if (v_isSharedCheck_1365_ == 0)
{
v___x_1360_ = v___x_1344_;
v_isShared_1361_ = v_isSharedCheck_1365_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_a_1358_);
lean_dec(v___x_1344_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1365_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v___x_1363_; 
if (v_isShared_1361_ == 0)
{
v___x_1363_ = v___x_1360_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v_a_1358_);
v___x_1363_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
return v___x_1363_;
}
}
}
}
else
{
lean_dec_ref(v___x_1337_);
lean_dec_ref(v___x_1336_);
v_a_1317_ = v_b_1310_;
goto v___jp_1316_;
}
}
}
else
{
lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; uint8_t v___x_1369_; 
v___x_1366_ = l_Lean_Expr_appFn_x21(v_a_1329_);
v___x_1367_ = l_Lean_Expr_appArg_x21(v___x_1366_);
lean_dec_ref(v___x_1366_);
v___x_1368_ = l_Lean_Expr_appArg_x21(v_a_1329_);
lean_dec(v_a_1329_);
v___x_1369_ = lean_expr_eqv(v___x_1367_, v___x_1368_);
lean_dec_ref(v___x_1368_);
lean_dec_ref(v___x_1367_);
if (v___x_1369_ == 0)
{
v_proofs_1326_ = v_b_1310_;
goto v___jp_1325_;
}
else
{
v_a_1317_ = v_b_1310_;
goto v___jp_1316_;
}
}
}
else
{
lean_object* v_a_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1377_; 
lean_dec_ref(v_b_1310_);
v_a_1370_ = lean_ctor_get(v___x_1328_, 0);
v_isSharedCheck_1377_ = !lean_is_exclusive(v___x_1328_);
if (v_isSharedCheck_1377_ == 0)
{
v___x_1372_ = v___x_1328_;
v_isShared_1373_ = v_isSharedCheck_1377_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_a_1370_);
lean_dec(v___x_1328_);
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
v___jp_1325_:
{
lean_object* v___x_1327_; 
lean_inc(v_a_1324_);
v___x_1327_ = lean_array_push(v_proofs_1326_, v_a_1324_);
v_a_1317_ = v___x_1327_;
goto v___jp_1316_;
}
}
v___jp_1316_:
{
size_t v___x_1318_; size_t v___x_1319_; 
v___x_1318_ = ((size_t)1ULL);
v___x_1319_ = lean_usize_add(v_i_1309_, v___x_1318_);
v_i_1309_ = v___x_1319_;
v_b_1310_ = v_a_1317_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___boxed(lean_object* v_as_1378_, lean_object* v_sz_1379_, lean_object* v_i_1380_, lean_object* v_b_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_){
_start:
{
size_t v_sz_boxed_1387_; size_t v_i_boxed_1388_; lean_object* v_res_1389_; 
v_sz_boxed_1387_ = lean_unbox_usize(v_sz_1379_);
lean_dec(v_sz_1379_);
v_i_boxed_1388_ = lean_unbox_usize(v_i_1380_);
lean_dec(v_i_1380_);
v_res_1389_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0(v_as_1378_, v_sz_boxed_1387_, v_i_boxed_1388_, v_b_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_);
lean_dec(v___y_1385_);
lean_dec_ref(v___y_1384_);
lean_dec(v___y_1383_);
lean_dec_ref(v___y_1382_);
lean_dec_ref(v_as_1378_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0(uint8_t v___x_1390_, uint8_t v___x_1391_, uint8_t v___x_1392_, lean_object* v_xs_1393_, lean_object* v_h_1394_, lean_object* v_a_1395_, lean_object* v_hs_1396_, lean_object* v_x_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_){
_start:
{
lean_object* v___x_1403_; size_t v_sz_1404_; size_t v___x_1405_; lean_object* v___x_1406_; 
v___x_1403_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v_sz_1404_ = lean_array_size(v_hs_1396_);
v___x_1405_ = ((size_t)0ULL);
v___x_1406_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0(v_hs_1396_, v_sz_1404_, v___x_1405_, v___x_1403_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_);
if (lean_obj_tag(v___x_1406_) == 0)
{
lean_object* v_a_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; 
v_a_1407_ = lean_ctor_get(v___x_1406_, 0);
lean_inc(v_a_1407_);
lean_dec_ref_known(v___x_1406_, 1);
v___x_1408_ = lean_array_to_list(v_a_1407_);
v___x_1409_ = l_Lean_Meta_mkAndIntroN(v___x_1408_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_);
if (lean_obj_tag(v___x_1409_) == 0)
{
lean_object* v_a_1410_; lean_object* v___x_1411_; 
v_a_1410_ = lean_ctor_get(v___x_1409_, 0);
lean_inc(v_a_1410_);
lean_dec_ref_known(v___x_1409_, 1);
v___x_1411_ = l_Lean_Meta_mkLambdaFVars(v_hs_1396_, v_a_1410_, v___x_1390_, v___x_1391_, v___x_1390_, v___x_1391_, v___x_1392_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_);
if (lean_obj_tag(v___x_1411_) == 0)
{
lean_object* v_a_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; 
v_a_1412_ = lean_ctor_get(v___x_1411_, 0);
lean_inc(v_a_1412_);
lean_dec_ref_known(v___x_1411_, 1);
v___x_1413_ = lean_array_push(v_xs_1393_, v_h_1394_);
v___x_1414_ = l_Lean_Expr_app___override(v_a_1395_, v_a_1412_);
v___x_1415_ = l_Lean_Meta_mkLambdaFVars(v___x_1413_, v___x_1414_, v___x_1390_, v___x_1391_, v___x_1390_, v___x_1391_, v___x_1392_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_);
lean_dec_ref(v___x_1413_);
return v___x_1415_;
}
else
{
lean_dec(v_a_1395_);
lean_dec_ref(v_h_1394_);
lean_dec_ref(v_xs_1393_);
return v___x_1411_;
}
}
else
{
lean_dec(v_a_1395_);
lean_dec_ref(v_h_1394_);
lean_dec_ref(v_xs_1393_);
return v___x_1409_;
}
}
else
{
lean_object* v_a_1416_; lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1423_; 
lean_dec(v_a_1395_);
lean_dec_ref(v_h_1394_);
lean_dec_ref(v_xs_1393_);
v_a_1416_ = lean_ctor_get(v___x_1406_, 0);
v_isSharedCheck_1423_ = !lean_is_exclusive(v___x_1406_);
if (v_isSharedCheck_1423_ == 0)
{
v___x_1418_ = v___x_1406_;
v_isShared_1419_ = v_isSharedCheck_1423_;
goto v_resetjp_1417_;
}
else
{
lean_inc(v_a_1416_);
lean_dec(v___x_1406_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1423_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
lean_object* v___x_1421_; 
if (v_isShared_1419_ == 0)
{
v___x_1421_ = v___x_1418_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v_a_1416_);
v___x_1421_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
return v___x_1421_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0___boxed(lean_object* v___x_1424_, lean_object* v___x_1425_, lean_object* v___x_1426_, lean_object* v_xs_1427_, lean_object* v_h_1428_, lean_object* v_a_1429_, lean_object* v_hs_1430_, lean_object* v_x_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_){
_start:
{
uint8_t v___x_15454__boxed_1437_; uint8_t v___x_15455__boxed_1438_; uint8_t v___x_15456__boxed_1439_; lean_object* v_res_1440_; 
v___x_15454__boxed_1437_ = lean_unbox(v___x_1424_);
v___x_15455__boxed_1438_ = lean_unbox(v___x_1425_);
v___x_15456__boxed_1439_ = lean_unbox(v___x_1426_);
v_res_1440_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0(v___x_15454__boxed_1437_, v___x_15455__boxed_1438_, v___x_15456__boxed_1439_, v_xs_1427_, v_h_1428_, v_a_1429_, v_hs_1430_, v_x_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_);
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec_ref(v_x_1431_);
lean_dec_ref(v_hs_1430_);
return v_res_1440_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1(uint8_t v___x_1441_, uint8_t v___x_1442_, uint8_t v___x_1443_, lean_object* v_xs_1444_, lean_object* v_andEqs_1445_, lean_object* v_h_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_){
_start:
{
lean_object* v___y_1453_; lean_object* v___x_1473_; uint8_t v_transparency_1474_; uint8_t v___x_1475_; uint8_t v___x_1476_; 
v___x_1473_ = l_Lean_Meta_Context_config(v___y_1447_);
v_transparency_1474_ = lean_ctor_get_uint8(v___x_1473_, 9);
lean_dec_ref(v___x_1473_);
v___x_1475_ = 1;
v___x_1476_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1474_, v___x_1475_);
if (v___x_1476_ == 0)
{
lean_object* v_keyedConfig_1477_; uint8_t v_trackZetaDelta_1478_; lean_object* v_zetaDeltaSet_1479_; lean_object* v_lctx_1480_; lean_object* v_localInstances_1481_; lean_object* v_defEqCtx_x3f_1482_; lean_object* v_synthPendingDepth_1483_; lean_object* v_customCanUnfoldPredicate_x3f_1484_; uint8_t v_univApprox_1485_; uint8_t v_inTypeClassResolution_1486_; uint8_t v_cacheInferType_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v_keyedConfig_1477_ = lean_ctor_get(v___y_1447_, 0);
v_trackZetaDelta_1478_ = lean_ctor_get_uint8(v___y_1447_, sizeof(void*)*7);
v_zetaDeltaSet_1479_ = lean_ctor_get(v___y_1447_, 1);
v_lctx_1480_ = lean_ctor_get(v___y_1447_, 2);
v_localInstances_1481_ = lean_ctor_get(v___y_1447_, 3);
v_defEqCtx_x3f_1482_ = lean_ctor_get(v___y_1447_, 4);
v_synthPendingDepth_1483_ = lean_ctor_get(v___y_1447_, 5);
v_customCanUnfoldPredicate_x3f_1484_ = lean_ctor_get(v___y_1447_, 6);
v_univApprox_1485_ = lean_ctor_get_uint8(v___y_1447_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1486_ = lean_ctor_get_uint8(v___y_1447_, sizeof(void*)*7 + 2);
v_cacheInferType_1487_ = lean_ctor_get_uint8(v___y_1447_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1477_);
v___x_1488_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1475_, v_keyedConfig_1477_);
lean_inc(v_customCanUnfoldPredicate_x3f_1484_);
lean_inc(v_synthPendingDepth_1483_);
lean_inc(v_defEqCtx_x3f_1482_);
lean_inc_ref(v_localInstances_1481_);
lean_inc_ref(v_lctx_1480_);
lean_inc(v_zetaDeltaSet_1479_);
v___x_1489_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1489_, 0, v___x_1488_);
lean_ctor_set(v___x_1489_, 1, v_zetaDeltaSet_1479_);
lean_ctor_set(v___x_1489_, 2, v_lctx_1480_);
lean_ctor_set(v___x_1489_, 3, v_localInstances_1481_);
lean_ctor_set(v___x_1489_, 4, v_defEqCtx_x3f_1482_);
lean_ctor_set(v___x_1489_, 5, v_synthPendingDepth_1483_);
lean_ctor_set(v___x_1489_, 6, v_customCanUnfoldPredicate_x3f_1484_);
lean_ctor_set_uint8(v___x_1489_, sizeof(void*)*7, v_trackZetaDelta_1478_);
lean_ctor_set_uint8(v___x_1489_, sizeof(void*)*7 + 1, v_univApprox_1485_);
lean_ctor_set_uint8(v___x_1489_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1486_);
lean_ctor_set_uint8(v___x_1489_, sizeof(void*)*7 + 3, v_cacheInferType_1487_);
lean_inc_ref(v_h_1446_);
v___x_1490_ = l_Lean_Meta_mkNoConfusion(v_andEqs_1445_, v_h_1446_, v___x_1489_, v___y_1448_, v___y_1449_, v___y_1450_);
lean_dec_ref_known(v___x_1489_, 7);
v___y_1453_ = v___x_1490_;
goto v___jp_1452_;
}
else
{
lean_object* v___x_1491_; 
lean_inc_ref(v_h_1446_);
v___x_1491_ = l_Lean_Meta_mkNoConfusion(v_andEqs_1445_, v_h_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
v___y_1453_ = v___x_1491_;
goto v___jp_1452_;
}
v___jp_1452_:
{
if (lean_obj_tag(v___y_1453_) == 0)
{
lean_object* v_a_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___f_1458_; lean_object* v___x_1459_; 
v_a_1454_ = lean_ctor_get(v___y_1453_, 0);
lean_inc_n(v_a_1454_, 2);
lean_dec_ref_known(v___y_1453_, 1);
v___x_1455_ = lean_box(v___x_1441_);
v___x_1456_ = lean_box(v___x_1442_);
v___x_1457_ = lean_box(v___x_1443_);
v___f_1458_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0___boxed), 13, 6);
lean_closure_set(v___f_1458_, 0, v___x_1455_);
lean_closure_set(v___f_1458_, 1, v___x_1456_);
lean_closure_set(v___f_1458_, 2, v___x_1457_);
lean_closure_set(v___f_1458_, 3, v_xs_1444_);
lean_closure_set(v___f_1458_, 4, v_h_1446_);
lean_closure_set(v___f_1458_, 5, v_a_1454_);
v___x_1459_ = lean_infer_type(v_a_1454_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
if (lean_obj_tag(v___x_1459_) == 0)
{
lean_object* v_a_1460_; lean_object* v___x_1461_; 
v_a_1460_ = lean_ctor_get(v___x_1459_, 0);
lean_inc(v_a_1460_);
lean_dec_ref_known(v___x_1459_, 1);
v___x_1461_ = l_Lean_Meta_whnfForall(v_a_1460_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
if (lean_obj_tag(v___x_1461_) == 0)
{
lean_object* v_a_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; 
v_a_1462_ = lean_ctor_get(v___x_1461_, 0);
lean_inc(v_a_1462_);
lean_dec_ref_known(v___x_1461_, 1);
v___x_1463_ = l_Lean_Expr_bindingDomain_x21(v_a_1462_);
lean_dec(v_a_1462_);
v___x_1464_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v___x_1463_, v___f_1458_, v___x_1441_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
return v___x_1464_;
}
else
{
lean_dec_ref(v___f_1458_);
return v___x_1461_;
}
}
else
{
lean_dec_ref(v___f_1458_);
return v___x_1459_;
}
}
else
{
lean_object* v_a_1465_; lean_object* v___x_1467_; uint8_t v_isShared_1468_; uint8_t v_isSharedCheck_1472_; 
lean_dec_ref(v_h_1446_);
lean_dec_ref(v_xs_1444_);
v_a_1465_ = lean_ctor_get(v___y_1453_, 0);
v_isSharedCheck_1472_ = !lean_is_exclusive(v___y_1453_);
if (v_isSharedCheck_1472_ == 0)
{
v___x_1467_ = v___y_1453_;
v_isShared_1468_ = v_isSharedCheck_1472_;
goto v_resetjp_1466_;
}
else
{
lean_inc(v_a_1465_);
lean_dec(v___y_1453_);
v___x_1467_ = lean_box(0);
v_isShared_1468_ = v_isSharedCheck_1472_;
goto v_resetjp_1466_;
}
v_resetjp_1466_:
{
lean_object* v___x_1470_; 
if (v_isShared_1468_ == 0)
{
v___x_1470_ = v___x_1467_;
goto v_reusejp_1469_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v_a_1465_);
v___x_1470_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1469_;
}
v_reusejp_1469_:
{
return v___x_1470_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1___boxed(lean_object* v___x_1492_, lean_object* v___x_1493_, lean_object* v___x_1494_, lean_object* v_xs_1495_, lean_object* v_andEqs_1496_, lean_object* v_h_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_){
_start:
{
uint8_t v___x_15527__boxed_1503_; uint8_t v___x_15528__boxed_1504_; uint8_t v___x_15529__boxed_1505_; lean_object* v_res_1506_; 
v___x_15527__boxed_1503_ = lean_unbox(v___x_1492_);
v___x_15528__boxed_1504_ = lean_unbox(v___x_1493_);
v___x_15529__boxed_1505_ = lean_unbox(v___x_1494_);
v_res_1506_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1(v___x_15527__boxed_1503_, v___x_15528__boxed_1504_, v___x_15529__boxed_1505_, v_xs_1495_, v_andEqs_1496_, v_h_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_);
lean_dec(v___y_1501_);
lean_dec_ref(v___y_1500_);
lean_dec(v___y_1499_);
lean_dec_ref(v___y_1498_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0(lean_object* v_k_1507_, lean_object* v_b_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_){
_start:
{
lean_object* v___x_1514_; 
lean_inc(v___y_1512_);
lean_inc_ref(v___y_1511_);
lean_inc(v___y_1510_);
lean_inc_ref(v___y_1509_);
v___x_1514_ = lean_apply_6(v_k_1507_, v_b_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_, lean_box(0));
return v___x_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0___boxed(lean_object* v_k_1515_, lean_object* v_b_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_){
_start:
{
lean_object* v_res_1522_; 
v_res_1522_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0(v_k_1515_, v_b_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_);
lean_dec(v___y_1520_);
lean_dec_ref(v___y_1519_);
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
return v_res_1522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(lean_object* v_name_1523_, uint8_t v_bi_1524_, lean_object* v_type_1525_, lean_object* v_k_1526_, uint8_t v_kind_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_){
_start:
{
lean_object* v___f_1533_; lean_object* v___x_1534_; 
v___f_1533_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1533_, 0, v_k_1526_);
v___x_1534_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1523_, v_bi_1524_, v_type_1525_, v___f_1533_, v_kind_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_);
if (lean_obj_tag(v___x_1534_) == 0)
{
lean_object* v_a_1535_; lean_object* v___x_1537_; uint8_t v_isShared_1538_; uint8_t v_isSharedCheck_1542_; 
v_a_1535_ = lean_ctor_get(v___x_1534_, 0);
v_isSharedCheck_1542_ = !lean_is_exclusive(v___x_1534_);
if (v_isSharedCheck_1542_ == 0)
{
v___x_1537_ = v___x_1534_;
v_isShared_1538_ = v_isSharedCheck_1542_;
goto v_resetjp_1536_;
}
else
{
lean_inc(v_a_1535_);
lean_dec(v___x_1534_);
v___x_1537_ = lean_box(0);
v_isShared_1538_ = v_isSharedCheck_1542_;
goto v_resetjp_1536_;
}
v_resetjp_1536_:
{
lean_object* v___x_1540_; 
if (v_isShared_1538_ == 0)
{
v___x_1540_ = v___x_1537_;
goto v_reusejp_1539_;
}
else
{
lean_object* v_reuseFailAlloc_1541_; 
v_reuseFailAlloc_1541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1541_, 0, v_a_1535_);
v___x_1540_ = v_reuseFailAlloc_1541_;
goto v_reusejp_1539_;
}
v_reusejp_1539_:
{
return v___x_1540_;
}
}
}
else
{
lean_object* v_a_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1550_; 
v_a_1543_ = lean_ctor_get(v___x_1534_, 0);
v_isSharedCheck_1550_ = !lean_is_exclusive(v___x_1534_);
if (v_isSharedCheck_1550_ == 0)
{
v___x_1545_ = v___x_1534_;
v_isShared_1546_ = v_isSharedCheck_1550_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_a_1543_);
lean_dec(v___x_1534_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1550_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v___x_1548_; 
if (v_isShared_1546_ == 0)
{
v___x_1548_ = v___x_1545_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v_a_1543_);
v___x_1548_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
return v___x_1548_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___boxed(lean_object* v_name_1551_, lean_object* v_bi_1552_, lean_object* v_type_1553_, lean_object* v_k_1554_, lean_object* v_kind_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
uint8_t v_bi_boxed_1561_; uint8_t v_kind_boxed_1562_; lean_object* v_res_1563_; 
v_bi_boxed_1561_ = lean_unbox(v_bi_1552_);
v_kind_boxed_1562_ = lean_unbox(v_kind_1555_);
v_res_1563_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(v_name_1551_, v_bi_boxed_1561_, v_type_1553_, v_k_1554_, v_kind_boxed_1562_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_);
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
return v_res_1563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(lean_object* v_name_1564_, lean_object* v_type_1565_, lean_object* v_k_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_){
_start:
{
uint8_t v___x_1572_; uint8_t v___x_1573_; lean_object* v___x_1574_; 
v___x_1572_ = 0;
v___x_1573_ = 0;
v___x_1574_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(v_name_1564_, v___x_1572_, v_type_1565_, v_k_1566_, v___x_1573_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_);
return v___x_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg___boxed(lean_object* v_name_1575_, lean_object* v_type_1576_, lean_object* v_k_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_){
_start:
{
lean_object* v_res_1583_; 
v_res_1583_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v_name_1575_, v_type_1576_, v_k_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_);
lean_dec(v___y_1581_);
lean_dec_ref(v___y_1580_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
return v_res_1583_;
}
}
static double _init_l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1584_; double v___x_1585_; 
v___x_1584_ = lean_unsigned_to_nat(0u);
v___x_1585_ = lean_float_of_nat(v___x_1584_);
return v___x_1585_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(lean_object* v_cls_1589_, lean_object* v_msg_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_){
_start:
{
lean_object* v_ref_1596_; lean_object* v___x_1597_; lean_object* v_a_1598_; lean_object* v___x_1600_; uint8_t v_isShared_1601_; uint8_t v_isSharedCheck_1643_; 
v_ref_1596_ = lean_ctor_get(v___y_1593_, 2);
v___x_1597_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msg_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_);
v_a_1598_ = lean_ctor_get(v___x_1597_, 0);
v_isSharedCheck_1643_ = !lean_is_exclusive(v___x_1597_);
if (v_isSharedCheck_1643_ == 0)
{
v___x_1600_ = v___x_1597_;
v_isShared_1601_ = v_isSharedCheck_1643_;
goto v_resetjp_1599_;
}
else
{
lean_inc(v_a_1598_);
lean_dec(v___x_1597_);
v___x_1600_ = lean_box(0);
v_isShared_1601_ = v_isSharedCheck_1643_;
goto v_resetjp_1599_;
}
v_resetjp_1599_:
{
lean_object* v___x_1602_; lean_object* v_traceState_1603_; lean_object* v_env_1604_; lean_object* v_nextMacroScope_1605_; lean_object* v_ngen_1606_; lean_object* v_auxDeclNGen_1607_; lean_object* v_cache_1608_; lean_object* v_recordedDeps_1609_; lean_object* v_messages_1610_; lean_object* v_infoState_1611_; lean_object* v_snapshotTasks_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1642_; 
v___x_1602_ = lean_st_ref_take(v___y_1594_);
v_traceState_1603_ = lean_ctor_get(v___x_1602_, 4);
v_env_1604_ = lean_ctor_get(v___x_1602_, 0);
v_nextMacroScope_1605_ = lean_ctor_get(v___x_1602_, 1);
v_ngen_1606_ = lean_ctor_get(v___x_1602_, 2);
v_auxDeclNGen_1607_ = lean_ctor_get(v___x_1602_, 3);
v_cache_1608_ = lean_ctor_get(v___x_1602_, 5);
v_recordedDeps_1609_ = lean_ctor_get(v___x_1602_, 6);
v_messages_1610_ = lean_ctor_get(v___x_1602_, 7);
v_infoState_1611_ = lean_ctor_get(v___x_1602_, 8);
v_snapshotTasks_1612_ = lean_ctor_get(v___x_1602_, 9);
v_isSharedCheck_1642_ = !lean_is_exclusive(v___x_1602_);
if (v_isSharedCheck_1642_ == 0)
{
v___x_1614_ = v___x_1602_;
v_isShared_1615_ = v_isSharedCheck_1642_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_snapshotTasks_1612_);
lean_inc(v_infoState_1611_);
lean_inc(v_messages_1610_);
lean_inc(v_recordedDeps_1609_);
lean_inc(v_cache_1608_);
lean_inc(v_traceState_1603_);
lean_inc(v_auxDeclNGen_1607_);
lean_inc(v_ngen_1606_);
lean_inc(v_nextMacroScope_1605_);
lean_inc(v_env_1604_);
lean_dec(v___x_1602_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1642_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
uint64_t v_tid_1616_; lean_object* v_traces_1617_; lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1641_; 
v_tid_1616_ = lean_ctor_get_uint64(v_traceState_1603_, sizeof(void*)*1);
v_traces_1617_ = lean_ctor_get(v_traceState_1603_, 0);
v_isSharedCheck_1641_ = !lean_is_exclusive(v_traceState_1603_);
if (v_isSharedCheck_1641_ == 0)
{
v___x_1619_ = v_traceState_1603_;
v_isShared_1620_ = v_isSharedCheck_1641_;
goto v_resetjp_1618_;
}
else
{
lean_inc(v_traces_1617_);
lean_dec(v_traceState_1603_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1641_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; double v___x_1623_; uint8_t v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1632_; 
v___x_1621_ = lean_box(0);
v___x_1622_ = lean_box(0);
v___x_1623_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0);
v___x_1624_ = 0;
v___x_1625_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1));
v___x_1626_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1626_, 0, v_cls_1589_);
lean_ctor_set(v___x_1626_, 1, v___x_1622_);
lean_ctor_set(v___x_1626_, 2, v___x_1625_);
lean_ctor_set_float(v___x_1626_, sizeof(void*)*3, v___x_1623_);
lean_ctor_set_float(v___x_1626_, sizeof(void*)*3 + 8, v___x_1623_);
lean_ctor_set_uint8(v___x_1626_, sizeof(void*)*3 + 16, v___x_1624_);
v___x_1627_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__2));
v___x_1628_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1628_, 0, v___x_1626_);
lean_ctor_set(v___x_1628_, 1, v_a_1598_);
lean_ctor_set(v___x_1628_, 2, v___x_1627_);
lean_inc(v_ref_1596_);
v___x_1629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1629_, 0, v_ref_1596_);
lean_ctor_set(v___x_1629_, 1, v___x_1628_);
v___x_1630_ = l_Lean_PersistentArray_push___redArg(v_traces_1617_, v___x_1629_);
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___x_1630_);
v___x_1632_ = v___x_1619_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1630_);
lean_ctor_set_uint64(v_reuseFailAlloc_1640_, sizeof(void*)*1, v_tid_1616_);
v___x_1632_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
lean_object* v___x_1634_; 
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 4, v___x_1632_);
v___x_1634_ = v___x_1614_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v_env_1604_);
lean_ctor_set(v_reuseFailAlloc_1639_, 1, v_nextMacroScope_1605_);
lean_ctor_set(v_reuseFailAlloc_1639_, 2, v_ngen_1606_);
lean_ctor_set(v_reuseFailAlloc_1639_, 3, v_auxDeclNGen_1607_);
lean_ctor_set(v_reuseFailAlloc_1639_, 4, v___x_1632_);
lean_ctor_set(v_reuseFailAlloc_1639_, 5, v_cache_1608_);
lean_ctor_set(v_reuseFailAlloc_1639_, 6, v_recordedDeps_1609_);
lean_ctor_set(v_reuseFailAlloc_1639_, 7, v_messages_1610_);
lean_ctor_set(v_reuseFailAlloc_1639_, 8, v_infoState_1611_);
lean_ctor_set(v_reuseFailAlloc_1639_, 9, v_snapshotTasks_1612_);
v___x_1634_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
lean_object* v___x_1635_; lean_object* v___x_1637_; 
v___x_1635_ = lean_st_ref_put(v___y_1594_, v___x_1634_);
if (v_isShared_1601_ == 0)
{
lean_ctor_set(v___x_1600_, 0, v___x_1621_);
v___x_1637_ = v___x_1600_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v___x_1621_);
v___x_1637_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
return v___x_1637_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___boxed(lean_object* v_cls_1644_, lean_object* v_msg_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_1644_, v_msg_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_);
lean_dec(v___y_1649_);
lean_dec_ref(v___y_1648_);
lean_dec(v___y_1647_);
lean_dec_ref(v___y_1646_);
return v_res_1651_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5(void){
_start:
{
lean_object* v___x_1659_; lean_object* v___x_1660_; 
v___x_1659_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__4));
v___x_1660_ = l_Lean_stringToMessageData(v___x_1659_);
return v___x_1660_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2(lean_object* v_eq_1661_, lean_object* v_andEqs_1662_, lean_object* v_xs_1663_, lean_object* v_name_1664_, lean_object* v_levelParams_1665_, lean_object* v_cls_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_){
_start:
{
lean_object* v___x_1672_; 
lean_inc_ref(v_andEqs_1662_);
lean_inc_ref(v_eq_1661_);
v___x_1672_ = l_Lean_mkArrow(v_eq_1661_, v_andEqs_1662_, v___y_1669_, v___y_1670_);
if (lean_obj_tag(v___x_1672_) == 0)
{
lean_object* v_a_1673_; uint8_t v___x_1674_; uint8_t v___x_1675_; uint8_t v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___f_1680_; lean_object* v___x_1681_; 
v_a_1673_ = lean_ctor_get(v___x_1672_, 0);
lean_inc(v_a_1673_);
lean_dec_ref_known(v___x_1672_, 1);
v___x_1674_ = 0;
v___x_1675_ = 1;
v___x_1676_ = 1;
v___x_1677_ = lean_box(v___x_1674_);
v___x_1678_ = lean_box(v___x_1675_);
v___x_1679_ = lean_box(v___x_1676_);
lean_inc_ref(v_xs_1663_);
v___f_1680_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1___boxed), 11, 5);
lean_closure_set(v___f_1680_, 0, v___x_1677_);
lean_closure_set(v___f_1680_, 1, v___x_1678_);
lean_closure_set(v___f_1680_, 2, v___x_1679_);
lean_closure_set(v___f_1680_, 3, v_xs_1663_);
lean_closure_set(v___f_1680_, 4, v_andEqs_1662_);
v___x_1681_ = l_Lean_Meta_mkForallFVars(v_xs_1663_, v_a_1673_, v___x_1674_, v___x_1675_, v___x_1675_, v___x_1676_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_);
lean_dec_ref(v_xs_1663_);
if (lean_obj_tag(v___x_1681_) == 0)
{
lean_object* v_a_1682_; lean_object* v___y_1684_; lean_object* v___y_1685_; lean_object* v___y_1686_; lean_object* v___y_1687_; lean_object* v_toCold_1715_; lean_object* v_options_1716_; uint8_t v_hasTrace_1717_; 
v_a_1682_ = lean_ctor_get(v___x_1681_, 0);
lean_inc(v_a_1682_);
lean_dec_ref_known(v___x_1681_, 1);
v_toCold_1715_ = lean_ctor_get(v___y_1669_, 0);
v_options_1716_ = lean_ctor_get(v_toCold_1715_, 2);
v_hasTrace_1717_ = lean_ctor_get_uint8(v_options_1716_, sizeof(void*)*1);
if (v_hasTrace_1717_ == 0)
{
lean_dec(v_cls_1666_);
v___y_1684_ = v___y_1667_;
v___y_1685_ = v___y_1668_;
v___y_1686_ = v___y_1669_;
v___y_1687_ = v___y_1670_;
goto v___jp_1683_;
}
else
{
lean_object* v_inheritedTraceOptions_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; uint8_t v___x_1721_; 
v_inheritedTraceOptions_1718_ = lean_ctor_get(v_toCold_1715_, 11);
v___x_1719_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__3));
lean_inc(v_cls_1666_);
v___x_1720_ = l_Lean_Name_append(v___x_1719_, v_cls_1666_);
v___x_1721_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1718_, v_options_1716_, v___x_1720_);
lean_dec(v___x_1720_);
if (v___x_1721_ == 0)
{
lean_dec(v_cls_1666_);
v___y_1684_ = v___y_1667_;
v___y_1685_ = v___y_1668_;
v___y_1686_ = v___y_1669_;
v___y_1687_ = v___y_1670_;
goto v___jp_1683_;
}
else
{
lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; 
v___x_1722_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
lean_inc(v_a_1682_);
v___x_1723_ = l_Lean_MessageData_ofExpr(v_a_1682_);
v___x_1724_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1724_, 0, v___x_1722_);
lean_ctor_set(v___x_1724_, 1, v___x_1723_);
v___x_1725_ = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_1666_, v___x_1724_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_);
if (lean_obj_tag(v___x_1725_) == 0)
{
lean_dec_ref_known(v___x_1725_, 1);
v___y_1684_ = v___y_1667_;
v___y_1685_ = v___y_1668_;
v___y_1686_ = v___y_1669_;
v___y_1687_ = v___y_1670_;
goto v___jp_1683_;
}
else
{
lean_dec(v_a_1682_);
lean_dec_ref(v___f_1680_);
lean_dec(v_levelParams_1665_);
lean_dec(v_name_1664_);
lean_dec_ref(v_eq_1661_);
return v___x_1725_;
}
}
}
v___jp_1683_:
{
lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1688_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__1));
v___x_1689_ = l_Lean_Core_mkFreshUserName(v___x_1688_, v___y_1686_, v___y_1687_);
if (lean_obj_tag(v___x_1689_) == 0)
{
lean_object* v_a_1690_; lean_object* v___x_1691_; 
v_a_1690_ = lean_ctor_get(v___x_1689_, 0);
lean_inc(v_a_1690_);
lean_dec_ref_known(v___x_1689_, 1);
v___x_1691_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v_a_1690_, v_eq_1661_, v___f_1680_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_);
if (lean_obj_tag(v___x_1691_) == 0)
{
lean_object* v_a_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v_a_1692_ = lean_ctor_get(v___x_1691_, 0);
lean_inc(v_a_1692_);
lean_dec_ref_known(v___x_1691_, 1);
lean_inc(v_name_1664_);
v___x_1693_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1693_, 0, v_name_1664_);
lean_ctor_set(v___x_1693_, 1, v_levelParams_1665_);
lean_ctor_set(v___x_1693_, 2, v_a_1682_);
v___x_1694_ = lean_box(0);
v___x_1695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1695_, 0, v_name_1664_);
lean_ctor_set(v___x_1695_, 1, v___x_1694_);
v___x_1696_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1696_, 0, v___x_1693_);
lean_ctor_set(v___x_1696_, 1, v_a_1692_);
lean_ctor_set(v___x_1696_, 2, v___x_1695_);
v___x_1697_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1697_, 0, v___x_1696_);
v___x_1698_ = l_Lean_addDecl(v___x_1697_, v___x_1674_, v___y_1686_, v___y_1687_);
return v___x_1698_;
}
else
{
lean_object* v_a_1699_; lean_object* v___x_1701_; uint8_t v_isShared_1702_; uint8_t v_isSharedCheck_1706_; 
lean_dec(v_a_1682_);
lean_dec(v_levelParams_1665_);
lean_dec(v_name_1664_);
v_a_1699_ = lean_ctor_get(v___x_1691_, 0);
v_isSharedCheck_1706_ = !lean_is_exclusive(v___x_1691_);
if (v_isSharedCheck_1706_ == 0)
{
v___x_1701_ = v___x_1691_;
v_isShared_1702_ = v_isSharedCheck_1706_;
goto v_resetjp_1700_;
}
else
{
lean_inc(v_a_1699_);
lean_dec(v___x_1691_);
v___x_1701_ = lean_box(0);
v_isShared_1702_ = v_isSharedCheck_1706_;
goto v_resetjp_1700_;
}
v_resetjp_1700_:
{
lean_object* v___x_1704_; 
if (v_isShared_1702_ == 0)
{
v___x_1704_ = v___x_1701_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1705_; 
v_reuseFailAlloc_1705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1705_, 0, v_a_1699_);
v___x_1704_ = v_reuseFailAlloc_1705_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
return v___x_1704_;
}
}
}
}
else
{
lean_object* v_a_1707_; lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1714_; 
lean_dec(v_a_1682_);
lean_dec_ref(v___f_1680_);
lean_dec(v_levelParams_1665_);
lean_dec(v_name_1664_);
lean_dec_ref(v_eq_1661_);
v_a_1707_ = lean_ctor_get(v___x_1689_, 0);
v_isSharedCheck_1714_ = !lean_is_exclusive(v___x_1689_);
if (v_isSharedCheck_1714_ == 0)
{
v___x_1709_ = v___x_1689_;
v_isShared_1710_ = v_isSharedCheck_1714_;
goto v_resetjp_1708_;
}
else
{
lean_inc(v_a_1707_);
lean_dec(v___x_1689_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1714_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v___x_1712_; 
if (v_isShared_1710_ == 0)
{
v___x_1712_ = v___x_1709_;
goto v_reusejp_1711_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v_a_1707_);
v___x_1712_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1711_;
}
v_reusejp_1711_:
{
return v___x_1712_;
}
}
}
}
}
else
{
lean_object* v_a_1726_; lean_object* v___x_1728_; uint8_t v_isShared_1729_; uint8_t v_isSharedCheck_1733_; 
lean_dec_ref(v___f_1680_);
lean_dec(v_cls_1666_);
lean_dec(v_levelParams_1665_);
lean_dec(v_name_1664_);
lean_dec_ref(v_eq_1661_);
v_a_1726_ = lean_ctor_get(v___x_1681_, 0);
v_isSharedCheck_1733_ = !lean_is_exclusive(v___x_1681_);
if (v_isSharedCheck_1733_ == 0)
{
v___x_1728_ = v___x_1681_;
v_isShared_1729_ = v_isSharedCheck_1733_;
goto v_resetjp_1727_;
}
else
{
lean_inc(v_a_1726_);
lean_dec(v___x_1681_);
v___x_1728_ = lean_box(0);
v_isShared_1729_ = v_isSharedCheck_1733_;
goto v_resetjp_1727_;
}
v_resetjp_1727_:
{
lean_object* v___x_1731_; 
if (v_isShared_1729_ == 0)
{
v___x_1731_ = v___x_1728_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v_a_1726_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
return v___x_1731_;
}
}
}
}
else
{
lean_object* v_a_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1741_; 
lean_dec(v_cls_1666_);
lean_dec(v_levelParams_1665_);
lean_dec(v_name_1664_);
lean_dec_ref(v_xs_1663_);
lean_dec_ref(v_andEqs_1662_);
lean_dec_ref(v_eq_1661_);
v_a_1734_ = lean_ctor_get(v___x_1672_, 0);
v_isSharedCheck_1741_ = !lean_is_exclusive(v___x_1672_);
if (v_isSharedCheck_1741_ == 0)
{
v___x_1736_ = v___x_1672_;
v_isShared_1737_ = v_isSharedCheck_1741_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_a_1734_);
lean_dec(v___x_1672_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1741_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
lean_object* v___x_1739_; 
if (v_isShared_1737_ == 0)
{
v___x_1739_ = v___x_1736_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1740_; 
v_reuseFailAlloc_1740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1740_, 0, v_a_1734_);
v___x_1739_ = v_reuseFailAlloc_1740_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
return v___x_1739_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___boxed(lean_object* v_eq_1742_, lean_object* v_andEqs_1743_, lean_object* v_xs_1744_, lean_object* v_name_1745_, lean_object* v_levelParams_1746_, lean_object* v_cls_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_){
_start:
{
lean_object* v_res_1753_; 
v_res_1753_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2(v_eq_1742_, v_andEqs_1743_, v_xs_1744_, v_name_1745_, v_levelParams_1746_, v_cls_1747_, v___y_1748_, v___y_1749_, v___y_1750_, v___y_1751_);
lean_dec(v___y_1751_);
lean_dec_ref(v___y_1750_);
lean_dec(v___y_1749_);
lean_dec_ref(v___y_1748_);
return v_res_1753_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___x_1755_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__0));
v___x_1756_ = l_Lean_stringToMessageData(v___x_1755_);
return v___x_1756_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3(void){
_start:
{
lean_object* v___x_1758_; lean_object* v___x_1759_; 
v___x_1758_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__2));
v___x_1759_ = l_Lean_stringToMessageData(v___x_1758_);
return v___x_1759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3(lean_object* v_name_1760_, lean_object* v_x_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_){
_start:
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; 
v___x_1767_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1);
v___x_1768_ = l_Lean_MessageData_ofName(v_name_1760_);
v___x_1769_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1767_);
lean_ctor_set(v___x_1769_, 1, v___x_1768_);
v___x_1770_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_1771_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1769_);
lean_ctor_set(v___x_1771_, 1, v___x_1770_);
v___x_1772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1771_);
return v___x_1772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___boxed(lean_object* v_name_1773_, lean_object* v_x_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_){
_start:
{
lean_object* v_res_1780_; 
v_res_1780_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3(v_name_1773_, v_x_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_);
lean_dec(v___y_1778_);
lean_dec_ref(v___y_1777_);
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
lean_dec_ref(v_x_1774_);
return v_res_1780_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5(size_t v_sz_1781_, size_t v_i_1782_, lean_object* v_bs_1783_){
_start:
{
uint8_t v___x_1784_; 
v___x_1784_ = lean_usize_dec_lt(v_i_1782_, v_sz_1781_);
if (v___x_1784_ == 0)
{
return v_bs_1783_;
}
else
{
lean_object* v_v_1785_; lean_object* v___x_1786_; lean_object* v_bs_x27_1787_; lean_object* v___x_1788_; uint8_t v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; size_t v___x_1792_; size_t v___x_1793_; lean_object* v___x_1794_; 
v_v_1785_ = lean_array_uget(v_bs_1783_, v_i_1782_);
v___x_1786_ = lean_unsigned_to_nat(0u);
v_bs_x27_1787_ = lean_array_uset(v_bs_1783_, v_i_1782_, v___x_1786_);
v___x_1788_ = l_Lean_Expr_fvarId_x21(v_v_1785_);
lean_dec(v_v_1785_);
v___x_1789_ = 1;
v___x_1790_ = lean_box(v___x_1789_);
v___x_1791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1788_);
lean_ctor_set(v___x_1791_, 1, v___x_1790_);
v___x_1792_ = ((size_t)1ULL);
v___x_1793_ = lean_usize_add(v_i_1782_, v___x_1792_);
v___x_1794_ = lean_array_uset(v_bs_x27_1787_, v_i_1782_, v___x_1791_);
v_i_1782_ = v___x_1793_;
v_bs_1783_ = v___x_1794_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5___boxed(lean_object* v_sz_1796_, lean_object* v_i_1797_, lean_object* v_bs_1798_){
_start:
{
size_t v_sz_boxed_1799_; size_t v_i_boxed_1800_; lean_object* v_res_1801_; 
v_sz_boxed_1799_ = lean_unbox_usize(v_sz_1796_);
lean_dec(v_sz_1796_);
v_i_boxed_1800_ = lean_unbox_usize(v_i_1797_);
lean_dec(v_i_1797_);
v_res_1801_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5(v_sz_boxed_1799_, v_i_boxed_1800_, v_bs_1798_);
return v_res_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(lean_object* v_bs_1802_, lean_object* v_k_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_){
_start:
{
lean_object* v___x_1809_; 
v___x_1809_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_box(0), v_bs_1802_, v_k_1803_, v___y_1804_, v___y_1805_, v___y_1806_, v___y_1807_);
if (lean_obj_tag(v___x_1809_) == 0)
{
lean_object* v_a_1810_; lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1817_; 
v_a_1810_ = lean_ctor_get(v___x_1809_, 0);
v_isSharedCheck_1817_ = !lean_is_exclusive(v___x_1809_);
if (v_isSharedCheck_1817_ == 0)
{
v___x_1812_ = v___x_1809_;
v_isShared_1813_ = v_isSharedCheck_1817_;
goto v_resetjp_1811_;
}
else
{
lean_inc(v_a_1810_);
lean_dec(v___x_1809_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1817_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
lean_object* v___x_1815_; 
if (v_isShared_1813_ == 0)
{
v___x_1815_ = v___x_1812_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v_a_1810_);
v___x_1815_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
return v___x_1815_;
}
}
}
else
{
lean_object* v_a_1818_; lean_object* v___x_1820_; uint8_t v_isShared_1821_; uint8_t v_isSharedCheck_1825_; 
v_a_1818_ = lean_ctor_get(v___x_1809_, 0);
v_isSharedCheck_1825_ = !lean_is_exclusive(v___x_1809_);
if (v_isSharedCheck_1825_ == 0)
{
v___x_1820_ = v___x_1809_;
v_isShared_1821_ = v_isSharedCheck_1825_;
goto v_resetjp_1819_;
}
else
{
lean_inc(v_a_1818_);
lean_dec(v___x_1809_);
v___x_1820_ = lean_box(0);
v_isShared_1821_ = v_isSharedCheck_1825_;
goto v_resetjp_1819_;
}
v_resetjp_1819_:
{
lean_object* v___x_1823_; 
if (v_isShared_1821_ == 0)
{
v___x_1823_ = v___x_1820_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v_a_1818_);
v___x_1823_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
return v___x_1823_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg___boxed(lean_object* v_bs_1826_, lean_object* v_k_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_){
_start:
{
lean_object* v_res_1833_; 
v_res_1833_ = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(v_bs_1826_, v_k_1827_, v___y_1828_, v___y_1829_, v___y_1830_, v___y_1831_);
lean_dec(v___y_1831_);
lean_dec_ref(v___y_1830_);
lean_dec(v___y_1829_);
lean_dec_ref(v___y_1828_);
lean_dec_ref(v_bs_1826_);
return v_res_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(lean_object* v_bs_1834_, lean_object* v_k_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_){
_start:
{
size_t v_sz_1841_; size_t v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; 
v_sz_1841_ = lean_array_size(v_bs_1834_);
v___x_1842_ = ((size_t)0ULL);
v___x_1843_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5(v_sz_1841_, v___x_1842_, v_bs_1834_);
v___x_1844_ = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(v___x_1843_, v_k_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_);
lean_dec_ref(v___x_1843_);
return v___x_1844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg___boxed(lean_object* v_bs_1845_, lean_object* v_k_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_bs_1845_, v_k_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
lean_dec(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v___y_1848_);
lean_dec_ref(v___y_1847_);
return v_res_1852_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12(lean_object* v_e_1853_){
_start:
{
if (lean_obj_tag(v_e_1853_) == 0)
{
uint8_t v___x_1854_; 
v___x_1854_ = 2;
return v___x_1854_;
}
else
{
uint8_t v___x_1855_; 
v___x_1855_ = 0;
return v___x_1855_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12___boxed(lean_object* v_e_1856_){
_start:
{
uint8_t v_res_1857_; lean_object* v_r_1858_; 
v_res_1857_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12(v_e_1856_);
lean_dec_ref(v_e_1856_);
v_r_1858_ = lean_box(v_res_1857_);
return v_r_1858_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11(size_t v_sz_1859_, size_t v_i_1860_, lean_object* v_bs_1861_){
_start:
{
uint8_t v___x_1862_; 
v___x_1862_ = lean_usize_dec_lt(v_i_1860_, v_sz_1859_);
if (v___x_1862_ == 0)
{
return v_bs_1861_;
}
else
{
lean_object* v_v_1863_; lean_object* v_msg_1864_; lean_object* v___x_1865_; lean_object* v_bs_x27_1866_; size_t v___x_1867_; size_t v___x_1868_; lean_object* v___x_1869_; 
v_v_1863_ = lean_array_uget_borrowed(v_bs_1861_, v_i_1860_);
v_msg_1864_ = lean_ctor_get(v_v_1863_, 1);
lean_inc_ref(v_msg_1864_);
v___x_1865_ = lean_unsigned_to_nat(0u);
v_bs_x27_1866_ = lean_array_uset(v_bs_1861_, v_i_1860_, v___x_1865_);
v___x_1867_ = ((size_t)1ULL);
v___x_1868_ = lean_usize_add(v_i_1860_, v___x_1867_);
v___x_1869_ = lean_array_uset(v_bs_x27_1866_, v_i_1860_, v_msg_1864_);
v_i_1860_ = v___x_1868_;
v_bs_1861_ = v___x_1869_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11___boxed(lean_object* v_sz_1871_, lean_object* v_i_1872_, lean_object* v_bs_1873_){
_start:
{
size_t v_sz_boxed_1874_; size_t v_i_boxed_1875_; lean_object* v_res_1876_; 
v_sz_boxed_1874_ = lean_unbox_usize(v_sz_1871_);
lean_dec(v_sz_1871_);
v_i_boxed_1875_ = lean_unbox_usize(v_i_1872_);
lean_dec(v_i_1872_);
v_res_1876_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11(v_sz_boxed_1874_, v_i_boxed_1875_, v_bs_1873_);
return v_res_1876_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10(lean_object* v_oldTraces_1877_, lean_object* v_data_1878_, lean_object* v_ref_1879_, lean_object* v_msg_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_){
_start:
{
lean_object* v_toCold_1886_; lean_object* v_currRecDepth_1887_; lean_object* v_ref_1888_; uint16_t v_optionFlags_1889_; uint8_t v_suppressElabErrors_1890_; uint8_t v_checkDeprecated_1891_; uint8_t v_isRecordingDeps_1892_; lean_object* v_ref_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v_traceState_1896_; lean_object* v_traces_1897_; lean_object* v___x_1898_; size_t v_sz_1899_; size_t v___x_1900_; lean_object* v___x_1901_; lean_object* v_msg_1902_; lean_object* v___x_1903_; lean_object* v_a_1904_; lean_object* v___x_1906_; uint8_t v_isShared_1907_; uint8_t v_isSharedCheck_1942_; 
v_toCold_1886_ = lean_ctor_get(v___y_1883_, 0);
v_currRecDepth_1887_ = lean_ctor_get(v___y_1883_, 1);
v_ref_1888_ = lean_ctor_get(v___y_1883_, 2);
v_optionFlags_1889_ = lean_ctor_get_uint16(v___y_1883_, sizeof(void*)*3);
v_suppressElabErrors_1890_ = lean_ctor_get_uint8(v___y_1883_, sizeof(void*)*3 + 2);
v_checkDeprecated_1891_ = lean_ctor_get_uint8(v___y_1883_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1892_ = lean_ctor_get_uint8(v___y_1883_, sizeof(void*)*3 + 4);
v_ref_1893_ = l_Lean_replaceRef(v_ref_1879_, v_ref_1888_);
lean_inc(v_currRecDepth_1887_);
lean_inc_ref(v_toCold_1886_);
v___x_1894_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1894_, 0, v_toCold_1886_);
lean_ctor_set(v___x_1894_, 1, v_currRecDepth_1887_);
lean_ctor_set(v___x_1894_, 2, v_ref_1893_);
lean_ctor_set_uint16(v___x_1894_, sizeof(void*)*3, v_optionFlags_1889_);
lean_ctor_set_uint8(v___x_1894_, sizeof(void*)*3 + 2, v_suppressElabErrors_1890_);
lean_ctor_set_uint8(v___x_1894_, sizeof(void*)*3 + 3, v_checkDeprecated_1891_);
lean_ctor_set_uint8(v___x_1894_, sizeof(void*)*3 + 4, v_isRecordingDeps_1892_);
v___x_1895_ = lean_st_ref_get(v___y_1884_);
v_traceState_1896_ = lean_ctor_get(v___x_1895_, 4);
lean_inc_ref(v_traceState_1896_);
lean_dec(v___x_1895_);
v_traces_1897_ = lean_ctor_get(v_traceState_1896_, 0);
lean_inc_ref(v_traces_1897_);
lean_dec_ref(v_traceState_1896_);
v___x_1898_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1897_);
lean_dec_ref(v_traces_1897_);
v_sz_1899_ = lean_array_size(v___x_1898_);
v___x_1900_ = ((size_t)0ULL);
v___x_1901_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11(v_sz_1899_, v___x_1900_, v___x_1898_);
v_msg_1902_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_1902_, 0, v_data_1878_);
lean_ctor_set(v_msg_1902_, 1, v_msg_1880_);
lean_ctor_set(v_msg_1902_, 2, v___x_1901_);
v___x_1903_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msg_1902_, v___y_1881_, v___y_1882_, v___x_1894_, v___y_1884_);
lean_dec_ref_known(v___x_1894_, 3);
v_a_1904_ = lean_ctor_get(v___x_1903_, 0);
v_isSharedCheck_1942_ = !lean_is_exclusive(v___x_1903_);
if (v_isSharedCheck_1942_ == 0)
{
v___x_1906_ = v___x_1903_;
v_isShared_1907_ = v_isSharedCheck_1942_;
goto v_resetjp_1905_;
}
else
{
lean_inc(v_a_1904_);
lean_dec(v___x_1903_);
v___x_1906_ = lean_box(0);
v_isShared_1907_ = v_isSharedCheck_1942_;
goto v_resetjp_1905_;
}
v_resetjp_1905_:
{
lean_object* v___x_1908_; lean_object* v_traceState_1909_; lean_object* v_env_1910_; lean_object* v_nextMacroScope_1911_; lean_object* v_ngen_1912_; lean_object* v_auxDeclNGen_1913_; lean_object* v_cache_1914_; lean_object* v_recordedDeps_1915_; lean_object* v_messages_1916_; lean_object* v_infoState_1917_; lean_object* v_snapshotTasks_1918_; lean_object* v___x_1920_; uint8_t v_isShared_1921_; uint8_t v_isSharedCheck_1941_; 
v___x_1908_ = lean_st_ref_take(v___y_1884_);
v_traceState_1909_ = lean_ctor_get(v___x_1908_, 4);
v_env_1910_ = lean_ctor_get(v___x_1908_, 0);
v_nextMacroScope_1911_ = lean_ctor_get(v___x_1908_, 1);
v_ngen_1912_ = lean_ctor_get(v___x_1908_, 2);
v_auxDeclNGen_1913_ = lean_ctor_get(v___x_1908_, 3);
v_cache_1914_ = lean_ctor_get(v___x_1908_, 5);
v_recordedDeps_1915_ = lean_ctor_get(v___x_1908_, 6);
v_messages_1916_ = lean_ctor_get(v___x_1908_, 7);
v_infoState_1917_ = lean_ctor_get(v___x_1908_, 8);
v_snapshotTasks_1918_ = lean_ctor_get(v___x_1908_, 9);
v_isSharedCheck_1941_ = !lean_is_exclusive(v___x_1908_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1920_ = v___x_1908_;
v_isShared_1921_ = v_isSharedCheck_1941_;
goto v_resetjp_1919_;
}
else
{
lean_inc(v_snapshotTasks_1918_);
lean_inc(v_infoState_1917_);
lean_inc(v_messages_1916_);
lean_inc(v_recordedDeps_1915_);
lean_inc(v_cache_1914_);
lean_inc(v_traceState_1909_);
lean_inc(v_auxDeclNGen_1913_);
lean_inc(v_ngen_1912_);
lean_inc(v_nextMacroScope_1911_);
lean_inc(v_env_1910_);
lean_dec(v___x_1908_);
v___x_1920_ = lean_box(0);
v_isShared_1921_ = v_isSharedCheck_1941_;
goto v_resetjp_1919_;
}
v_resetjp_1919_:
{
uint64_t v_tid_1922_; lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_1939_; 
v_tid_1922_ = lean_ctor_get_uint64(v_traceState_1909_, sizeof(void*)*1);
v_isSharedCheck_1939_ = !lean_is_exclusive(v_traceState_1909_);
if (v_isSharedCheck_1939_ == 0)
{
lean_object* v_unused_1940_; 
v_unused_1940_ = lean_ctor_get(v_traceState_1909_, 0);
lean_dec(v_unused_1940_);
v___x_1924_ = v_traceState_1909_;
v_isShared_1925_ = v_isSharedCheck_1939_;
goto v_resetjp_1923_;
}
else
{
lean_dec(v_traceState_1909_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_1939_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1930_; 
v___x_1926_ = lean_box(0);
v___x_1927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1927_, 0, v_ref_1879_);
lean_ctor_set(v___x_1927_, 1, v_a_1904_);
v___x_1928_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1877_, v___x_1927_);
if (v_isShared_1925_ == 0)
{
lean_ctor_set(v___x_1924_, 0, v___x_1928_);
v___x_1930_ = v___x_1924_;
goto v_reusejp_1929_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v___x_1928_);
lean_ctor_set_uint64(v_reuseFailAlloc_1938_, sizeof(void*)*1, v_tid_1922_);
v___x_1930_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1929_;
}
v_reusejp_1929_:
{
lean_object* v___x_1932_; 
if (v_isShared_1921_ == 0)
{
lean_ctor_set(v___x_1920_, 4, v___x_1930_);
v___x_1932_ = v___x_1920_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v_env_1910_);
lean_ctor_set(v_reuseFailAlloc_1937_, 1, v_nextMacroScope_1911_);
lean_ctor_set(v_reuseFailAlloc_1937_, 2, v_ngen_1912_);
lean_ctor_set(v_reuseFailAlloc_1937_, 3, v_auxDeclNGen_1913_);
lean_ctor_set(v_reuseFailAlloc_1937_, 4, v___x_1930_);
lean_ctor_set(v_reuseFailAlloc_1937_, 5, v_cache_1914_);
lean_ctor_set(v_reuseFailAlloc_1937_, 6, v_recordedDeps_1915_);
lean_ctor_set(v_reuseFailAlloc_1937_, 7, v_messages_1916_);
lean_ctor_set(v_reuseFailAlloc_1937_, 8, v_infoState_1917_);
lean_ctor_set(v_reuseFailAlloc_1937_, 9, v_snapshotTasks_1918_);
v___x_1932_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
lean_object* v___x_1933_; lean_object* v___x_1935_; 
v___x_1933_ = lean_st_ref_put(v___y_1884_, v___x_1932_);
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 0, v___x_1926_);
v___x_1935_ = v___x_1906_;
goto v_reusejp_1934_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v___x_1926_);
v___x_1935_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1934_;
}
v_reusejp_1934_:
{
return v___x_1935_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10___boxed(lean_object* v_oldTraces_1943_, lean_object* v_data_1944_, lean_object* v_ref_1945_, lean_object* v_msg_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_){
_start:
{
lean_object* v_res_1952_; 
v_res_1952_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10(v_oldTraces_1943_, v_data_1944_, v_ref_1945_, v_msg_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
lean_dec(v___y_1948_);
lean_dec_ref(v___y_1947_);
return v_res_1952_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(lean_object* v_x_1953_){
_start:
{
if (lean_obj_tag(v_x_1953_) == 0)
{
lean_object* v_a_1955_; lean_object* v___x_1957_; uint8_t v_isShared_1958_; uint8_t v_isSharedCheck_1962_; 
v_a_1955_ = lean_ctor_get(v_x_1953_, 0);
v_isSharedCheck_1962_ = !lean_is_exclusive(v_x_1953_);
if (v_isSharedCheck_1962_ == 0)
{
v___x_1957_ = v_x_1953_;
v_isShared_1958_ = v_isSharedCheck_1962_;
goto v_resetjp_1956_;
}
else
{
lean_inc(v_a_1955_);
lean_dec(v_x_1953_);
v___x_1957_ = lean_box(0);
v_isShared_1958_ = v_isSharedCheck_1962_;
goto v_resetjp_1956_;
}
v_resetjp_1956_:
{
lean_object* v___x_1960_; 
if (v_isShared_1958_ == 0)
{
lean_ctor_set_tag(v___x_1957_, 1);
v___x_1960_ = v___x_1957_;
goto v_reusejp_1959_;
}
else
{
lean_object* v_reuseFailAlloc_1961_; 
v_reuseFailAlloc_1961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1961_, 0, v_a_1955_);
v___x_1960_ = v_reuseFailAlloc_1961_;
goto v_reusejp_1959_;
}
v_reusejp_1959_:
{
return v___x_1960_;
}
}
}
else
{
lean_object* v_a_1963_; lean_object* v___x_1965_; uint8_t v_isShared_1966_; uint8_t v_isSharedCheck_1970_; 
v_a_1963_ = lean_ctor_get(v_x_1953_, 0);
v_isSharedCheck_1970_ = !lean_is_exclusive(v_x_1953_);
if (v_isSharedCheck_1970_ == 0)
{
v___x_1965_ = v_x_1953_;
v_isShared_1966_ = v_isSharedCheck_1970_;
goto v_resetjp_1964_;
}
else
{
lean_inc(v_a_1963_);
lean_dec(v_x_1953_);
v___x_1965_ = lean_box(0);
v_isShared_1966_ = v_isSharedCheck_1970_;
goto v_resetjp_1964_;
}
v_resetjp_1964_:
{
lean_object* v___x_1968_; 
if (v_isShared_1966_ == 0)
{
lean_ctor_set_tag(v___x_1965_, 0);
v___x_1968_ = v___x_1965_;
goto v_reusejp_1967_;
}
else
{
lean_object* v_reuseFailAlloc_1969_; 
v_reuseFailAlloc_1969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1969_, 0, v_a_1963_);
v___x_1968_ = v_reuseFailAlloc_1969_;
goto v_reusejp_1967_;
}
v_reusejp_1967_:
{
return v___x_1968_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg___boxed(lean_object* v_x_1971_, lean_object* v___y_1972_){
_start:
{
lean_object* v_res_1973_; 
v_res_1973_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_x_1971_);
return v_res_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(lean_object* v_opts_1974_, lean_object* v_opt_1975_){
_start:
{
lean_object* v_name_1976_; lean_object* v_defValue_1977_; lean_object* v_map_1978_; lean_object* v___x_1979_; 
v_name_1976_ = lean_ctor_get(v_opt_1975_, 0);
v_defValue_1977_ = lean_ctor_get(v_opt_1975_, 1);
v_map_1978_ = lean_ctor_get(v_opts_1974_, 0);
v___x_1979_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1978_, v_name_1976_);
if (lean_obj_tag(v___x_1979_) == 0)
{
lean_inc(v_defValue_1977_);
return v_defValue_1977_;
}
else
{
lean_object* v_val_1980_; 
v_val_1980_ = lean_ctor_get(v___x_1979_, 0);
lean_inc(v_val_1980_);
lean_dec_ref_known(v___x_1979_, 1);
if (lean_obj_tag(v_val_1980_) == 3)
{
lean_object* v_v_1981_; 
v_v_1981_ = lean_ctor_get(v_val_1980_, 0);
lean_inc(v_v_1981_);
lean_dec_ref_known(v_val_1980_, 1);
return v_v_1981_;
}
else
{
lean_dec(v_val_1980_);
lean_inc(v_defValue_1977_);
return v_defValue_1977_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13___boxed(lean_object* v_opts_1982_, lean_object* v_opt_1983_){
_start:
{
lean_object* v_res_1984_; 
v_res_1984_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(v_opts_1982_, v_opt_1983_);
lean_dec_ref(v_opt_1983_);
lean_dec_ref(v_opts_1982_);
return v_res_1984_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1(void){
_start:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; 
v___x_1986_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__0));
v___x_1987_ = l_Lean_stringToMessageData(v___x_1986_);
return v___x_1987_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__2(void){
_start:
{
lean_object* v___x_1988_; double v___x_1989_; 
v___x_1988_ = lean_unsigned_to_nat(1000u);
v___x_1989_ = lean_float_of_nat(v___x_1988_);
return v___x_1989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(lean_object* v_cls_1990_, uint8_t v_collapsed_1991_, lean_object* v_tag_1992_, lean_object* v_opts_1993_, uint8_t v_clsEnabled_1994_, lean_object* v_oldTraces_1995_, lean_object* v_msg_1996_, lean_object* v_resStartStop_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_){
_start:
{
lean_object* v_fst_2003_; lean_object* v_snd_2004_; lean_object* v___y_2006_; lean_object* v___y_2007_; lean_object* v_data_2008_; lean_object* v_fst_2011_; lean_object* v_snd_2012_; lean_object* v___x_2013_; uint8_t v___x_2014_; lean_object* v___y_2016_; lean_object* v_a_2017_; uint8_t v___y_2032_; double v___y_2064_; 
v_fst_2003_ = lean_ctor_get(v_resStartStop_1997_, 0);
lean_inc(v_fst_2003_);
v_snd_2004_ = lean_ctor_get(v_resStartStop_1997_, 1);
lean_inc(v_snd_2004_);
lean_dec_ref(v_resStartStop_1997_);
v_fst_2011_ = lean_ctor_get(v_snd_2004_, 0);
lean_inc(v_fst_2011_);
v_snd_2012_ = lean_ctor_get(v_snd_2004_, 1);
lean_inc(v_snd_2012_);
lean_dec(v_snd_2004_);
v___x_2013_ = l_Lean_trace_profiler;
v___x_2014_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_opts_1993_, v___x_2013_);
if (v___x_2014_ == 0)
{
v___y_2032_ = v___x_2014_;
goto v___jp_2031_;
}
else
{
lean_object* v___x_2069_; uint8_t v___x_2070_; 
v___x_2069_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2070_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_opts_1993_, v___x_2069_);
if (v___x_2070_ == 0)
{
lean_object* v___x_2071_; lean_object* v___x_2072_; double v___x_2073_; double v___x_2074_; double v___x_2075_; 
v___x_2071_ = l_Lean_trace_profiler_threshold;
v___x_2072_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(v_opts_1993_, v___x_2071_);
v___x_2073_ = lean_float_of_nat(v___x_2072_);
lean_dec(v___x_2072_);
v___x_2074_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__2);
v___x_2075_ = lean_float_div(v___x_2073_, v___x_2074_);
v___y_2064_ = v___x_2075_;
goto v___jp_2063_;
}
else
{
lean_object* v___x_2076_; lean_object* v___x_2077_; double v___x_2078_; 
v___x_2076_ = l_Lean_trace_profiler_threshold;
v___x_2077_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(v_opts_1993_, v___x_2076_);
v___x_2078_ = lean_float_of_nat(v___x_2077_);
lean_dec(v___x_2077_);
v___y_2064_ = v___x_2078_;
goto v___jp_2063_;
}
}
v___jp_2005_:
{
lean_object* v___x_2009_; 
lean_inc(v___y_2006_);
v___x_2009_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10(v_oldTraces_1995_, v_data_2008_, v___y_2006_, v___y_2007_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_);
if (lean_obj_tag(v___x_2009_) == 0)
{
lean_object* v___x_2010_; 
lean_dec_ref_known(v___x_2009_, 1);
v___x_2010_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_fst_2003_);
return v___x_2010_;
}
else
{
lean_dec(v_fst_2003_);
return v___x_2009_;
}
}
v___jp_2015_:
{
uint8_t v_result_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; double v___x_2021_; lean_object* v_data_2022_; 
v_result_2018_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12(v_fst_2003_);
v___x_2019_ = lean_box(v_result_2018_);
v___x_2020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2020_, 0, v___x_2019_);
v___x_2021_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0);
lean_inc_ref(v_tag_1992_);
lean_inc_ref(v___x_2020_);
lean_inc(v_cls_1990_);
v_data_2022_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2022_, 0, v_cls_1990_);
lean_ctor_set(v_data_2022_, 1, v___x_2020_);
lean_ctor_set(v_data_2022_, 2, v_tag_1992_);
lean_ctor_set_float(v_data_2022_, sizeof(void*)*3, v___x_2021_);
lean_ctor_set_float(v_data_2022_, sizeof(void*)*3 + 8, v___x_2021_);
lean_ctor_set_uint8(v_data_2022_, sizeof(void*)*3 + 16, v_collapsed_1991_);
if (v___x_2014_ == 0)
{
lean_dec_ref_known(v___x_2020_, 1);
lean_dec(v_snd_2012_);
lean_dec(v_fst_2011_);
lean_dec_ref(v_tag_1992_);
lean_dec(v_cls_1990_);
v___y_2006_ = v___y_2016_;
v___y_2007_ = v_a_2017_;
v_data_2008_ = v_data_2022_;
goto v___jp_2005_;
}
else
{
lean_object* v_data_2023_; double v___x_2024_; double v___x_2025_; 
lean_dec_ref_known(v_data_2022_, 3);
v_data_2023_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2023_, 0, v_cls_1990_);
lean_ctor_set(v_data_2023_, 1, v___x_2020_);
lean_ctor_set(v_data_2023_, 2, v_tag_1992_);
v___x_2024_ = lean_unbox_float(v_fst_2011_);
lean_dec(v_fst_2011_);
lean_ctor_set_float(v_data_2023_, sizeof(void*)*3, v___x_2024_);
v___x_2025_ = lean_unbox_float(v_snd_2012_);
lean_dec(v_snd_2012_);
lean_ctor_set_float(v_data_2023_, sizeof(void*)*3 + 8, v___x_2025_);
lean_ctor_set_uint8(v_data_2023_, sizeof(void*)*3 + 16, v_collapsed_1991_);
v___y_2006_ = v___y_2016_;
v___y_2007_ = v_a_2017_;
v_data_2008_ = v_data_2023_;
goto v___jp_2005_;
}
}
v___jp_2026_:
{
lean_object* v_ref_2027_; lean_object* v___x_2028_; 
v_ref_2027_ = lean_ctor_get(v___y_2000_, 2);
lean_inc(v___y_2001_);
lean_inc_ref(v___y_2000_);
lean_inc(v___y_1999_);
lean_inc_ref(v___y_1998_);
lean_inc(v_fst_2003_);
v___x_2028_ = lean_apply_6(v_msg_1996_, v_fst_2003_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_, lean_box(0));
if (lean_obj_tag(v___x_2028_) == 0)
{
lean_object* v_a_2029_; 
v_a_2029_ = lean_ctor_get(v___x_2028_, 0);
lean_inc(v_a_2029_);
lean_dec_ref_known(v___x_2028_, 1);
v___y_2016_ = v_ref_2027_;
v_a_2017_ = v_a_2029_;
goto v___jp_2015_;
}
else
{
lean_object* v___x_2030_; 
lean_dec_ref_known(v___x_2028_, 1);
v___x_2030_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1);
v___y_2016_ = v_ref_2027_;
v_a_2017_ = v___x_2030_;
goto v___jp_2015_;
}
}
v___jp_2031_:
{
if (v_clsEnabled_1994_ == 0)
{
if (v___y_2032_ == 0)
{
lean_object* v___x_2033_; lean_object* v_traceState_2034_; lean_object* v_env_2035_; lean_object* v_nextMacroScope_2036_; lean_object* v_ngen_2037_; lean_object* v_auxDeclNGen_2038_; lean_object* v_cache_2039_; lean_object* v_recordedDeps_2040_; lean_object* v_messages_2041_; lean_object* v_infoState_2042_; lean_object* v_snapshotTasks_2043_; lean_object* v___x_2045_; uint8_t v_isShared_2046_; uint8_t v_isSharedCheck_2062_; 
lean_dec(v_snd_2012_);
lean_dec(v_fst_2011_);
lean_dec_ref(v_msg_1996_);
lean_dec_ref(v_tag_1992_);
lean_dec(v_cls_1990_);
v___x_2033_ = lean_st_ref_take(v___y_2001_);
v_traceState_2034_ = lean_ctor_get(v___x_2033_, 4);
v_env_2035_ = lean_ctor_get(v___x_2033_, 0);
v_nextMacroScope_2036_ = lean_ctor_get(v___x_2033_, 1);
v_ngen_2037_ = lean_ctor_get(v___x_2033_, 2);
v_auxDeclNGen_2038_ = lean_ctor_get(v___x_2033_, 3);
v_cache_2039_ = lean_ctor_get(v___x_2033_, 5);
v_recordedDeps_2040_ = lean_ctor_get(v___x_2033_, 6);
v_messages_2041_ = lean_ctor_get(v___x_2033_, 7);
v_infoState_2042_ = lean_ctor_get(v___x_2033_, 8);
v_snapshotTasks_2043_ = lean_ctor_get(v___x_2033_, 9);
v_isSharedCheck_2062_ = !lean_is_exclusive(v___x_2033_);
if (v_isSharedCheck_2062_ == 0)
{
v___x_2045_ = v___x_2033_;
v_isShared_2046_ = v_isSharedCheck_2062_;
goto v_resetjp_2044_;
}
else
{
lean_inc(v_snapshotTasks_2043_);
lean_inc(v_infoState_2042_);
lean_inc(v_messages_2041_);
lean_inc(v_recordedDeps_2040_);
lean_inc(v_cache_2039_);
lean_inc(v_traceState_2034_);
lean_inc(v_auxDeclNGen_2038_);
lean_inc(v_ngen_2037_);
lean_inc(v_nextMacroScope_2036_);
lean_inc(v_env_2035_);
lean_dec(v___x_2033_);
v___x_2045_ = lean_box(0);
v_isShared_2046_ = v_isSharedCheck_2062_;
goto v_resetjp_2044_;
}
v_resetjp_2044_:
{
uint64_t v_tid_2047_; lean_object* v_traces_2048_; lean_object* v___x_2050_; uint8_t v_isShared_2051_; uint8_t v_isSharedCheck_2061_; 
v_tid_2047_ = lean_ctor_get_uint64(v_traceState_2034_, sizeof(void*)*1);
v_traces_2048_ = lean_ctor_get(v_traceState_2034_, 0);
v_isSharedCheck_2061_ = !lean_is_exclusive(v_traceState_2034_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2050_ = v_traceState_2034_;
v_isShared_2051_ = v_isSharedCheck_2061_;
goto v_resetjp_2049_;
}
else
{
lean_inc(v_traces_2048_);
lean_dec(v_traceState_2034_);
v___x_2050_ = lean_box(0);
v_isShared_2051_ = v_isSharedCheck_2061_;
goto v_resetjp_2049_;
}
v_resetjp_2049_:
{
lean_object* v___x_2052_; lean_object* v___x_2054_; 
v___x_2052_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1995_, v_traces_2048_);
lean_dec_ref(v_traces_2048_);
if (v_isShared_2051_ == 0)
{
lean_ctor_set(v___x_2050_, 0, v___x_2052_);
v___x_2054_ = v___x_2050_;
goto v_reusejp_2053_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v___x_2052_);
lean_ctor_set_uint64(v_reuseFailAlloc_2060_, sizeof(void*)*1, v_tid_2047_);
v___x_2054_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2053_;
}
v_reusejp_2053_:
{
lean_object* v___x_2056_; 
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v___x_2054_);
v___x_2056_ = v___x_2045_;
goto v_reusejp_2055_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v_env_2035_);
lean_ctor_set(v_reuseFailAlloc_2059_, 1, v_nextMacroScope_2036_);
lean_ctor_set(v_reuseFailAlloc_2059_, 2, v_ngen_2037_);
lean_ctor_set(v_reuseFailAlloc_2059_, 3, v_auxDeclNGen_2038_);
lean_ctor_set(v_reuseFailAlloc_2059_, 4, v___x_2054_);
lean_ctor_set(v_reuseFailAlloc_2059_, 5, v_cache_2039_);
lean_ctor_set(v_reuseFailAlloc_2059_, 6, v_recordedDeps_2040_);
lean_ctor_set(v_reuseFailAlloc_2059_, 7, v_messages_2041_);
lean_ctor_set(v_reuseFailAlloc_2059_, 8, v_infoState_2042_);
lean_ctor_set(v_reuseFailAlloc_2059_, 9, v_snapshotTasks_2043_);
v___x_2056_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2055_;
}
v_reusejp_2055_:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; 
v___x_2057_ = lean_st_ref_put(v___y_2001_, v___x_2056_);
v___x_2058_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_fst_2003_);
return v___x_2058_;
}
}
}
}
}
else
{
goto v___jp_2026_;
}
}
else
{
goto v___jp_2026_;
}
}
v___jp_2063_:
{
double v___x_2065_; double v___x_2066_; double v___x_2067_; uint8_t v___x_2068_; 
v___x_2065_ = lean_unbox_float(v_snd_2012_);
v___x_2066_ = lean_unbox_float(v_fst_2011_);
v___x_2067_ = lean_float_sub(v___x_2065_, v___x_2066_);
v___x_2068_ = lean_float_decLt(v___y_2064_, v___x_2067_);
v___y_2032_ = v___x_2068_;
goto v___jp_2031_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___boxed(lean_object* v_cls_2079_, lean_object* v_collapsed_2080_, lean_object* v_tag_2081_, lean_object* v_opts_2082_, lean_object* v_clsEnabled_2083_, lean_object* v_oldTraces_2084_, lean_object* v_msg_2085_, lean_object* v_resStartStop_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_){
_start:
{
uint8_t v_collapsed_boxed_2092_; uint8_t v_clsEnabled_boxed_2093_; lean_object* v_res_2094_; 
v_collapsed_boxed_2092_ = lean_unbox(v_collapsed_2080_);
v_clsEnabled_boxed_2093_ = lean_unbox(v_clsEnabled_2083_);
v_res_2094_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_2079_, v_collapsed_boxed_2092_, v_tag_2081_, v_opts_2082_, v_clsEnabled_boxed_2093_, v_oldTraces_2084_, v_msg_2085_, v_resStartStop_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_);
lean_dec(v___y_2090_);
lean_dec_ref(v___y_2089_);
lean_dec(v___y_2088_);
lean_dec_ref(v___y_2087_);
lean_dec_ref(v_opts_2082_);
return v_res_2094_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3(void){
_start:
{
lean_object* v_cls_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v_cls_2100_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_2101_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__3));
v___x_2102_ = l_Lean_Name_append(v___x_2101_, v_cls_2100_);
return v___x_2102_;
}
}
static double _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4(void){
_start:
{
lean_object* v___x_2103_; double v___x_2104_; 
v___x_2103_ = lean_unsigned_to_nat(1000000000u);
v___x_2104_ = lean_float_of_nat(v___x_2103_);
return v___x_2104_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem(lean_object* v_ctorVal_2105_, lean_object* v_xs_2106_, lean_object* v_eq_2107_, lean_object* v_andEqs_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_){
_start:
{
lean_object* v_toConstantVal_2114_; lean_object* v_toCold_2115_; lean_object* v_options_2116_; lean_object* v_name_2117_; lean_object* v_levelParams_2118_; lean_object* v_inheritedTraceOptions_2119_; uint8_t v_hasTrace_2120_; lean_object* v_name_2121_; lean_object* v_cls_2122_; lean_object* v___f_2123_; 
v_toConstantVal_2114_ = lean_ctor_get(v_ctorVal_2105_, 0);
lean_inc_ref(v_toConstantVal_2114_);
lean_dec_ref(v_ctorVal_2105_);
v_toCold_2115_ = lean_ctor_get(v_a_2111_, 0);
v_options_2116_ = lean_ctor_get(v_toCold_2115_, 2);
v_name_2117_ = lean_ctor_get(v_toConstantVal_2114_, 0);
lean_inc(v_name_2117_);
v_levelParams_2118_ = lean_ctor_get(v_toConstantVal_2114_, 1);
lean_inc(v_levelParams_2118_);
lean_dec_ref(v_toConstantVal_2114_);
v_inheritedTraceOptions_2119_ = lean_ctor_get(v_toCold_2115_, 11);
v_hasTrace_2120_ = lean_ctor_get_uint8(v_options_2116_, sizeof(void*)*1);
v_name_2121_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2117_);
v_cls_2122_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
lean_inc(v_name_2121_);
lean_inc_ref(v_xs_2106_);
v___f_2123_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___boxed), 11, 6);
lean_closure_set(v___f_2123_, 0, v_eq_2107_);
lean_closure_set(v___f_2123_, 1, v_andEqs_2108_);
lean_closure_set(v___f_2123_, 2, v_xs_2106_);
lean_closure_set(v___f_2123_, 3, v_name_2121_);
lean_closure_set(v___f_2123_, 4, v_levelParams_2118_);
lean_closure_set(v___f_2123_, 5, v_cls_2122_);
if (v_hasTrace_2120_ == 0)
{
lean_object* v___x_2124_; 
lean_dec(v_name_2121_);
v___x_2124_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_2106_, v___f_2123_, v_a_2109_, v_a_2110_, v_a_2111_, v_a_2112_);
return v___x_2124_;
}
else
{
lean_object* v___f_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; uint8_t v___x_2128_; lean_object* v___y_2130_; lean_object* v___y_2131_; lean_object* v_a_2132_; lean_object* v___y_2145_; lean_object* v___y_2146_; lean_object* v_a_2147_; 
v___f_2125_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___boxed), 7, 1);
lean_closure_set(v___f_2125_, 0, v_name_2121_);
v___x_2126_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1));
v___x_2127_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3);
v___x_2128_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2119_, v_options_2116_, v___x_2127_);
if (v___x_2128_ == 0)
{
lean_object* v___x_2197_; uint8_t v___x_2198_; 
v___x_2197_ = l_Lean_trace_profiler;
v___x_2198_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_2116_, v___x_2197_);
if (v___x_2198_ == 0)
{
lean_object* v___x_2199_; 
lean_dec_ref(v___f_2125_);
v___x_2199_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_2106_, v___f_2123_, v_a_2109_, v_a_2110_, v_a_2111_, v_a_2112_);
return v___x_2199_;
}
else
{
goto v___jp_2156_;
}
}
else
{
goto v___jp_2156_;
}
v___jp_2129_:
{
lean_object* v___x_2133_; double v___x_2134_; double v___x_2135_; double v___x_2136_; double v___x_2137_; double v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; 
v___x_2133_ = lean_io_mono_nanos_now();
v___x_2134_ = lean_float_of_nat(v___y_2131_);
lean_dec(v___y_2131_);
v___x_2135_ = lean_float_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4);
v___x_2136_ = lean_float_div(v___x_2134_, v___x_2135_);
v___x_2137_ = lean_float_of_nat(v___x_2133_);
lean_dec(v___x_2133_);
v___x_2138_ = lean_float_div(v___x_2137_, v___x_2135_);
v___x_2139_ = lean_box_float(v___x_2136_);
v___x_2140_ = lean_box_float(v___x_2138_);
v___x_2141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2141_, 0, v___x_2139_);
lean_ctor_set(v___x_2141_, 1, v___x_2140_);
v___x_2142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2142_, 0, v_a_2132_);
lean_ctor_set(v___x_2142_, 1, v___x_2141_);
v___x_2143_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_2122_, v_hasTrace_2120_, v___x_2126_, v_options_2116_, v___x_2128_, v___y_2130_, v___f_2125_, v___x_2142_, v_a_2109_, v_a_2110_, v_a_2111_, v_a_2112_);
return v___x_2143_;
}
v___jp_2144_:
{
lean_object* v___x_2148_; double v___x_2149_; double v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; 
v___x_2148_ = lean_io_get_num_heartbeats();
v___x_2149_ = lean_float_of_nat(v___y_2146_);
lean_dec(v___y_2146_);
v___x_2150_ = lean_float_of_nat(v___x_2148_);
lean_dec(v___x_2148_);
v___x_2151_ = lean_box_float(v___x_2149_);
v___x_2152_ = lean_box_float(v___x_2150_);
v___x_2153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2153_, 0, v___x_2151_);
lean_ctor_set(v___x_2153_, 1, v___x_2152_);
v___x_2154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2154_, 0, v_a_2147_);
lean_ctor_set(v___x_2154_, 1, v___x_2153_);
v___x_2155_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_2122_, v_hasTrace_2120_, v___x_2126_, v_options_2116_, v___x_2128_, v___y_2145_, v___f_2125_, v___x_2154_, v_a_2109_, v_a_2110_, v_a_2111_, v_a_2112_);
return v___x_2155_;
}
v___jp_2156_:
{
lean_object* v___x_2157_; lean_object* v_a_2158_; lean_object* v___x_2159_; uint8_t v___x_2160_; 
v___x_2157_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v_a_2112_);
v_a_2158_ = lean_ctor_get(v___x_2157_, 0);
lean_inc(v_a_2158_);
lean_dec_ref(v___x_2157_);
v___x_2159_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2160_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_2116_, v___x_2159_);
if (v___x_2160_ == 0)
{
lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2161_ = lean_io_mono_nanos_now();
v___x_2162_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_2106_, v___f_2123_, v_a_2109_, v_a_2110_, v_a_2111_, v_a_2112_);
if (lean_obj_tag(v___x_2162_) == 0)
{
lean_object* v_a_2163_; lean_object* v___x_2165_; uint8_t v_isShared_2166_; uint8_t v_isSharedCheck_2170_; 
v_a_2163_ = lean_ctor_get(v___x_2162_, 0);
v_isSharedCheck_2170_ = !lean_is_exclusive(v___x_2162_);
if (v_isSharedCheck_2170_ == 0)
{
v___x_2165_ = v___x_2162_;
v_isShared_2166_ = v_isSharedCheck_2170_;
goto v_resetjp_2164_;
}
else
{
lean_inc(v_a_2163_);
lean_dec(v___x_2162_);
v___x_2165_ = lean_box(0);
v_isShared_2166_ = v_isSharedCheck_2170_;
goto v_resetjp_2164_;
}
v_resetjp_2164_:
{
lean_object* v___x_2168_; 
if (v_isShared_2166_ == 0)
{
lean_ctor_set_tag(v___x_2165_, 1);
v___x_2168_ = v___x_2165_;
goto v_reusejp_2167_;
}
else
{
lean_object* v_reuseFailAlloc_2169_; 
v_reuseFailAlloc_2169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2169_, 0, v_a_2163_);
v___x_2168_ = v_reuseFailAlloc_2169_;
goto v_reusejp_2167_;
}
v_reusejp_2167_:
{
v___y_2130_ = v_a_2158_;
v___y_2131_ = v___x_2161_;
v_a_2132_ = v___x_2168_;
goto v___jp_2129_;
}
}
}
else
{
lean_object* v_a_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2178_; 
v_a_2171_ = lean_ctor_get(v___x_2162_, 0);
v_isSharedCheck_2178_ = !lean_is_exclusive(v___x_2162_);
if (v_isSharedCheck_2178_ == 0)
{
v___x_2173_ = v___x_2162_;
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_a_2171_);
lean_dec(v___x_2162_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v___x_2176_; 
if (v_isShared_2174_ == 0)
{
lean_ctor_set_tag(v___x_2173_, 0);
v___x_2176_ = v___x_2173_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v_a_2171_);
v___x_2176_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
v___y_2130_ = v_a_2158_;
v___y_2131_ = v___x_2161_;
v_a_2132_ = v___x_2176_;
goto v___jp_2129_;
}
}
}
}
else
{
lean_object* v___x_2179_; lean_object* v___x_2180_; 
v___x_2179_ = lean_io_get_num_heartbeats();
v___x_2180_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_2106_, v___f_2123_, v_a_2109_, v_a_2110_, v_a_2111_, v_a_2112_);
if (lean_obj_tag(v___x_2180_) == 0)
{
lean_object* v_a_2181_; lean_object* v___x_2183_; uint8_t v_isShared_2184_; uint8_t v_isSharedCheck_2188_; 
v_a_2181_ = lean_ctor_get(v___x_2180_, 0);
v_isSharedCheck_2188_ = !lean_is_exclusive(v___x_2180_);
if (v_isSharedCheck_2188_ == 0)
{
v___x_2183_ = v___x_2180_;
v_isShared_2184_ = v_isSharedCheck_2188_;
goto v_resetjp_2182_;
}
else
{
lean_inc(v_a_2181_);
lean_dec(v___x_2180_);
v___x_2183_ = lean_box(0);
v_isShared_2184_ = v_isSharedCheck_2188_;
goto v_resetjp_2182_;
}
v_resetjp_2182_:
{
lean_object* v___x_2186_; 
if (v_isShared_2184_ == 0)
{
lean_ctor_set_tag(v___x_2183_, 1);
v___x_2186_ = v___x_2183_;
goto v_reusejp_2185_;
}
else
{
lean_object* v_reuseFailAlloc_2187_; 
v_reuseFailAlloc_2187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2187_, 0, v_a_2181_);
v___x_2186_ = v_reuseFailAlloc_2187_;
goto v_reusejp_2185_;
}
v_reusejp_2185_:
{
v___y_2145_ = v_a_2158_;
v___y_2146_ = v___x_2179_;
v_a_2147_ = v___x_2186_;
goto v___jp_2144_;
}
}
}
else
{
lean_object* v_a_2189_; lean_object* v___x_2191_; uint8_t v_isShared_2192_; uint8_t v_isSharedCheck_2196_; 
v_a_2189_ = lean_ctor_get(v___x_2180_, 0);
v_isSharedCheck_2196_ = !lean_is_exclusive(v___x_2180_);
if (v_isSharedCheck_2196_ == 0)
{
v___x_2191_ = v___x_2180_;
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
else
{
lean_inc(v_a_2189_);
lean_dec(v___x_2180_);
v___x_2191_ = lean_box(0);
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
v_resetjp_2190_:
{
lean_object* v___x_2194_; 
if (v_isShared_2192_ == 0)
{
lean_ctor_set_tag(v___x_2191_, 0);
v___x_2194_ = v___x_2191_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v_a_2189_);
v___x_2194_ = v_reuseFailAlloc_2195_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
v___y_2145_ = v_a_2158_;
v___y_2146_ = v___x_2179_;
v_a_2147_ = v___x_2194_;
goto v___jp_2144_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___boxed(lean_object* v_ctorVal_2200_, lean_object* v_xs_2201_, lean_object* v_eq_2202_, lean_object* v_andEqs_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_){
_start:
{
lean_object* v_res_2209_; 
v_res_2209_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem(v_ctorVal_2200_, v_xs_2201_, v_eq_2202_, v_andEqs_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_);
lean_dec(v_a_2207_);
lean_dec_ref(v_a_2206_);
lean_dec(v_a_2205_);
lean_dec_ref(v_a_2204_);
return v_res_2209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2(lean_object* v_00_u03b1_2210_, lean_object* v_name_2211_, uint8_t v_bi_2212_, lean_object* v_type_2213_, lean_object* v_k_2214_, uint8_t v_kind_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_){
_start:
{
lean_object* v___x_2221_; 
v___x_2221_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(v_name_2211_, v_bi_2212_, v_type_2213_, v_k_2214_, v_kind_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
return v___x_2221_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___boxed(lean_object* v_00_u03b1_2222_, lean_object* v_name_2223_, lean_object* v_bi_2224_, lean_object* v_type_2225_, lean_object* v_k_2226_, lean_object* v_kind_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_){
_start:
{
uint8_t v_bi_boxed_2233_; uint8_t v_kind_boxed_2234_; lean_object* v_res_2235_; 
v_bi_boxed_2233_ = lean_unbox(v_bi_2224_);
v_kind_boxed_2234_ = lean_unbox(v_kind_2227_);
v_res_2235_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2(v_00_u03b1_2222_, v_name_2223_, v_bi_boxed_2233_, v_type_2225_, v_k_2226_, v_kind_boxed_2234_, v___y_2228_, v___y_2229_, v___y_2230_, v___y_2231_);
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2228_);
return v_res_2235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2(lean_object* v_00_u03b1_2236_, lean_object* v_name_2237_, lean_object* v_type_2238_, lean_object* v_k_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_){
_start:
{
lean_object* v___x_2245_; 
v___x_2245_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v_name_2237_, v_type_2238_, v_k_2239_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_);
return v___x_2245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___boxed(lean_object* v_00_u03b1_2246_, lean_object* v_name_2247_, lean_object* v_type_2248_, lean_object* v_k_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
lean_object* v_res_2255_; 
v_res_2255_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2(v_00_u03b1_2246_, v_name_2247_, v_type_2248_, v_k_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_);
lean_dec(v___y_2253_);
lean_dec_ref(v___y_2252_);
lean_dec(v___y_2251_);
lean_dec_ref(v___y_2250_);
return v_res_2255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6(lean_object* v_00_u03b1_2256_, lean_object* v_bs_2257_, lean_object* v_k_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_){
_start:
{
lean_object* v___x_2264_; 
v___x_2264_ = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(v_bs_2257_, v_k_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_);
return v___x_2264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___boxed(lean_object* v_00_u03b1_2265_, lean_object* v_bs_2266_, lean_object* v_k_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_){
_start:
{
lean_object* v_res_2273_; 
v_res_2273_ = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6(v_00_u03b1_2265_, v_bs_2266_, v_k_2267_, v___y_2268_, v___y_2269_, v___y_2270_, v___y_2271_);
lean_dec(v___y_2271_);
lean_dec_ref(v___y_2270_);
lean_dec(v___y_2269_);
lean_dec_ref(v___y_2268_);
lean_dec_ref(v_bs_2266_);
return v_res_2273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4(lean_object* v_00_u03b1_2274_, lean_object* v_bs_2275_, lean_object* v_k_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_){
_start:
{
lean_object* v___x_2282_; 
v___x_2282_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_bs_2275_, v_k_2276_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_);
return v___x_2282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___boxed(lean_object* v_00_u03b1_2283_, lean_object* v_bs_2284_, lean_object* v_k_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_){
_start:
{
lean_object* v_res_2291_; 
v_res_2291_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4(v_00_u03b1_2283_, v_bs_2284_, v_k_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_);
lean_dec(v___y_2289_);
lean_dec_ref(v___y_2288_);
lean_dec(v___y_2287_);
lean_dec_ref(v___y_2286_);
return v_res_2291_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11(lean_object* v_00_u03b1_2292_, lean_object* v_x_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_){
_start:
{
lean_object* v___x_2299_; 
v___x_2299_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_x_2293_);
return v___x_2299_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___boxed(lean_object* v_00_u03b1_2300_, lean_object* v_x_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_){
_start:
{
lean_object* v_res_2307_; 
v_res_2307_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11(v_00_u03b1_2300_, v_x_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_);
lean_dec(v___y_2305_);
lean_dec_ref(v___y_2304_);
lean_dec(v___y_2303_);
lean_dec_ref(v___y_2302_);
return v_res_2307_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(lean_object* v_range_2308_, lean_object* v_b_2309_, lean_object* v_i_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_){
_start:
{
lean_object* v_stop_2316_; lean_object* v_step_2317_; uint8_t v___x_2318_; 
v_stop_2316_ = lean_ctor_get(v_range_2308_, 1);
v_step_2317_ = lean_ctor_get(v_range_2308_, 2);
v___x_2318_ = lean_nat_dec_lt(v_i_2310_, v_stop_2316_);
if (v___x_2318_ == 0)
{
lean_object* v___x_2319_; 
lean_dec(v_i_2310_);
v___x_2319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2319_, 0, v_b_2309_);
return v___x_2319_;
}
else
{
lean_object* v_fst_2320_; lean_object* v_snd_2321_; lean_object* v___x_2323_; uint8_t v_isShared_2324_; uint8_t v_isSharedCheck_2345_; 
v_fst_2320_ = lean_ctor_get(v_b_2309_, 0);
v_snd_2321_ = lean_ctor_get(v_b_2309_, 1);
v_isSharedCheck_2345_ = !lean_is_exclusive(v_b_2309_);
if (v_isSharedCheck_2345_ == 0)
{
v___x_2323_ = v_b_2309_;
v_isShared_2324_ = v_isSharedCheck_2345_;
goto v_resetjp_2322_;
}
else
{
lean_inc(v_snd_2321_);
lean_inc(v_fst_2320_);
lean_dec(v_b_2309_);
v___x_2323_ = lean_box(0);
v_isShared_2324_ = v_isSharedCheck_2345_;
goto v_resetjp_2322_;
}
v_resetjp_2322_:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; 
v___x_2325_ = lean_unsigned_to_nat(0u);
v___x_2326_ = lean_unsigned_to_nat(1u);
v___x_2327_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__1));
lean_inc(v_snd_2321_);
v___x_2328_ = l_Lean_mkProj(v___x_2327_, v___x_2325_, v_snd_2321_);
v___x_2329_ = l_Lean_Meta_mkCongr(v_fst_2320_, v___x_2328_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_);
if (lean_obj_tag(v___x_2329_) == 0)
{
lean_object* v_a_2330_; lean_object* v___x_2331_; lean_object* v___x_2333_; 
v_a_2330_ = lean_ctor_get(v___x_2329_, 0);
lean_inc(v_a_2330_);
lean_dec_ref_known(v___x_2329_, 1);
v___x_2331_ = l_Lean_mkProj(v___x_2327_, v___x_2326_, v_snd_2321_);
if (v_isShared_2324_ == 0)
{
lean_ctor_set(v___x_2323_, 1, v___x_2331_);
lean_ctor_set(v___x_2323_, 0, v_a_2330_);
v___x_2333_ = v___x_2323_;
goto v_reusejp_2332_;
}
else
{
lean_object* v_reuseFailAlloc_2336_; 
v_reuseFailAlloc_2336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2336_, 0, v_a_2330_);
lean_ctor_set(v_reuseFailAlloc_2336_, 1, v___x_2331_);
v___x_2333_ = v_reuseFailAlloc_2336_;
goto v_reusejp_2332_;
}
v_reusejp_2332_:
{
lean_object* v___x_2334_; 
v___x_2334_ = lean_nat_add(v_i_2310_, v_step_2317_);
lean_dec(v_i_2310_);
v_b_2309_ = v___x_2333_;
v_i_2310_ = v___x_2334_;
goto _start;
}
}
else
{
lean_object* v_a_2337_; lean_object* v___x_2339_; uint8_t v_isShared_2340_; uint8_t v_isSharedCheck_2344_; 
lean_del_object(v___x_2323_);
lean_dec(v_snd_2321_);
lean_dec(v_i_2310_);
v_a_2337_ = lean_ctor_get(v___x_2329_, 0);
v_isSharedCheck_2344_ = !lean_is_exclusive(v___x_2329_);
if (v_isSharedCheck_2344_ == 0)
{
v___x_2339_ = v___x_2329_;
v_isShared_2340_ = v_isSharedCheck_2344_;
goto v_resetjp_2338_;
}
else
{
lean_inc(v_a_2337_);
lean_dec(v___x_2329_);
v___x_2339_ = lean_box(0);
v_isShared_2340_ = v_isSharedCheck_2344_;
goto v_resetjp_2338_;
}
v_resetjp_2338_:
{
lean_object* v___x_2342_; 
if (v_isShared_2340_ == 0)
{
v___x_2342_ = v___x_2339_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v_a_2337_);
v___x_2342_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
return v___x_2342_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg___boxed(lean_object* v_range_2346_, lean_object* v_b_2347_, lean_object* v_i_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(v_range_2346_, v_b_2347_, v_i_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_);
lean_dec(v___y_2352_);
lean_dec_ref(v___y_2351_);
lean_dec(v___y_2350_);
lean_dec_ref(v___y_2349_);
lean_dec_ref(v_range_2346_);
return v_res_2354_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0(lean_object* v_ctor_2355_, lean_object* v_numFields_2356_, lean_object* v_h_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_){
_start:
{
lean_object* v___x_2363_; 
v___x_2363_ = l_Lean_Meta_mkEqRefl(v_ctor_2355_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_);
if (lean_obj_tag(v___x_2363_) == 0)
{
lean_object* v_a_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; 
v_a_2364_ = lean_ctor_get(v___x_2363_, 0);
lean_inc(v_a_2364_);
lean_dec_ref_known(v___x_2363_, 1);
v___x_2365_ = lean_unsigned_to_nat(0u);
v___x_2366_ = lean_unsigned_to_nat(1u);
v___x_2367_ = lean_nat_sub(v_numFields_2356_, v___x_2366_);
v___x_2368_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2368_, 0, v___x_2365_);
lean_ctor_set(v___x_2368_, 1, v___x_2367_);
lean_ctor_set(v___x_2368_, 2, v___x_2366_);
lean_inc_ref(v_h_2357_);
v___x_2369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2369_, 0, v_a_2364_);
lean_ctor_set(v___x_2369_, 1, v_h_2357_);
v___x_2370_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(v___x_2368_, v___x_2369_, v___x_2365_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_);
lean_dec_ref_known(v___x_2368_, 3);
if (lean_obj_tag(v___x_2370_) == 0)
{
lean_object* v_a_2371_; lean_object* v_fst_2372_; lean_object* v_snd_2373_; lean_object* v___x_2374_; 
v_a_2371_ = lean_ctor_get(v___x_2370_, 0);
lean_inc(v_a_2371_);
lean_dec_ref_known(v___x_2370_, 1);
v_fst_2372_ = lean_ctor_get(v_a_2371_, 0);
lean_inc(v_fst_2372_);
v_snd_2373_ = lean_ctor_get(v_a_2371_, 1);
lean_inc(v_snd_2373_);
lean_dec(v_a_2371_);
v___x_2374_ = l_Lean_Meta_mkCongr(v_fst_2372_, v_snd_2373_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_);
if (lean_obj_tag(v___x_2374_) == 0)
{
lean_object* v_a_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; uint8_t v___x_2378_; uint8_t v___x_2379_; uint8_t v___x_2380_; lean_object* v___x_2381_; 
v_a_2375_ = lean_ctor_get(v___x_2374_, 0);
lean_inc(v_a_2375_);
lean_dec_ref_known(v___x_2374_, 1);
v___x_2376_ = lean_mk_empty_array_with_capacity(v___x_2366_);
v___x_2377_ = lean_array_push(v___x_2376_, v_h_2357_);
v___x_2378_ = 0;
v___x_2379_ = 1;
v___x_2380_ = 1;
v___x_2381_ = l_Lean_Meta_mkLambdaFVars(v___x_2377_, v_a_2375_, v___x_2378_, v___x_2379_, v___x_2378_, v___x_2379_, v___x_2380_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_);
lean_dec_ref(v___x_2377_);
return v___x_2381_;
}
else
{
lean_dec_ref(v_h_2357_);
return v___x_2374_;
}
}
else
{
lean_object* v_a_2382_; lean_object* v___x_2384_; uint8_t v_isShared_2385_; uint8_t v_isSharedCheck_2389_; 
lean_dec_ref(v_h_2357_);
v_a_2382_ = lean_ctor_get(v___x_2370_, 0);
v_isSharedCheck_2389_ = !lean_is_exclusive(v___x_2370_);
if (v_isSharedCheck_2389_ == 0)
{
v___x_2384_ = v___x_2370_;
v_isShared_2385_ = v_isSharedCheck_2389_;
goto v_resetjp_2383_;
}
else
{
lean_inc(v_a_2382_);
lean_dec(v___x_2370_);
v___x_2384_ = lean_box(0);
v_isShared_2385_ = v_isSharedCheck_2389_;
goto v_resetjp_2383_;
}
v_resetjp_2383_:
{
lean_object* v___x_2387_; 
if (v_isShared_2385_ == 0)
{
v___x_2387_ = v___x_2384_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2388_; 
v_reuseFailAlloc_2388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2388_, 0, v_a_2382_);
v___x_2387_ = v_reuseFailAlloc_2388_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
return v___x_2387_;
}
}
}
}
else
{
lean_dec_ref(v_h_2357_);
return v___x_2363_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0___boxed(lean_object* v_ctor_2390_, lean_object* v_numFields_2391_, lean_object* v_h_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_){
_start:
{
lean_object* v_res_2398_; 
v_res_2398_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0(v_ctor_2390_, v_numFields_2391_, v_h_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_);
lean_dec(v___y_2396_);
lean_dec_ref(v___y_2395_);
lean_dec(v___y_2394_);
lean_dec_ref(v___y_2393_);
lean_dec(v_numFields_2391_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(lean_object* v_ctor_2402_, lean_object* v_andEqs_2403_, lean_object* v_numFields_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_){
_start:
{
lean_object* v___f_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; 
v___f_2410_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2410_, 0, v_ctor_2402_);
lean_closure_set(v___f_2410_, 1, v_numFields_2404_);
v___x_2411_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__1));
v___x_2412_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v___x_2411_, v_andEqs_2403_, v___f_2410_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_);
return v___x_2412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___boxed(lean_object* v_ctor_2413_, lean_object* v_andEqs_2414_, lean_object* v_numFields_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_){
_start:
{
lean_object* v_res_2421_; 
v_res_2421_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2413_, v_andEqs_2414_, v_numFields_2415_, v_a_2416_, v_a_2417_, v_a_2418_, v_a_2419_);
lean_dec(v_a_2419_);
lean_dec_ref(v_a_2418_);
lean_dec(v_a_2417_);
lean_dec_ref(v_a_2416_);
return v_res_2421_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0(lean_object* v_range_2422_, lean_object* v_b_2423_, lean_object* v_i_2424_, lean_object* v_hs_2425_, lean_object* v_hl_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_){
_start:
{
lean_object* v___x_2432_; 
v___x_2432_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(v_range_2422_, v_b_2423_, v_i_2424_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_);
return v___x_2432_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___boxed(lean_object* v_range_2433_, lean_object* v_b_2434_, lean_object* v_i_2435_, lean_object* v_hs_2436_, lean_object* v_hl_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_){
_start:
{
lean_object* v_res_2443_; 
v_res_2443_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0(v_range_2433_, v_b_2434_, v_i_2435_, v_hs_2436_, v_hl_2437_, v___y_2438_, v___y_2439_, v___y_2440_, v___y_2441_);
lean_dec(v___y_2441_);
lean_dec_ref(v___y_2440_);
lean_dec(v___y_2439_);
lean_dec_ref(v___y_2438_);
lean_dec_ref(v_range_2433_);
return v_res_2443_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(lean_object* v_e_2444_, lean_object* v___y_2445_){
_start:
{
uint8_t v___x_2447_; 
v___x_2447_ = l_Lean_Expr_hasMVar(v_e_2444_);
if (v___x_2447_ == 0)
{
lean_object* v___x_2448_; 
v___x_2448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2448_, 0, v_e_2444_);
return v___x_2448_;
}
else
{
lean_object* v___x_2449_; lean_object* v_mctx_2450_; lean_object* v___x_2451_; lean_object* v_fst_2452_; lean_object* v_snd_2453_; lean_object* v___x_2454_; lean_object* v_cache_2455_; lean_object* v_zetaDeltaFVarIds_2456_; lean_object* v_postponed_2457_; lean_object* v_diag_2458_; lean_object* v___x_2460_; uint8_t v_isShared_2461_; uint8_t v_isSharedCheck_2467_; 
v___x_2449_ = lean_st_ref_get(v___y_2445_);
v_mctx_2450_ = lean_ctor_get(v___x_2449_, 0);
lean_inc_ref(v_mctx_2450_);
lean_dec(v___x_2449_);
v___x_2451_ = l_Lean_instantiateMVarsCore(v_mctx_2450_, v_e_2444_);
v_fst_2452_ = lean_ctor_get(v___x_2451_, 0);
lean_inc(v_fst_2452_);
v_snd_2453_ = lean_ctor_get(v___x_2451_, 1);
lean_inc(v_snd_2453_);
lean_dec_ref(v___x_2451_);
v___x_2454_ = lean_st_ref_take(v___y_2445_);
v_cache_2455_ = lean_ctor_get(v___x_2454_, 1);
v_zetaDeltaFVarIds_2456_ = lean_ctor_get(v___x_2454_, 2);
v_postponed_2457_ = lean_ctor_get(v___x_2454_, 3);
v_diag_2458_ = lean_ctor_get(v___x_2454_, 4);
v_isSharedCheck_2467_ = !lean_is_exclusive(v___x_2454_);
if (v_isSharedCheck_2467_ == 0)
{
lean_object* v_unused_2468_; 
v_unused_2468_ = lean_ctor_get(v___x_2454_, 0);
lean_dec(v_unused_2468_);
v___x_2460_ = v___x_2454_;
v_isShared_2461_ = v_isSharedCheck_2467_;
goto v_resetjp_2459_;
}
else
{
lean_inc(v_diag_2458_);
lean_inc(v_postponed_2457_);
lean_inc(v_zetaDeltaFVarIds_2456_);
lean_inc(v_cache_2455_);
lean_dec(v___x_2454_);
v___x_2460_ = lean_box(0);
v_isShared_2461_ = v_isSharedCheck_2467_;
goto v_resetjp_2459_;
}
v_resetjp_2459_:
{
lean_object* v___x_2463_; 
if (v_isShared_2461_ == 0)
{
lean_ctor_set(v___x_2460_, 0, v_snd_2453_);
v___x_2463_ = v___x_2460_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2466_; 
v_reuseFailAlloc_2466_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2466_, 0, v_snd_2453_);
lean_ctor_set(v_reuseFailAlloc_2466_, 1, v_cache_2455_);
lean_ctor_set(v_reuseFailAlloc_2466_, 2, v_zetaDeltaFVarIds_2456_);
lean_ctor_set(v_reuseFailAlloc_2466_, 3, v_postponed_2457_);
lean_ctor_set(v_reuseFailAlloc_2466_, 4, v_diag_2458_);
v___x_2463_ = v_reuseFailAlloc_2466_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2464_ = lean_st_ref_put(v___y_2445_, v___x_2463_);
v___x_2465_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2465_, 0, v_fst_2452_);
return v___x_2465_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg___boxed(lean_object* v_e_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_){
_start:
{
lean_object* v_res_2472_; 
v_res_2472_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v_e_2469_, v___y_2470_);
lean_dec(v___y_2470_);
return v_res_2472_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1(lean_object* v_e_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_){
_start:
{
lean_object* v___x_2479_; 
v___x_2479_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v_e_2473_, v___y_2475_);
return v___x_2479_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___boxed(lean_object* v_e_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_){
_start:
{
lean_object* v_res_2486_; 
v_res_2486_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1(v_e_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_);
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
return v_res_2486_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0(uint8_t v___x_2487_, lean_object* v_____r_2488_, lean_object* v_goal_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_){
_start:
{
lean_object* v___x_2495_; 
v___x_2495_ = l_Lean_Meta_introSubstEq(v_goal_2489_, v___x_2487_, v___y_2490_, v___y_2491_, v___y_2492_, v___y_2493_);
if (lean_obj_tag(v___x_2495_) == 0)
{
lean_object* v_a_2496_; lean_object* v___x_2498_; uint8_t v_isShared_2499_; uint8_t v_isSharedCheck_2505_; 
v_a_2496_ = lean_ctor_get(v___x_2495_, 0);
v_isSharedCheck_2505_ = !lean_is_exclusive(v___x_2495_);
if (v_isSharedCheck_2505_ == 0)
{
v___x_2498_ = v___x_2495_;
v_isShared_2499_ = v_isSharedCheck_2505_;
goto v_resetjp_2497_;
}
else
{
lean_inc(v_a_2496_);
lean_dec(v___x_2495_);
v___x_2498_ = lean_box(0);
v_isShared_2499_ = v_isSharedCheck_2505_;
goto v_resetjp_2497_;
}
v_resetjp_2497_:
{
lean_object* v_snd_2500_; lean_object* v___x_2501_; lean_object* v___x_2503_; 
v_snd_2500_ = lean_ctor_get(v_a_2496_, 1);
lean_inc(v_snd_2500_);
lean_dec(v_a_2496_);
v___x_2501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2501_, 0, v_snd_2500_);
if (v_isShared_2499_ == 0)
{
lean_ctor_set(v___x_2498_, 0, v___x_2501_);
v___x_2503_ = v___x_2498_;
goto v_reusejp_2502_;
}
else
{
lean_object* v_reuseFailAlloc_2504_; 
v_reuseFailAlloc_2504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2504_, 0, v___x_2501_);
v___x_2503_ = v_reuseFailAlloc_2504_;
goto v_reusejp_2502_;
}
v_reusejp_2502_:
{
return v___x_2503_;
}
}
}
else
{
lean_object* v_a_2506_; lean_object* v___x_2508_; uint8_t v_isShared_2509_; uint8_t v_isSharedCheck_2513_; 
v_a_2506_ = lean_ctor_get(v___x_2495_, 0);
v_isSharedCheck_2513_ = !lean_is_exclusive(v___x_2495_);
if (v_isSharedCheck_2513_ == 0)
{
v___x_2508_ = v___x_2495_;
v_isShared_2509_ = v_isSharedCheck_2513_;
goto v_resetjp_2507_;
}
else
{
lean_inc(v_a_2506_);
lean_dec(v___x_2495_);
v___x_2508_ = lean_box(0);
v_isShared_2509_ = v_isSharedCheck_2513_;
goto v_resetjp_2507_;
}
v_resetjp_2507_:
{
lean_object* v___x_2511_; 
if (v_isShared_2509_ == 0)
{
v___x_2511_ = v___x_2508_;
goto v_reusejp_2510_;
}
else
{
lean_object* v_reuseFailAlloc_2512_; 
v_reuseFailAlloc_2512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2512_, 0, v_a_2506_);
v___x_2511_ = v_reuseFailAlloc_2512_;
goto v_reusejp_2510_;
}
v_reusejp_2510_:
{
return v___x_2511_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0___boxed(lean_object* v___x_2514_, lean_object* v_____r_2515_, lean_object* v_goal_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_){
_start:
{
uint8_t v___x_4013__boxed_2522_; lean_object* v_res_2523_; 
v___x_4013__boxed_2522_ = lean_unbox(v___x_2514_);
v_res_2523_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0(v___x_4013__boxed_2522_, v_____r_2515_, v_goal_2516_, v___y_2517_, v___y_2518_, v___y_2519_, v___y_2520_);
lean_dec(v___y_2520_);
lean_dec_ref(v___y_2519_);
lean_dec(v___y_2518_);
lean_dec_ref(v___y_2517_);
return v_res_2523_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(lean_object* v_ctorName_2524_, lean_object* v___f_2525_, lean_object* v_a_2526_, lean_object* v_x_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_){
_start:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2533_ = l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(v_ctorName_2524_);
v___x_2534_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_2533_, v___y_2528_, v___y_2529_, v___y_2530_, v___y_2531_);
if (lean_obj_tag(v___x_2534_) == 0)
{
lean_object* v_a_2535_; lean_object* v___x_2536_; 
v_a_2535_ = lean_ctor_get(v___x_2534_, 0);
lean_inc(v_a_2535_);
lean_dec_ref_known(v___x_2534_, 1);
lean_inc(v___y_2531_);
lean_inc_ref(v___y_2530_);
lean_inc(v___y_2529_);
lean_inc_ref(v___y_2528_);
v___x_2536_ = lean_apply_7(v___f_2525_, v_a_2535_, v_a_2526_, v___y_2528_, v___y_2529_, v___y_2530_, v___y_2531_, lean_box(0));
return v___x_2536_;
}
else
{
lean_object* v_a_2537_; lean_object* v___x_2539_; uint8_t v_isShared_2540_; uint8_t v_isSharedCheck_2544_; 
lean_dec(v_a_2526_);
lean_dec_ref(v___f_2525_);
v_a_2537_ = lean_ctor_get(v___x_2534_, 0);
v_isSharedCheck_2544_ = !lean_is_exclusive(v___x_2534_);
if (v_isSharedCheck_2544_ == 0)
{
v___x_2539_ = v___x_2534_;
v_isShared_2540_ = v_isSharedCheck_2544_;
goto v_resetjp_2538_;
}
else
{
lean_inc(v_a_2537_);
lean_dec(v___x_2534_);
v___x_2539_ = lean_box(0);
v_isShared_2540_ = v_isSharedCheck_2544_;
goto v_resetjp_2538_;
}
v_resetjp_2538_:
{
lean_object* v___x_2542_; 
if (v_isShared_2540_ == 0)
{
v___x_2542_ = v___x_2539_;
goto v_reusejp_2541_;
}
else
{
lean_object* v_reuseFailAlloc_2543_; 
v_reuseFailAlloc_2543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2543_, 0, v_a_2537_);
v___x_2542_ = v_reuseFailAlloc_2543_;
goto v_reusejp_2541_;
}
v_reusejp_2541_:
{
return v___x_2542_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2___boxed(lean_object* v_ctorName_2545_, lean_object* v___f_2546_, lean_object* v_a_2547_, lean_object* v_x_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_){
_start:
{
lean_object* v_res_2554_; 
v_res_2554_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(v_ctorName_2545_, v___f_2546_, v_a_2547_, v_x_2548_, v___y_2549_, v___y_2550_, v___y_2551_, v___y_2552_);
lean_dec(v___y_2552_);
lean_dec_ref(v___y_2551_);
lean_dec(v___y_2550_);
lean_dec_ref(v___y_2549_);
lean_dec(v_x_2548_);
return v_res_2554_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(lean_object* v___f_2555_, lean_object* v_a_2556_, lean_object* v_x_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_){
_start:
{
lean_object* v___x_2563_; lean_object* v___x_2564_; 
v___x_2563_ = lean_box(0);
lean_inc(v___y_2561_);
lean_inc_ref(v___y_2560_);
lean_inc(v___y_2559_);
lean_inc_ref(v___y_2558_);
v___x_2564_ = lean_apply_7(v___f_2555_, v___x_2563_, v_a_2556_, v___y_2558_, v___y_2559_, v___y_2560_, v___y_2561_, lean_box(0));
return v___x_2564_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1___boxed(lean_object* v___f_2565_, lean_object* v_a_2566_, lean_object* v_x_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_){
_start:
{
lean_object* v_res_2573_; 
v_res_2573_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2565_, v_a_2566_, v_x_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_);
lean_dec(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec(v___y_2569_);
lean_dec_ref(v___y_2568_);
return v_res_2573_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; 
v___x_2579_ = lean_box(0);
v___x_2580_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__2));
v___x_2581_ = l_Lean_mkConst(v___x_2580_, v___x_2579_);
return v___x_2581_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(lean_object* v_ctorName_2582_, lean_object* v_a_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_){
_start:
{
lean_object* v___y_2590_; uint8_t v___x_2610_; lean_object* v___x_2611_; 
v___x_2610_ = 1;
lean_inc(v_a_2583_);
v___x_2611_ = l_Lean_MVarId_getType(v_a_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
if (lean_obj_tag(v___x_2611_) == 0)
{
lean_object* v_a_2612_; lean_object* v___x_2614_; uint8_t v_isShared_2615_; uint8_t v_isSharedCheck_2671_; 
v_a_2612_ = lean_ctor_get(v___x_2611_, 0);
v_isSharedCheck_2671_ = !lean_is_exclusive(v___x_2611_);
if (v_isSharedCheck_2671_ == 0)
{
v___x_2614_ = v___x_2611_;
v_isShared_2615_ = v_isSharedCheck_2671_;
goto v_resetjp_2613_;
}
else
{
lean_inc(v_a_2612_);
lean_dec(v___x_2611_);
v___x_2614_ = lean_box(0);
v_isShared_2615_ = v_isSharedCheck_2671_;
goto v_resetjp_2613_;
}
v_resetjp_2613_:
{
if (lean_obj_tag(v_a_2612_) == 7)
{
lean_object* v_binderType_2616_; lean_object* v_body_2617_; uint8_t v___x_2618_; 
v_binderType_2616_ = lean_ctor_get(v_a_2612_, 1);
lean_inc_ref(v_binderType_2616_);
v_body_2617_ = lean_ctor_get(v_a_2612_, 2);
lean_inc_ref(v_body_2617_);
lean_dec_ref_known(v_a_2612_, 3);
v___x_2618_ = l_Lean_Expr_hasLooseBVars(v_body_2617_);
if (v___x_2618_ == 0)
{
lean_object* v___x_2619_; lean_object* v___f_2620_; lean_object* v___x_2621_; 
lean_del_object(v___x_2614_);
v___x_2619_ = lean_box(v___x_2618_);
v___f_2620_ = lean_alloc_closure((void*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2620_, 0, v___x_2619_);
v___x_2621_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_binderType_2616_, v___y_2585_);
if (lean_obj_tag(v___x_2621_) == 0)
{
lean_object* v_a_2622_; lean_object* v___x_2623_; uint8_t v___x_2624_; 
v_a_2622_ = lean_ctor_get(v___x_2621_, 0);
lean_inc(v_a_2622_);
lean_dec_ref_known(v___x_2621_, 1);
v___x_2623_ = l_Lean_Expr_cleanupAnnotations(v_a_2622_);
lean_dec(v_a_2622_);
v___x_2624_ = l_Lean_Expr_isApp(v___x_2623_);
if (v___x_2624_ == 0)
{
lean_object* v___x_2625_; lean_object* v___x_2626_; 
lean_dec_ref(v___x_2623_);
lean_dec_ref(v_body_2617_);
v___x_2625_ = lean_box(0);
v___x_2626_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2620_, v_a_2583_, v___x_2625_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
v___y_2590_ = v___x_2626_;
goto v___jp_2589_;
}
else
{
lean_object* v___x_2627_; uint8_t v___x_2628_; 
v___x_2627_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2623_);
v___x_2628_ = l_Lean_Expr_isApp(v___x_2627_);
if (v___x_2628_ == 0)
{
lean_object* v___x_2629_; lean_object* v___x_2630_; 
lean_dec_ref(v___x_2627_);
lean_dec_ref(v___x_2623_);
lean_dec_ref(v_body_2617_);
v___x_2629_ = lean_box(0);
v___x_2630_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2620_, v_a_2583_, v___x_2629_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
v___y_2590_ = v___x_2630_;
goto v___jp_2589_;
}
else
{
lean_object* v___x_2631_; lean_object* v___x_2632_; uint8_t v___x_2633_; 
v___x_2631_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2627_);
v___x_2632_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__1));
v___x_2633_ = l_Lean_Expr_isConstOf(v___x_2631_, v___x_2632_);
lean_dec_ref(v___x_2631_);
if (v___x_2633_ == 0)
{
lean_object* v___x_2634_; lean_object* v___x_2635_; 
lean_dec_ref(v___x_2627_);
lean_dec_ref(v___x_2623_);
lean_dec_ref(v_body_2617_);
v___x_2634_ = lean_box(0);
v___x_2635_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2620_, v_a_2583_, v___x_2634_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
v___y_2590_ = v___x_2635_;
goto v___jp_2589_;
}
else
{
lean_object* v_arg_2636_; lean_object* v_arg_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; 
v_arg_2636_ = lean_ctor_get(v___x_2623_, 1);
lean_inc_ref(v_arg_2636_);
lean_dec_ref(v___x_2623_);
v_arg_2637_ = lean_ctor_get(v___x_2627_, 1);
lean_inc_ref(v_arg_2637_);
lean_dec_ref(v___x_2627_);
v___x_2638_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3);
v___x_2639_ = l_Lean_mkApp3(v___x_2638_, v_arg_2637_, v_arg_2636_, v_body_2617_);
v___x_2640_ = lean_unsigned_to_nat(1u);
lean_inc(v_a_2583_);
v___x_2641_ = l_Lean_MVarId_applyN(v_a_2583_, v___x_2639_, v___x_2640_, v___x_2610_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
if (lean_obj_tag(v___x_2641_) == 0)
{
lean_object* v_a_2642_; 
v_a_2642_ = lean_ctor_get(v___x_2641_, 0);
lean_inc(v_a_2642_);
lean_dec_ref_known(v___x_2641_, 1);
if (lean_obj_tag(v_a_2642_) == 1)
{
lean_object* v_tail_2643_; 
v_tail_2643_ = lean_ctor_get(v_a_2642_, 1);
if (lean_obj_tag(v_tail_2643_) == 0)
{
lean_object* v_head_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; 
lean_dec_ref(v___f_2620_);
lean_dec(v_a_2583_);
v_head_2644_ = lean_ctor_get(v_a_2642_, 0);
lean_inc(v_head_2644_);
lean_dec_ref_known(v_a_2642_, 2);
v___x_2645_ = lean_box(0);
v___x_2646_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0(v___x_2618_, v___x_2645_, v_head_2644_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
v___y_2590_ = v___x_2646_;
goto v___jp_2589_;
}
else
{
lean_object* v___x_2647_; 
lean_inc(v_ctorName_2582_);
v___x_2647_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(v_ctorName_2582_, v___f_2620_, v_a_2583_, v_a_2642_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
lean_dec_ref_known(v_a_2642_, 2);
v___y_2590_ = v___x_2647_;
goto v___jp_2589_;
}
}
else
{
lean_object* v___x_2648_; 
lean_inc(v_ctorName_2582_);
v___x_2648_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(v_ctorName_2582_, v___f_2620_, v_a_2583_, v_a_2642_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
lean_dec(v_a_2642_);
v___y_2590_ = v___x_2648_;
goto v___jp_2589_;
}
}
else
{
lean_object* v_a_2649_; lean_object* v___x_2651_; uint8_t v_isShared_2652_; uint8_t v_isSharedCheck_2656_; 
lean_dec_ref(v___f_2620_);
lean_dec(v_a_2583_);
lean_dec(v_ctorName_2582_);
v_a_2649_ = lean_ctor_get(v___x_2641_, 0);
v_isSharedCheck_2656_ = !lean_is_exclusive(v___x_2641_);
if (v_isSharedCheck_2656_ == 0)
{
v___x_2651_ = v___x_2641_;
v_isShared_2652_ = v_isSharedCheck_2656_;
goto v_resetjp_2650_;
}
else
{
lean_inc(v_a_2649_);
lean_dec(v___x_2641_);
v___x_2651_ = lean_box(0);
v_isShared_2652_ = v_isSharedCheck_2656_;
goto v_resetjp_2650_;
}
v_resetjp_2650_:
{
lean_object* v___x_2654_; 
if (v_isShared_2652_ == 0)
{
v___x_2654_ = v___x_2651_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v_a_2649_);
v___x_2654_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
return v___x_2654_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2657_; lean_object* v___x_2659_; uint8_t v_isShared_2660_; uint8_t v_isSharedCheck_2664_; 
lean_dec_ref(v___f_2620_);
lean_dec_ref(v_body_2617_);
lean_dec(v_a_2583_);
lean_dec(v_ctorName_2582_);
v_a_2657_ = lean_ctor_get(v___x_2621_, 0);
v_isSharedCheck_2664_ = !lean_is_exclusive(v___x_2621_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2659_ = v___x_2621_;
v_isShared_2660_ = v_isSharedCheck_2664_;
goto v_resetjp_2658_;
}
else
{
lean_inc(v_a_2657_);
lean_dec(v___x_2621_);
v___x_2659_ = lean_box(0);
v_isShared_2660_ = v_isSharedCheck_2664_;
goto v_resetjp_2658_;
}
v_resetjp_2658_:
{
lean_object* v___x_2662_; 
if (v_isShared_2660_ == 0)
{
v___x_2662_ = v___x_2659_;
goto v_reusejp_2661_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v_a_2657_);
v___x_2662_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2661_;
}
v_reusejp_2661_:
{
return v___x_2662_;
}
}
}
}
else
{
lean_object* v___x_2666_; 
lean_dec_ref(v_body_2617_);
lean_dec_ref(v_binderType_2616_);
lean_dec(v_ctorName_2582_);
if (v_isShared_2615_ == 0)
{
lean_ctor_set(v___x_2614_, 0, v_a_2583_);
v___x_2666_ = v___x_2614_;
goto v_reusejp_2665_;
}
else
{
lean_object* v_reuseFailAlloc_2667_; 
v_reuseFailAlloc_2667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2667_, 0, v_a_2583_);
v___x_2666_ = v_reuseFailAlloc_2667_;
goto v_reusejp_2665_;
}
v_reusejp_2665_:
{
return v___x_2666_;
}
}
}
else
{
lean_object* v___x_2669_; 
lean_dec(v_a_2612_);
lean_dec(v_ctorName_2582_);
if (v_isShared_2615_ == 0)
{
lean_ctor_set(v___x_2614_, 0, v_a_2583_);
v___x_2669_ = v___x_2614_;
goto v_reusejp_2668_;
}
else
{
lean_object* v_reuseFailAlloc_2670_; 
v_reuseFailAlloc_2670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2670_, 0, v_a_2583_);
v___x_2669_ = v_reuseFailAlloc_2670_;
goto v_reusejp_2668_;
}
v_reusejp_2668_:
{
return v___x_2669_;
}
}
}
}
else
{
lean_object* v_a_2672_; lean_object* v___x_2674_; uint8_t v_isShared_2675_; uint8_t v_isSharedCheck_2679_; 
lean_dec(v_a_2583_);
lean_dec(v_ctorName_2582_);
v_a_2672_ = lean_ctor_get(v___x_2611_, 0);
v_isSharedCheck_2679_ = !lean_is_exclusive(v___x_2611_);
if (v_isSharedCheck_2679_ == 0)
{
v___x_2674_ = v___x_2611_;
v_isShared_2675_ = v_isSharedCheck_2679_;
goto v_resetjp_2673_;
}
else
{
lean_inc(v_a_2672_);
lean_dec(v___x_2611_);
v___x_2674_ = lean_box(0);
v_isShared_2675_ = v_isSharedCheck_2679_;
goto v_resetjp_2673_;
}
v_resetjp_2673_:
{
lean_object* v___x_2677_; 
if (v_isShared_2675_ == 0)
{
v___x_2677_ = v___x_2674_;
goto v_reusejp_2676_;
}
else
{
lean_object* v_reuseFailAlloc_2678_; 
v_reuseFailAlloc_2678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2678_, 0, v_a_2672_);
v___x_2677_ = v_reuseFailAlloc_2678_;
goto v_reusejp_2676_;
}
v_reusejp_2676_:
{
return v___x_2677_;
}
}
}
v___jp_2589_:
{
if (lean_obj_tag(v___y_2590_) == 0)
{
lean_object* v_a_2591_; lean_object* v___x_2593_; uint8_t v_isShared_2594_; uint8_t v_isSharedCheck_2601_; 
v_a_2591_ = lean_ctor_get(v___y_2590_, 0);
v_isSharedCheck_2601_ = !lean_is_exclusive(v___y_2590_);
if (v_isSharedCheck_2601_ == 0)
{
v___x_2593_ = v___y_2590_;
v_isShared_2594_ = v_isSharedCheck_2601_;
goto v_resetjp_2592_;
}
else
{
lean_inc(v_a_2591_);
lean_dec(v___y_2590_);
v___x_2593_ = lean_box(0);
v_isShared_2594_ = v_isSharedCheck_2601_;
goto v_resetjp_2592_;
}
v_resetjp_2592_:
{
if (lean_obj_tag(v_a_2591_) == 0)
{
lean_object* v_a_2595_; lean_object* v___x_2597_; 
lean_dec(v_ctorName_2582_);
v_a_2595_ = lean_ctor_get(v_a_2591_, 0);
lean_inc(v_a_2595_);
lean_dec_ref_known(v_a_2591_, 1);
if (v_isShared_2594_ == 0)
{
lean_ctor_set(v___x_2593_, 0, v_a_2595_);
v___x_2597_ = v___x_2593_;
goto v_reusejp_2596_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v_a_2595_);
v___x_2597_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2596_;
}
v_reusejp_2596_:
{
return v___x_2597_;
}
}
else
{
lean_object* v_a_2599_; 
lean_del_object(v___x_2593_);
v_a_2599_ = lean_ctor_get(v_a_2591_, 0);
lean_inc(v_a_2599_);
lean_dec_ref_known(v_a_2591_, 1);
v_a_2583_ = v_a_2599_;
goto _start;
}
}
}
else
{
lean_object* v_a_2602_; lean_object* v___x_2604_; uint8_t v_isShared_2605_; uint8_t v_isSharedCheck_2609_; 
lean_dec(v_ctorName_2582_);
v_a_2602_ = lean_ctor_get(v___y_2590_, 0);
v_isSharedCheck_2609_ = !lean_is_exclusive(v___y_2590_);
if (v_isSharedCheck_2609_ == 0)
{
v___x_2604_ = v___y_2590_;
v_isShared_2605_ = v_isSharedCheck_2609_;
goto v_resetjp_2603_;
}
else
{
lean_inc(v_a_2602_);
lean_dec(v___y_2590_);
v___x_2604_ = lean_box(0);
v_isShared_2605_ = v_isSharedCheck_2609_;
goto v_resetjp_2603_;
}
v_resetjp_2603_:
{
lean_object* v___x_2607_; 
if (v_isShared_2605_ == 0)
{
v___x_2607_ = v___x_2604_;
goto v_reusejp_2606_;
}
else
{
lean_object* v_reuseFailAlloc_2608_; 
v_reuseFailAlloc_2608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2608_, 0, v_a_2602_);
v___x_2607_ = v_reuseFailAlloc_2608_;
goto v_reusejp_2606_;
}
v_reusejp_2606_:
{
return v___x_2607_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___boxed(lean_object* v_ctorName_2680_, lean_object* v_a_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_){
_start:
{
lean_object* v_res_2687_; 
v_res_2687_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(v_ctorName_2680_, v_a_2681_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
lean_dec(v___y_2685_);
lean_dec_ref(v___y_2684_);
lean_dec(v___y_2683_);
lean_dec_ref(v___y_2682_);
return v_res_2687_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(lean_object* v_ctorName_2688_, lean_object* v_eq_2689_, lean_object* v_andEqs_2690_, lean_object* v_a_2691_, lean_object* v_a_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_){
_start:
{
lean_object* v___x_2696_; 
v___x_2696_ = l_Lean_mkArrow(v_andEqs_2690_, v_eq_2689_, v_a_2693_, v_a_2694_);
if (lean_obj_tag(v___x_2696_) == 0)
{
lean_object* v_a_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; 
v_a_2697_ = lean_ctor_get(v___x_2696_, 0);
lean_inc(v_a_2697_);
lean_dec_ref_known(v___x_2696_, 1);
v___x_2698_ = lean_box(0);
v___x_2699_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_2697_, v___x_2698_, v_a_2691_, v_a_2692_, v_a_2693_, v_a_2694_);
if (lean_obj_tag(v___x_2699_) == 0)
{
lean_object* v_a_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; 
v_a_2700_ = lean_ctor_get(v___x_2699_, 0);
lean_inc(v_a_2700_);
lean_dec_ref_known(v___x_2699_, 1);
v___x_2701_ = l_Lean_Expr_mvarId_x21(v_a_2700_);
lean_inc(v_ctorName_2688_);
v___x_2702_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(v_ctorName_2688_, v___x_2701_, v_a_2691_, v_a_2692_, v_a_2693_, v_a_2694_);
if (lean_obj_tag(v___x_2702_) == 0)
{
lean_object* v_a_2703_; uint8_t v___x_2704_; lean_object* v___x_2705_; 
v_a_2703_ = lean_ctor_get(v___x_2702_, 0);
lean_inc(v_a_2703_);
lean_dec_ref_known(v___x_2702_, 1);
v___x_2704_ = 1;
v___x_2705_ = l_Lean_MVarId_refl(v_a_2703_, v___x_2704_, v_a_2691_, v_a_2692_, v_a_2693_, v_a_2694_);
if (lean_obj_tag(v___x_2705_) == 0)
{
lean_object* v___x_2706_; 
lean_dec_ref_known(v___x_2705_, 1);
lean_dec(v_ctorName_2688_);
v___x_2706_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v_a_2700_, v_a_2692_);
return v___x_2706_;
}
else
{
lean_object* v_a_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2729_; 
lean_dec(v_a_2700_);
v_a_2707_ = lean_ctor_get(v___x_2705_, 0);
v_isSharedCheck_2729_ = !lean_is_exclusive(v___x_2705_);
if (v_isSharedCheck_2729_ == 0)
{
v___x_2709_ = v___x_2705_;
v_isShared_2710_ = v_isSharedCheck_2729_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_a_2707_);
lean_dec(v___x_2705_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2729_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
uint8_t v___x_2711_; 
v___x_2711_ = l_Lean_Exception_isInterrupt(v_a_2707_);
if (v___x_2711_ == 0)
{
uint8_t v___x_2712_; 
lean_inc(v_a_2707_);
v___x_2712_ = l_Lean_Exception_isRuntime(v_a_2707_);
if (v___x_2712_ == 0)
{
lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v_a_2715_; lean_object* v___x_2717_; uint8_t v_isShared_2718_; uint8_t v_isSharedCheck_2722_; 
lean_del_object(v___x_2709_);
lean_dec(v_a_2707_);
v___x_2713_ = l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(v_ctorName_2688_);
v___x_2714_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_2713_, v_a_2691_, v_a_2692_, v_a_2693_, v_a_2694_);
v_a_2715_ = lean_ctor_get(v___x_2714_, 0);
v_isSharedCheck_2722_ = !lean_is_exclusive(v___x_2714_);
if (v_isSharedCheck_2722_ == 0)
{
v___x_2717_ = v___x_2714_;
v_isShared_2718_ = v_isSharedCheck_2722_;
goto v_resetjp_2716_;
}
else
{
lean_inc(v_a_2715_);
lean_dec(v___x_2714_);
v___x_2717_ = lean_box(0);
v_isShared_2718_ = v_isSharedCheck_2722_;
goto v_resetjp_2716_;
}
v_resetjp_2716_:
{
lean_object* v___x_2720_; 
if (v_isShared_2718_ == 0)
{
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
return v___x_2720_;
}
}
}
else
{
lean_object* v___x_2724_; 
lean_dec(v_ctorName_2688_);
if (v_isShared_2710_ == 0)
{
v___x_2724_ = v___x_2709_;
goto v_reusejp_2723_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v_a_2707_);
v___x_2724_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2723_;
}
v_reusejp_2723_:
{
return v___x_2724_;
}
}
}
else
{
lean_object* v___x_2727_; 
lean_dec(v_ctorName_2688_);
if (v_isShared_2710_ == 0)
{
v___x_2727_ = v___x_2709_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2728_; 
v_reuseFailAlloc_2728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2728_, 0, v_a_2707_);
v___x_2727_ = v_reuseFailAlloc_2728_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
return v___x_2727_;
}
}
}
}
}
else
{
lean_object* v_a_2730_; lean_object* v___x_2732_; uint8_t v_isShared_2733_; uint8_t v_isSharedCheck_2737_; 
lean_dec(v_a_2700_);
lean_dec(v_ctorName_2688_);
v_a_2730_ = lean_ctor_get(v___x_2702_, 0);
v_isSharedCheck_2737_ = !lean_is_exclusive(v___x_2702_);
if (v_isSharedCheck_2737_ == 0)
{
v___x_2732_ = v___x_2702_;
v_isShared_2733_ = v_isSharedCheck_2737_;
goto v_resetjp_2731_;
}
else
{
lean_inc(v_a_2730_);
lean_dec(v___x_2702_);
v___x_2732_ = lean_box(0);
v_isShared_2733_ = v_isSharedCheck_2737_;
goto v_resetjp_2731_;
}
v_resetjp_2731_:
{
lean_object* v___x_2735_; 
if (v_isShared_2733_ == 0)
{
v___x_2735_ = v___x_2732_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v_a_2730_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
return v___x_2735_;
}
}
}
}
else
{
lean_dec(v_ctorName_2688_);
return v___x_2699_;
}
}
else
{
lean_dec(v_ctorName_2688_);
return v___x_2696_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst___boxed(lean_object* v_ctorName_2738_, lean_object* v_eq_2739_, lean_object* v_andEqs_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_){
_start:
{
lean_object* v_res_2746_; 
v_res_2746_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_ctorName_2738_, v_eq_2739_, v_andEqs_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_);
lean_dec(v_a_2744_);
lean_dec_ref(v_a_2743_);
lean_dec(v_a_2742_);
lean_dec_ref(v_a_2741_);
return v_res_2746_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0(lean_object* v_ctorName_2747_, lean_object* v_inst_2748_, lean_object* v_a_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_){
_start:
{
lean_object* v___x_2755_; 
v___x_2755_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(v_ctorName_2747_, v_a_2749_, v___y_2750_, v___y_2751_, v___y_2752_, v___y_2753_);
return v___x_2755_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___boxed(lean_object* v_ctorName_2756_, lean_object* v_inst_2757_, lean_object* v_a_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_, lean_object* v___y_2763_){
_start:
{
lean_object* v_res_2764_; 
v_res_2764_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0(v_ctorName_2756_, v_inst_2757_, v_a_2758_, v___y_2759_, v___y_2760_, v___y_2761_, v___y_2762_);
lean_dec(v___y_2762_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2760_);
lean_dec_ref(v___y_2759_);
return v_res_2764_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(lean_object* v_a_2765_, lean_object* v_a_2766_){
_start:
{
if (lean_obj_tag(v_a_2765_) == 0)
{
lean_object* v___x_2767_; 
v___x_2767_ = l_List_reverse___redArg(v_a_2766_);
return v___x_2767_;
}
else
{
lean_object* v_head_2768_; lean_object* v_tail_2769_; lean_object* v___x_2771_; uint8_t v_isShared_2772_; uint8_t v_isSharedCheck_2778_; 
v_head_2768_ = lean_ctor_get(v_a_2765_, 0);
v_tail_2769_ = lean_ctor_get(v_a_2765_, 1);
v_isSharedCheck_2778_ = !lean_is_exclusive(v_a_2765_);
if (v_isSharedCheck_2778_ == 0)
{
v___x_2771_ = v_a_2765_;
v_isShared_2772_ = v_isSharedCheck_2778_;
goto v_resetjp_2770_;
}
else
{
lean_inc(v_tail_2769_);
lean_inc(v_head_2768_);
lean_dec(v_a_2765_);
v___x_2771_ = lean_box(0);
v_isShared_2772_ = v_isSharedCheck_2778_;
goto v_resetjp_2770_;
}
v_resetjp_2770_:
{
lean_object* v___x_2773_; lean_object* v___x_2775_; 
v___x_2773_ = l_Lean_mkLevelParam(v_head_2768_);
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 1, v_a_2766_);
lean_ctor_set(v___x_2771_, 0, v___x_2773_);
v___x_2775_ = v___x_2771_;
goto v_reusejp_2774_;
}
else
{
lean_object* v_reuseFailAlloc_2777_; 
v_reuseFailAlloc_2777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2777_, 0, v___x_2773_);
lean_ctor_set(v_reuseFailAlloc_2777_, 1, v_a_2766_);
v___x_2775_ = v_reuseFailAlloc_2777_;
goto v_reusejp_2774_;
}
v_reusejp_2774_:
{
v_a_2765_ = v_tail_2769_;
v_a_2766_ = v___x_2775_;
goto _start;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2(void){
_start:
{
lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2783_ = lean_box(0);
v___x_2784_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1));
v___x_2785_ = l_Lean_mkConst(v___x_2784_, v___x_2783_);
return v___x_2785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(lean_object* v_name_2786_, lean_object* v_levelParams_2787_, lean_object* v_xs_2788_, lean_object* v_eq_2789_, lean_object* v_andEqs_2790_, uint8_t v___x_2791_, uint8_t v_hasTrace_2792_, uint8_t v___x_2793_, lean_object* v_name_2794_, lean_object* v_a_2795_, uint8_t v_useCongr_2796_, lean_object* v_ctor_2797_, lean_object* v_numFields_2798_, lean_object* v_____r_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_){
_start:
{
lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v_rev_2810_; 
lean_inc(v_name_2786_);
v___x_2805_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2786_);
v___x_2806_ = lean_box(0);
lean_inc(v_levelParams_2787_);
v___x_2807_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2787_, v___x_2806_);
v___x_2808_ = l_Lean_mkConst(v___x_2805_, v___x_2807_);
if (v_useCongr_2796_ == 0)
{
lean_object* v___x_2833_; 
lean_dec(v_numFields_2798_);
lean_dec_ref(v_ctor_2797_);
lean_inc_ref(v_andEqs_2790_);
lean_inc_ref(v_eq_2789_);
v___x_2833_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2786_, v_eq_2789_, v_andEqs_2790_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_);
if (lean_obj_tag(v___x_2833_) == 0)
{
lean_object* v_a_2834_; 
v_a_2834_ = lean_ctor_get(v___x_2833_, 0);
lean_inc(v_a_2834_);
lean_dec_ref_known(v___x_2833_, 1);
v_rev_2810_ = v_a_2834_;
goto v___jp_2809_;
}
else
{
lean_object* v_a_2835_; lean_object* v___x_2837_; uint8_t v_isShared_2838_; uint8_t v_isSharedCheck_2842_; 
lean_dec_ref(v___x_2808_);
lean_dec_ref(v_a_2795_);
lean_dec(v_name_2794_);
lean_dec_ref(v_andEqs_2790_);
lean_dec_ref(v_eq_2789_);
lean_dec(v_levelParams_2787_);
v_a_2835_ = lean_ctor_get(v___x_2833_, 0);
v_isSharedCheck_2842_ = !lean_is_exclusive(v___x_2833_);
if (v_isSharedCheck_2842_ == 0)
{
v___x_2837_ = v___x_2833_;
v_isShared_2838_ = v_isSharedCheck_2842_;
goto v_resetjp_2836_;
}
else
{
lean_inc(v_a_2835_);
lean_dec(v___x_2833_);
v___x_2837_ = lean_box(0);
v_isShared_2838_ = v_isSharedCheck_2842_;
goto v_resetjp_2836_;
}
v_resetjp_2836_:
{
lean_object* v___x_2840_; 
if (v_isShared_2838_ == 0)
{
v___x_2840_ = v___x_2837_;
goto v_reusejp_2839_;
}
else
{
lean_object* v_reuseFailAlloc_2841_; 
v_reuseFailAlloc_2841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2841_, 0, v_a_2835_);
v___x_2840_ = v_reuseFailAlloc_2841_;
goto v_reusejp_2839_;
}
v_reusejp_2839_:
{
return v___x_2840_;
}
}
}
}
else
{
lean_object* v___x_2843_; 
lean_dec(v_name_2786_);
lean_inc_ref(v_andEqs_2790_);
v___x_2843_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2797_, v_andEqs_2790_, v_numFields_2798_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_);
if (lean_obj_tag(v___x_2843_) == 0)
{
lean_object* v_a_2844_; 
v_a_2844_ = lean_ctor_get(v___x_2843_, 0);
lean_inc(v_a_2844_);
lean_dec_ref_known(v___x_2843_, 1);
v_rev_2810_ = v_a_2844_;
goto v___jp_2809_;
}
else
{
lean_object* v_a_2845_; lean_object* v___x_2847_; uint8_t v_isShared_2848_; uint8_t v_isSharedCheck_2852_; 
lean_dec_ref(v___x_2808_);
lean_dec_ref(v_a_2795_);
lean_dec(v_name_2794_);
lean_dec_ref(v_andEqs_2790_);
lean_dec_ref(v_eq_2789_);
lean_dec(v_levelParams_2787_);
v_a_2845_ = lean_ctor_get(v___x_2843_, 0);
v_isSharedCheck_2852_ = !lean_is_exclusive(v___x_2843_);
if (v_isSharedCheck_2852_ == 0)
{
v___x_2847_ = v___x_2843_;
v_isShared_2848_ = v_isSharedCheck_2852_;
goto v_resetjp_2846_;
}
else
{
lean_inc(v_a_2845_);
lean_dec(v___x_2843_);
v___x_2847_ = lean_box(0);
v_isShared_2848_ = v_isSharedCheck_2852_;
goto v_resetjp_2846_;
}
v_resetjp_2846_:
{
lean_object* v___x_2850_; 
if (v_isShared_2848_ == 0)
{
v___x_2850_ = v___x_2847_;
goto v_reusejp_2849_;
}
else
{
lean_object* v_reuseFailAlloc_2851_; 
v_reuseFailAlloc_2851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2851_, 0, v_a_2845_);
v___x_2850_ = v_reuseFailAlloc_2851_;
goto v_reusejp_2849_;
}
v_reusejp_2849_:
{
return v___x_2850_;
}
}
}
}
v___jp_2809_:
{
lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; 
v___x_2811_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2);
v___x_2812_ = l_Lean_mkAppN(v___x_2808_, v_xs_2788_);
v___x_2813_ = l_Lean_mkApp4(v___x_2811_, v_eq_2789_, v_andEqs_2790_, v___x_2812_, v_rev_2810_);
v___x_2814_ = l_Lean_Meta_mkLambdaFVars(v_xs_2788_, v___x_2813_, v___x_2791_, v_hasTrace_2792_, v___x_2791_, v_hasTrace_2792_, v___x_2793_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_);
if (lean_obj_tag(v___x_2814_) == 0)
{
lean_object* v_a_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; 
v_a_2815_ = lean_ctor_get(v___x_2814_, 0);
lean_inc(v_a_2815_);
lean_dec_ref_known(v___x_2814_, 1);
lean_inc_n(v_name_2794_, 2);
v___x_2816_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2816_, 0, v_name_2794_);
lean_ctor_set(v___x_2816_, 1, v_levelParams_2787_);
lean_ctor_set(v___x_2816_, 2, v_a_2795_);
v___x_2817_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2817_, 0, v_name_2794_);
lean_ctor_set(v___x_2817_, 1, v___x_2806_);
v___x_2818_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2818_, 0, v___x_2816_);
lean_ctor_set(v___x_2818_, 1, v_a_2815_);
lean_ctor_set(v___x_2818_, 2, v___x_2817_);
v___x_2819_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2819_, 0, v___x_2818_);
v___x_2820_ = l_Lean_addDecl(v___x_2819_, v___x_2791_, v___y_2802_, v___y_2803_);
if (lean_obj_tag(v___x_2820_) == 0)
{
lean_object* v___x_2821_; uint8_t v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; 
lean_dec_ref_known(v___x_2820_, 1);
v___x_2821_ = l_Lean_Meta_simpExtension;
v___x_2822_ = 0;
v___x_2823_ = lean_unsigned_to_nat(1000u);
v___x_2824_ = l_Lean_Meta_addSimpTheorem(v___x_2821_, v_name_2794_, v_hasTrace_2792_, v___x_2791_, v___x_2822_, v___x_2823_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_);
return v___x_2824_;
}
else
{
lean_dec(v_name_2794_);
return v___x_2820_;
}
}
else
{
lean_object* v_a_2825_; lean_object* v___x_2827_; uint8_t v_isShared_2828_; uint8_t v_isSharedCheck_2832_; 
lean_dec_ref(v_a_2795_);
lean_dec(v_name_2794_);
lean_dec(v_levelParams_2787_);
v_a_2825_ = lean_ctor_get(v___x_2814_, 0);
v_isSharedCheck_2832_ = !lean_is_exclusive(v___x_2814_);
if (v_isSharedCheck_2832_ == 0)
{
v___x_2827_ = v___x_2814_;
v_isShared_2828_ = v_isSharedCheck_2832_;
goto v_resetjp_2826_;
}
else
{
lean_inc(v_a_2825_);
lean_dec(v___x_2814_);
v___x_2827_ = lean_box(0);
v_isShared_2828_ = v_isSharedCheck_2832_;
goto v_resetjp_2826_;
}
v_resetjp_2826_:
{
lean_object* v___x_2830_; 
if (v_isShared_2828_ == 0)
{
v___x_2830_ = v___x_2827_;
goto v_reusejp_2829_;
}
else
{
lean_object* v_reuseFailAlloc_2831_; 
v_reuseFailAlloc_2831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2831_, 0, v_a_2825_);
v___x_2830_ = v_reuseFailAlloc_2831_;
goto v_reusejp_2829_;
}
v_reusejp_2829_:
{
return v___x_2830_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___boxed(lean_object** _args){
lean_object* v_name_2853_ = _args[0];
lean_object* v_levelParams_2854_ = _args[1];
lean_object* v_xs_2855_ = _args[2];
lean_object* v_eq_2856_ = _args[3];
lean_object* v_andEqs_2857_ = _args[4];
lean_object* v___x_2858_ = _args[5];
lean_object* v_hasTrace_2859_ = _args[6];
lean_object* v___x_2860_ = _args[7];
lean_object* v_name_2861_ = _args[8];
lean_object* v_a_2862_ = _args[9];
lean_object* v_useCongr_2863_ = _args[10];
lean_object* v_ctor_2864_ = _args[11];
lean_object* v_numFields_2865_ = _args[12];
lean_object* v_____r_2866_ = _args[13];
lean_object* v___y_2867_ = _args[14];
lean_object* v___y_2868_ = _args[15];
lean_object* v___y_2869_ = _args[16];
lean_object* v___y_2870_ = _args[17];
lean_object* v___y_2871_ = _args[18];
_start:
{
uint8_t v___x_9782__boxed_2872_; uint8_t v_hasTrace_boxed_2873_; uint8_t v___x_9783__boxed_2874_; uint8_t v_useCongr_boxed_2875_; lean_object* v_res_2876_; 
v___x_9782__boxed_2872_ = lean_unbox(v___x_2858_);
v_hasTrace_boxed_2873_ = lean_unbox(v_hasTrace_2859_);
v___x_9783__boxed_2874_ = lean_unbox(v___x_2860_);
v_useCongr_boxed_2875_ = lean_unbox(v_useCongr_2863_);
v_res_2876_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(v_name_2853_, v_levelParams_2854_, v_xs_2855_, v_eq_2856_, v_andEqs_2857_, v___x_9782__boxed_2872_, v_hasTrace_boxed_2873_, v___x_9783__boxed_2874_, v_name_2861_, v_a_2862_, v_useCongr_boxed_2875_, v_ctor_2864_, v_numFields_2865_, v_____r_2866_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_);
lean_dec(v___y_2870_);
lean_dec_ref(v___y_2869_);
lean_dec(v___y_2868_);
lean_dec_ref(v___y_2867_);
lean_dec_ref(v_xs_2855_);
return v_res_2876_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(lean_object* v_name_2877_, lean_object* v_levelParams_2878_, lean_object* v_xs_2879_, lean_object* v_eq_2880_, lean_object* v_andEqs_2881_, uint8_t v___x_2882_, uint8_t v___x_2883_, uint8_t v___x_2884_, lean_object* v_name_2885_, lean_object* v_a_2886_, uint8_t v_useCongr_2887_, lean_object* v_ctor_2888_, lean_object* v_numFields_2889_, lean_object* v_____r_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_){
_start:
{
lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v_rev_2901_; 
lean_inc(v_name_2877_);
v___x_2896_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2877_);
v___x_2897_ = lean_box(0);
lean_inc(v_levelParams_2878_);
v___x_2898_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2878_, v___x_2897_);
v___x_2899_ = l_Lean_mkConst(v___x_2896_, v___x_2898_);
if (v_useCongr_2887_ == 0)
{
lean_object* v___x_2924_; 
lean_dec(v_numFields_2889_);
lean_dec_ref(v_ctor_2888_);
lean_inc_ref(v_andEqs_2881_);
lean_inc_ref(v_eq_2880_);
v___x_2924_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2877_, v_eq_2880_, v_andEqs_2881_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_);
if (lean_obj_tag(v___x_2924_) == 0)
{
lean_object* v_a_2925_; 
v_a_2925_ = lean_ctor_get(v___x_2924_, 0);
lean_inc(v_a_2925_);
lean_dec_ref_known(v___x_2924_, 1);
v_rev_2901_ = v_a_2925_;
goto v___jp_2900_;
}
else
{
lean_object* v_a_2926_; lean_object* v___x_2928_; uint8_t v_isShared_2929_; uint8_t v_isSharedCheck_2933_; 
lean_dec_ref(v___x_2899_);
lean_dec_ref(v_a_2886_);
lean_dec(v_name_2885_);
lean_dec_ref(v_andEqs_2881_);
lean_dec_ref(v_eq_2880_);
lean_dec(v_levelParams_2878_);
v_a_2926_ = lean_ctor_get(v___x_2924_, 0);
v_isSharedCheck_2933_ = !lean_is_exclusive(v___x_2924_);
if (v_isSharedCheck_2933_ == 0)
{
v___x_2928_ = v___x_2924_;
v_isShared_2929_ = v_isSharedCheck_2933_;
goto v_resetjp_2927_;
}
else
{
lean_inc(v_a_2926_);
lean_dec(v___x_2924_);
v___x_2928_ = lean_box(0);
v_isShared_2929_ = v_isSharedCheck_2933_;
goto v_resetjp_2927_;
}
v_resetjp_2927_:
{
lean_object* v___x_2931_; 
if (v_isShared_2929_ == 0)
{
v___x_2931_ = v___x_2928_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v_a_2926_);
v___x_2931_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
return v___x_2931_;
}
}
}
}
else
{
lean_object* v___x_2934_; 
lean_dec(v_name_2877_);
lean_inc_ref(v_andEqs_2881_);
v___x_2934_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2888_, v_andEqs_2881_, v_numFields_2889_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_);
if (lean_obj_tag(v___x_2934_) == 0)
{
lean_object* v_a_2935_; 
v_a_2935_ = lean_ctor_get(v___x_2934_, 0);
lean_inc(v_a_2935_);
lean_dec_ref_known(v___x_2934_, 1);
v_rev_2901_ = v_a_2935_;
goto v___jp_2900_;
}
else
{
lean_object* v_a_2936_; lean_object* v___x_2938_; uint8_t v_isShared_2939_; uint8_t v_isSharedCheck_2943_; 
lean_dec_ref(v___x_2899_);
lean_dec_ref(v_a_2886_);
lean_dec(v_name_2885_);
lean_dec_ref(v_andEqs_2881_);
lean_dec_ref(v_eq_2880_);
lean_dec(v_levelParams_2878_);
v_a_2936_ = lean_ctor_get(v___x_2934_, 0);
v_isSharedCheck_2943_ = !lean_is_exclusive(v___x_2934_);
if (v_isSharedCheck_2943_ == 0)
{
v___x_2938_ = v___x_2934_;
v_isShared_2939_ = v_isSharedCheck_2943_;
goto v_resetjp_2937_;
}
else
{
lean_inc(v_a_2936_);
lean_dec(v___x_2934_);
v___x_2938_ = lean_box(0);
v_isShared_2939_ = v_isSharedCheck_2943_;
goto v_resetjp_2937_;
}
v_resetjp_2937_:
{
lean_object* v___x_2941_; 
if (v_isShared_2939_ == 0)
{
v___x_2941_ = v___x_2938_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2942_; 
v_reuseFailAlloc_2942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2942_, 0, v_a_2936_);
v___x_2941_ = v_reuseFailAlloc_2942_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
return v___x_2941_;
}
}
}
}
v___jp_2900_:
{
lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; 
v___x_2902_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2);
v___x_2903_ = l_Lean_mkAppN(v___x_2899_, v_xs_2879_);
v___x_2904_ = l_Lean_mkApp4(v___x_2902_, v_eq_2880_, v_andEqs_2881_, v___x_2903_, v_rev_2901_);
v___x_2905_ = l_Lean_Meta_mkLambdaFVars(v_xs_2879_, v___x_2904_, v___x_2882_, v___x_2883_, v___x_2882_, v___x_2883_, v___x_2884_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_);
if (lean_obj_tag(v___x_2905_) == 0)
{
lean_object* v_a_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; 
v_a_2906_ = lean_ctor_get(v___x_2905_, 0);
lean_inc(v_a_2906_);
lean_dec_ref_known(v___x_2905_, 1);
lean_inc_n(v_name_2885_, 2);
v___x_2907_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2907_, 0, v_name_2885_);
lean_ctor_set(v___x_2907_, 1, v_levelParams_2878_);
lean_ctor_set(v___x_2907_, 2, v_a_2886_);
v___x_2908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2908_, 0, v_name_2885_);
lean_ctor_set(v___x_2908_, 1, v___x_2897_);
v___x_2909_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2909_, 0, v___x_2907_);
lean_ctor_set(v___x_2909_, 1, v_a_2906_);
lean_ctor_set(v___x_2909_, 2, v___x_2908_);
v___x_2910_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2910_, 0, v___x_2909_);
v___x_2911_ = l_Lean_addDecl(v___x_2910_, v___x_2882_, v___y_2893_, v___y_2894_);
if (lean_obj_tag(v___x_2911_) == 0)
{
lean_object* v___x_2912_; uint8_t v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; 
lean_dec_ref_known(v___x_2911_, 1);
v___x_2912_ = l_Lean_Meta_simpExtension;
v___x_2913_ = 0;
v___x_2914_ = lean_unsigned_to_nat(1000u);
v___x_2915_ = l_Lean_Meta_addSimpTheorem(v___x_2912_, v_name_2885_, v___x_2883_, v___x_2882_, v___x_2913_, v___x_2914_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_);
return v___x_2915_;
}
else
{
lean_dec(v_name_2885_);
return v___x_2911_;
}
}
else
{
lean_object* v_a_2916_; lean_object* v___x_2918_; uint8_t v_isShared_2919_; uint8_t v_isSharedCheck_2923_; 
lean_dec_ref(v_a_2886_);
lean_dec(v_name_2885_);
lean_dec(v_levelParams_2878_);
v_a_2916_ = lean_ctor_get(v___x_2905_, 0);
v_isSharedCheck_2923_ = !lean_is_exclusive(v___x_2905_);
if (v_isSharedCheck_2923_ == 0)
{
v___x_2918_ = v___x_2905_;
v_isShared_2919_ = v_isSharedCheck_2923_;
goto v_resetjp_2917_;
}
else
{
lean_inc(v_a_2916_);
lean_dec(v___x_2905_);
v___x_2918_ = lean_box(0);
v_isShared_2919_ = v_isSharedCheck_2923_;
goto v_resetjp_2917_;
}
v_resetjp_2917_:
{
lean_object* v___x_2921_; 
if (v_isShared_2919_ == 0)
{
v___x_2921_ = v___x_2918_;
goto v_reusejp_2920_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v_a_2916_);
v___x_2921_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2920_;
}
v_reusejp_2920_:
{
return v___x_2921_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0___boxed(lean_object** _args){
lean_object* v_name_2944_ = _args[0];
lean_object* v_levelParams_2945_ = _args[1];
lean_object* v_xs_2946_ = _args[2];
lean_object* v_eq_2947_ = _args[3];
lean_object* v_andEqs_2948_ = _args[4];
lean_object* v___x_2949_ = _args[5];
lean_object* v___x_2950_ = _args[6];
lean_object* v___x_2951_ = _args[7];
lean_object* v_name_2952_ = _args[8];
lean_object* v_a_2953_ = _args[9];
lean_object* v_useCongr_2954_ = _args[10];
lean_object* v_ctor_2955_ = _args[11];
lean_object* v_numFields_2956_ = _args[12];
lean_object* v_____r_2957_ = _args[13];
lean_object* v___y_2958_ = _args[14];
lean_object* v___y_2959_ = _args[15];
lean_object* v___y_2960_ = _args[16];
lean_object* v___y_2961_ = _args[17];
lean_object* v___y_2962_ = _args[18];
_start:
{
uint8_t v___x_9920__boxed_2963_; uint8_t v___x_9921__boxed_2964_; uint8_t v___x_9922__boxed_2965_; uint8_t v_useCongr_boxed_2966_; lean_object* v_res_2967_; 
v___x_9920__boxed_2963_ = lean_unbox(v___x_2949_);
v___x_9921__boxed_2964_ = lean_unbox(v___x_2950_);
v___x_9922__boxed_2965_ = lean_unbox(v___x_2951_);
v_useCongr_boxed_2966_ = lean_unbox(v_useCongr_2954_);
v_res_2967_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(v_name_2944_, v_levelParams_2945_, v_xs_2946_, v_eq_2947_, v_andEqs_2948_, v___x_9920__boxed_2963_, v___x_9921__boxed_2964_, v___x_9922__boxed_2965_, v_name_2952_, v_a_2953_, v_useCongr_boxed_2966_, v_ctor_2955_, v_numFields_2956_, v_____r_2957_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_);
lean_dec(v___y_2961_);
lean_dec_ref(v___y_2960_);
lean_dec(v___y_2959_);
lean_dec_ref(v___y_2958_);
lean_dec_ref(v_xs_2946_);
return v_res_2967_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(lean_object* v_ctorVal_2968_, lean_object* v_xs_2969_, lean_object* v_ctor_2970_, lean_object* v_eq_2971_, lean_object* v_andEqs_2972_, uint8_t v_useCongr_2973_, lean_object* v_a_2974_, lean_object* v_a_2975_, lean_object* v_a_2976_, lean_object* v_a_2977_){
_start:
{
lean_object* v_toConstantVal_2979_; lean_object* v_toCold_2980_; lean_object* v_options_2981_; lean_object* v_numFields_2982_; lean_object* v_name_2983_; lean_object* v_levelParams_2984_; lean_object* v___x_2986_; uint8_t v_isShared_2987_; uint8_t v_isSharedCheck_3267_; 
v_toConstantVal_2979_ = lean_ctor_get(v_ctorVal_2968_, 0);
lean_inc_ref(v_toConstantVal_2979_);
v_toCold_2980_ = lean_ctor_get(v_a_2976_, 0);
v_options_2981_ = lean_ctor_get(v_toCold_2980_, 2);
v_numFields_2982_ = lean_ctor_get(v_ctorVal_2968_, 4);
lean_inc(v_numFields_2982_);
lean_dec_ref(v_ctorVal_2968_);
v_name_2983_ = lean_ctor_get(v_toConstantVal_2979_, 0);
v_levelParams_2984_ = lean_ctor_get(v_toConstantVal_2979_, 1);
v_isSharedCheck_3267_ = !lean_is_exclusive(v_toConstantVal_2979_);
if (v_isSharedCheck_3267_ == 0)
{
lean_object* v_unused_3268_; 
v_unused_3268_ = lean_ctor_get(v_toConstantVal_2979_, 2);
lean_dec(v_unused_3268_);
v___x_2986_ = v_toConstantVal_2979_;
v_isShared_2987_ = v_isSharedCheck_3267_;
goto v_resetjp_2985_;
}
else
{
lean_inc(v_levelParams_2984_);
lean_inc(v_name_2983_);
lean_dec(v_toConstantVal_2979_);
v___x_2986_ = lean_box(0);
v_isShared_2987_ = v_isSharedCheck_3267_;
goto v_resetjp_2985_;
}
v_resetjp_2985_:
{
lean_object* v_inheritedTraceOptions_2988_; uint8_t v_hasTrace_2989_; lean_object* v_name_2990_; 
v_inheritedTraceOptions_2988_ = lean_ctor_get(v_toCold_2980_, 11);
v_hasTrace_2989_ = lean_ctor_get_uint8(v_options_2981_, sizeof(void*)*1);
lean_inc(v_name_2983_);
v_name_2990_ = l_Lean_Meta_mkInjectiveEqTheoremNameFor(v_name_2983_);
if (v_hasTrace_2989_ == 0)
{
lean_object* v___x_2991_; 
lean_inc_ref(v_andEqs_2972_);
lean_inc_ref(v_eq_2971_);
v___x_2991_ = l_Lean_Meta_mkEq(v_eq_2971_, v_andEqs_2972_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_2991_) == 0)
{
lean_object* v_a_2992_; uint8_t v___x_2993_; uint8_t v___x_2994_; lean_object* v___x_2995_; 
v_a_2992_ = lean_ctor_get(v___x_2991_, 0);
lean_inc(v_a_2992_);
lean_dec_ref_known(v___x_2991_, 1);
v___x_2993_ = 1;
v___x_2994_ = 1;
v___x_2995_ = l_Lean_Meta_mkForallFVars(v_xs_2969_, v_a_2992_, v_hasTrace_2989_, v___x_2993_, v___x_2993_, v___x_2994_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_2995_) == 0)
{
lean_object* v_a_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v_rev_3002_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; 
v_a_2996_ = lean_ctor_get(v___x_2995_, 0);
lean_inc(v_a_2996_);
lean_dec_ref_known(v___x_2995_, 1);
lean_inc(v_name_2983_);
v___x_2997_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2983_);
v___x_2998_ = lean_box(0);
lean_inc(v_levelParams_2984_);
v___x_2999_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2984_, v___x_2998_);
v___x_3000_ = l_Lean_mkConst(v___x_2997_, v___x_2999_);
if (v_useCongr_2973_ == 0)
{
lean_object* v___x_3031_; 
lean_dec(v_numFields_2982_);
lean_dec_ref(v_ctor_2970_);
lean_inc_ref(v_andEqs_2972_);
lean_inc_ref(v_eq_2971_);
v___x_3031_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2983_, v_eq_2971_, v_andEqs_2972_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_3031_) == 0)
{
lean_object* v_a_3032_; 
v_a_3032_ = lean_ctor_get(v___x_3031_, 0);
lean_inc(v_a_3032_);
lean_dec_ref_known(v___x_3031_, 1);
v_rev_3002_ = v_a_3032_;
v___y_3003_ = v_a_2974_;
v___y_3004_ = v_a_2975_;
v___y_3005_ = v_a_2976_;
v___y_3006_ = v_a_2977_;
goto v___jp_3001_;
}
else
{
lean_object* v_a_3033_; lean_object* v___x_3035_; uint8_t v_isShared_3036_; uint8_t v_isSharedCheck_3040_; 
lean_dec_ref(v___x_3000_);
lean_dec(v_a_2996_);
lean_dec(v_name_2990_);
lean_del_object(v___x_2986_);
lean_dec(v_levelParams_2984_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
v_a_3033_ = lean_ctor_get(v___x_3031_, 0);
v_isSharedCheck_3040_ = !lean_is_exclusive(v___x_3031_);
if (v_isSharedCheck_3040_ == 0)
{
v___x_3035_ = v___x_3031_;
v_isShared_3036_ = v_isSharedCheck_3040_;
goto v_resetjp_3034_;
}
else
{
lean_inc(v_a_3033_);
lean_dec(v___x_3031_);
v___x_3035_ = lean_box(0);
v_isShared_3036_ = v_isSharedCheck_3040_;
goto v_resetjp_3034_;
}
v_resetjp_3034_:
{
lean_object* v___x_3038_; 
if (v_isShared_3036_ == 0)
{
v___x_3038_ = v___x_3035_;
goto v_reusejp_3037_;
}
else
{
lean_object* v_reuseFailAlloc_3039_; 
v_reuseFailAlloc_3039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3039_, 0, v_a_3033_);
v___x_3038_ = v_reuseFailAlloc_3039_;
goto v_reusejp_3037_;
}
v_reusejp_3037_:
{
return v___x_3038_;
}
}
}
}
else
{
lean_object* v___x_3041_; 
lean_dec(v_name_2983_);
lean_inc_ref(v_andEqs_2972_);
v___x_3041_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2970_, v_andEqs_2972_, v_numFields_2982_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_3041_) == 0)
{
lean_object* v_a_3042_; 
v_a_3042_ = lean_ctor_get(v___x_3041_, 0);
lean_inc(v_a_3042_);
lean_dec_ref_known(v___x_3041_, 1);
v_rev_3002_ = v_a_3042_;
v___y_3003_ = v_a_2974_;
v___y_3004_ = v_a_2975_;
v___y_3005_ = v_a_2976_;
v___y_3006_ = v_a_2977_;
goto v___jp_3001_;
}
else
{
lean_object* v_a_3043_; lean_object* v___x_3045_; uint8_t v_isShared_3046_; uint8_t v_isSharedCheck_3050_; 
lean_dec_ref(v___x_3000_);
lean_dec(v_a_2996_);
lean_dec(v_name_2990_);
lean_del_object(v___x_2986_);
lean_dec(v_levelParams_2984_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
v_a_3043_ = lean_ctor_get(v___x_3041_, 0);
v_isSharedCheck_3050_ = !lean_is_exclusive(v___x_3041_);
if (v_isSharedCheck_3050_ == 0)
{
v___x_3045_ = v___x_3041_;
v_isShared_3046_ = v_isSharedCheck_3050_;
goto v_resetjp_3044_;
}
else
{
lean_inc(v_a_3043_);
lean_dec(v___x_3041_);
v___x_3045_ = lean_box(0);
v_isShared_3046_ = v_isSharedCheck_3050_;
goto v_resetjp_3044_;
}
v_resetjp_3044_:
{
lean_object* v___x_3048_; 
if (v_isShared_3046_ == 0)
{
v___x_3048_ = v___x_3045_;
goto v_reusejp_3047_;
}
else
{
lean_object* v_reuseFailAlloc_3049_; 
v_reuseFailAlloc_3049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3049_, 0, v_a_3043_);
v___x_3048_ = v_reuseFailAlloc_3049_;
goto v_reusejp_3047_;
}
v_reusejp_3047_:
{
return v___x_3048_;
}
}
}
}
v___jp_3001_:
{
lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; 
v___x_3007_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2);
v___x_3008_ = l_Lean_mkAppN(v___x_3000_, v_xs_2969_);
v___x_3009_ = l_Lean_mkApp4(v___x_3007_, v_eq_2971_, v_andEqs_2972_, v___x_3008_, v_rev_3002_);
v___x_3010_ = l_Lean_Meta_mkLambdaFVars(v_xs_2969_, v___x_3009_, v_hasTrace_2989_, v___x_2993_, v_hasTrace_2989_, v___x_2993_, v___x_2994_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_);
if (lean_obj_tag(v___x_3010_) == 0)
{
lean_object* v_a_3011_; lean_object* v___x_3013_; 
v_a_3011_ = lean_ctor_get(v___x_3010_, 0);
lean_inc(v_a_3011_);
lean_dec_ref_known(v___x_3010_, 1);
lean_inc(v_name_2990_);
if (v_isShared_2987_ == 0)
{
lean_ctor_set(v___x_2986_, 2, v_a_2996_);
lean_ctor_set(v___x_2986_, 0, v_name_2990_);
v___x_3013_ = v___x_2986_;
goto v_reusejp_3012_;
}
else
{
lean_object* v_reuseFailAlloc_3022_; 
v_reuseFailAlloc_3022_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3022_, 0, v_name_2990_);
lean_ctor_set(v_reuseFailAlloc_3022_, 1, v_levelParams_2984_);
lean_ctor_set(v_reuseFailAlloc_3022_, 2, v_a_2996_);
v___x_3013_ = v_reuseFailAlloc_3022_;
goto v_reusejp_3012_;
}
v_reusejp_3012_:
{
lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; 
lean_inc(v_name_2990_);
v___x_3014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3014_, 0, v_name_2990_);
lean_ctor_set(v___x_3014_, 1, v___x_2998_);
v___x_3015_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3015_, 0, v___x_3013_);
lean_ctor_set(v___x_3015_, 1, v_a_3011_);
lean_ctor_set(v___x_3015_, 2, v___x_3014_);
v___x_3016_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3016_, 0, v___x_3015_);
v___x_3017_ = l_Lean_addDecl(v___x_3016_, v_hasTrace_2989_, v___y_3005_, v___y_3006_);
if (lean_obj_tag(v___x_3017_) == 0)
{
lean_object* v___x_3018_; uint8_t v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; 
lean_dec_ref_known(v___x_3017_, 1);
v___x_3018_ = l_Lean_Meta_simpExtension;
v___x_3019_ = 0;
v___x_3020_ = lean_unsigned_to_nat(1000u);
v___x_3021_ = l_Lean_Meta_addSimpTheorem(v___x_3018_, v_name_2990_, v___x_2993_, v_hasTrace_2989_, v___x_3019_, v___x_3020_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_);
return v___x_3021_;
}
else
{
lean_dec(v_name_2990_);
return v___x_3017_;
}
}
}
else
{
lean_object* v_a_3023_; lean_object* v___x_3025_; uint8_t v_isShared_3026_; uint8_t v_isSharedCheck_3030_; 
lean_dec(v_a_2996_);
lean_dec(v_name_2990_);
lean_del_object(v___x_2986_);
lean_dec(v_levelParams_2984_);
v_a_3023_ = lean_ctor_get(v___x_3010_, 0);
v_isSharedCheck_3030_ = !lean_is_exclusive(v___x_3010_);
if (v_isSharedCheck_3030_ == 0)
{
v___x_3025_ = v___x_3010_;
v_isShared_3026_ = v_isSharedCheck_3030_;
goto v_resetjp_3024_;
}
else
{
lean_inc(v_a_3023_);
lean_dec(v___x_3010_);
v___x_3025_ = lean_box(0);
v_isShared_3026_ = v_isSharedCheck_3030_;
goto v_resetjp_3024_;
}
v_resetjp_3024_:
{
lean_object* v___x_3028_; 
if (v_isShared_3026_ == 0)
{
v___x_3028_ = v___x_3025_;
goto v_reusejp_3027_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v_a_3023_);
v___x_3028_ = v_reuseFailAlloc_3029_;
goto v_reusejp_3027_;
}
v_reusejp_3027_:
{
return v___x_3028_;
}
}
}
}
}
else
{
lean_object* v_a_3051_; lean_object* v___x_3053_; uint8_t v_isShared_3054_; uint8_t v_isSharedCheck_3058_; 
lean_dec(v_name_2990_);
lean_del_object(v___x_2986_);
lean_dec(v_levelParams_2984_);
lean_dec(v_name_2983_);
lean_dec(v_numFields_2982_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
lean_dec_ref(v_ctor_2970_);
v_a_3051_ = lean_ctor_get(v___x_2995_, 0);
v_isSharedCheck_3058_ = !lean_is_exclusive(v___x_2995_);
if (v_isSharedCheck_3058_ == 0)
{
v___x_3053_ = v___x_2995_;
v_isShared_3054_ = v_isSharedCheck_3058_;
goto v_resetjp_3052_;
}
else
{
lean_inc(v_a_3051_);
lean_dec(v___x_2995_);
v___x_3053_ = lean_box(0);
v_isShared_3054_ = v_isSharedCheck_3058_;
goto v_resetjp_3052_;
}
v_resetjp_3052_:
{
lean_object* v___x_3056_; 
if (v_isShared_3054_ == 0)
{
v___x_3056_ = v___x_3053_;
goto v_reusejp_3055_;
}
else
{
lean_object* v_reuseFailAlloc_3057_; 
v_reuseFailAlloc_3057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3057_, 0, v_a_3051_);
v___x_3056_ = v_reuseFailAlloc_3057_;
goto v_reusejp_3055_;
}
v_reusejp_3055_:
{
return v___x_3056_;
}
}
}
}
else
{
lean_object* v_a_3059_; lean_object* v___x_3061_; uint8_t v_isShared_3062_; uint8_t v_isSharedCheck_3066_; 
lean_dec(v_name_2990_);
lean_del_object(v___x_2986_);
lean_dec(v_levelParams_2984_);
lean_dec(v_name_2983_);
lean_dec(v_numFields_2982_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
lean_dec_ref(v_ctor_2970_);
v_a_3059_ = lean_ctor_get(v___x_2991_, 0);
v_isSharedCheck_3066_ = !lean_is_exclusive(v___x_2991_);
if (v_isSharedCheck_3066_ == 0)
{
v___x_3061_ = v___x_2991_;
v_isShared_3062_ = v_isSharedCheck_3066_;
goto v_resetjp_3060_;
}
else
{
lean_inc(v_a_3059_);
lean_dec(v___x_2991_);
v___x_3061_ = lean_box(0);
v_isShared_3062_ = v_isSharedCheck_3066_;
goto v_resetjp_3060_;
}
v_resetjp_3060_:
{
lean_object* v___x_3064_; 
if (v_isShared_3062_ == 0)
{
v___x_3064_ = v___x_3061_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3065_; 
v_reuseFailAlloc_3065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3065_, 0, v_a_3059_);
v___x_3064_ = v_reuseFailAlloc_3065_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
return v___x_3064_;
}
}
}
}
else
{
lean_object* v___f_3067_; lean_object* v_cls_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; uint8_t v___x_3071_; lean_object* v___y_3073_; lean_object* v___y_3074_; lean_object* v_a_3075_; lean_object* v___y_3085_; lean_object* v___y_3086_; lean_object* v_a_3087_; lean_object* v___y_3090_; lean_object* v___y_3091_; lean_object* v___y_3092_; lean_object* v___y_3103_; lean_object* v___y_3104_; lean_object* v_a_3105_; lean_object* v___y_3118_; lean_object* v___y_3119_; lean_object* v_a_3120_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3125_; 
lean_inc(v_name_2990_);
v___f_3067_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___boxed), 7, 1);
lean_closure_set(v___f_3067_, 0, v_name_2990_);
v_cls_3068_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_3069_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1));
v___x_3070_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3);
v___x_3071_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2988_, v_options_2981_, v___x_3070_);
if (v___x_3071_ == 0)
{
lean_object* v___x_3177_; uint8_t v___x_3178_; 
v___x_3177_ = l_Lean_trace_profiler;
v___x_3178_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_2981_, v___x_3177_);
if (v___x_3178_ == 0)
{
lean_object* v___x_3179_; 
lean_dec_ref(v___f_3067_);
lean_inc_ref(v_andEqs_2972_);
lean_inc_ref(v_eq_2971_);
v___x_3179_ = l_Lean_Meta_mkEq(v_eq_2971_, v_andEqs_2972_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_3179_) == 0)
{
lean_object* v_a_3180_; uint8_t v___x_3181_; lean_object* v___x_3182_; 
v_a_3180_ = lean_ctor_get(v___x_3179_, 0);
lean_inc(v_a_3180_);
lean_dec_ref_known(v___x_3179_, 1);
v___x_3181_ = 1;
v___x_3182_ = l_Lean_Meta_mkForallFVars(v_xs_2969_, v_a_3180_, v___x_3178_, v_hasTrace_2989_, v_hasTrace_2989_, v___x_3181_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_3182_) == 0)
{
lean_object* v_a_3183_; lean_object* v___y_3185_; lean_object* v___y_3186_; lean_object* v_rev_3187_; lean_object* v___y_3188_; lean_object* v___y_3189_; lean_object* v___y_3190_; lean_object* v___y_3191_; lean_object* v___y_3219_; lean_object* v___y_3220_; lean_object* v___y_3221_; lean_object* v___y_3222_; 
v_a_3183_ = lean_ctor_get(v___x_3182_, 0);
lean_inc(v_a_3183_);
lean_dec_ref_known(v___x_3182_, 1);
if (v___x_3071_ == 0)
{
v___y_3219_ = v_a_2974_;
v___y_3220_ = v_a_2975_;
v___y_3221_ = v_a_2976_;
v___y_3222_ = v_a_2977_;
goto v___jp_3218_;
}
else
{
lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; 
v___x_3247_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
lean_inc(v_a_3183_);
v___x_3248_ = l_Lean_MessageData_ofExpr(v_a_3183_);
v___x_3249_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3249_, 0, v___x_3247_);
lean_ctor_set(v___x_3249_, 1, v___x_3248_);
v___x_3250_ = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_3068_, v___x_3249_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_3250_) == 0)
{
lean_dec_ref_known(v___x_3250_, 1);
v___y_3219_ = v_a_2974_;
v___y_3220_ = v_a_2975_;
v___y_3221_ = v_a_2976_;
v___y_3222_ = v_a_2977_;
goto v___jp_3218_;
}
else
{
lean_dec(v_a_3183_);
lean_dec(v_name_2990_);
lean_del_object(v___x_2986_);
lean_dec(v_levelParams_2984_);
lean_dec(v_name_2983_);
lean_dec(v_numFields_2982_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
lean_dec_ref(v_ctor_2970_);
return v___x_3250_;
}
}
v___jp_3184_:
{
lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; 
v___x_3192_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1));
v___x_3193_ = l_Lean_mkConst(v___x_3192_, v___y_3185_);
v___x_3194_ = l_Lean_mkAppN(v___y_3186_, v_xs_2969_);
v___x_3195_ = l_Lean_mkApp4(v___x_3193_, v_eq_2971_, v_andEqs_2972_, v___x_3194_, v_rev_3187_);
v___x_3196_ = l_Lean_Meta_mkLambdaFVars(v_xs_2969_, v___x_3195_, v___x_3178_, v_hasTrace_2989_, v___x_3178_, v_hasTrace_2989_, v___x_3181_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3196_) == 0)
{
lean_object* v_a_3197_; lean_object* v___x_3199_; 
v_a_3197_ = lean_ctor_get(v___x_3196_, 0);
lean_inc(v_a_3197_);
lean_dec_ref_known(v___x_3196_, 1);
lean_inc(v_name_2990_);
if (v_isShared_2987_ == 0)
{
lean_ctor_set(v___x_2986_, 2, v_a_3183_);
lean_ctor_set(v___x_2986_, 0, v_name_2990_);
v___x_3199_ = v___x_2986_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3209_; 
v_reuseFailAlloc_3209_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3209_, 0, v_name_2990_);
lean_ctor_set(v_reuseFailAlloc_3209_, 1, v_levelParams_2984_);
lean_ctor_set(v_reuseFailAlloc_3209_, 2, v_a_3183_);
v___x_3199_ = v_reuseFailAlloc_3209_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; 
v___x_3200_ = lean_box(0);
lean_inc(v_name_2990_);
v___x_3201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3201_, 0, v_name_2990_);
lean_ctor_set(v___x_3201_, 1, v___x_3200_);
v___x_3202_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3202_, 0, v___x_3199_);
lean_ctor_set(v___x_3202_, 1, v_a_3197_);
lean_ctor_set(v___x_3202_, 2, v___x_3201_);
v___x_3203_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3203_, 0, v___x_3202_);
v___x_3204_ = l_Lean_addDecl(v___x_3203_, v___x_3178_, v___y_3190_, v___y_3191_);
if (lean_obj_tag(v___x_3204_) == 0)
{
lean_object* v___x_3205_; uint8_t v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; 
lean_dec_ref_known(v___x_3204_, 1);
v___x_3205_ = l_Lean_Meta_simpExtension;
v___x_3206_ = 0;
v___x_3207_ = lean_unsigned_to_nat(1000u);
v___x_3208_ = l_Lean_Meta_addSimpTheorem(v___x_3205_, v_name_2990_, v_hasTrace_2989_, v___x_3178_, v___x_3206_, v___x_3207_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_);
return v___x_3208_;
}
else
{
lean_dec(v_name_2990_);
return v___x_3204_;
}
}
}
else
{
lean_object* v_a_3210_; lean_object* v___x_3212_; uint8_t v_isShared_3213_; uint8_t v_isSharedCheck_3217_; 
lean_dec(v_a_3183_);
lean_dec(v_name_2990_);
lean_del_object(v___x_2986_);
lean_dec(v_levelParams_2984_);
v_a_3210_ = lean_ctor_get(v___x_3196_, 0);
v_isSharedCheck_3217_ = !lean_is_exclusive(v___x_3196_);
if (v_isSharedCheck_3217_ == 0)
{
v___x_3212_ = v___x_3196_;
v_isShared_3213_ = v_isSharedCheck_3217_;
goto v_resetjp_3211_;
}
else
{
lean_inc(v_a_3210_);
lean_dec(v___x_3196_);
v___x_3212_ = lean_box(0);
v_isShared_3213_ = v_isSharedCheck_3217_;
goto v_resetjp_3211_;
}
v_resetjp_3211_:
{
lean_object* v___x_3215_; 
if (v_isShared_3213_ == 0)
{
v___x_3215_ = v___x_3212_;
goto v_reusejp_3214_;
}
else
{
lean_object* v_reuseFailAlloc_3216_; 
v_reuseFailAlloc_3216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3216_, 0, v_a_3210_);
v___x_3215_ = v_reuseFailAlloc_3216_;
goto v_reusejp_3214_;
}
v_reusejp_3214_:
{
return v___x_3215_;
}
}
}
}
v___jp_3218_:
{
lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; 
lean_inc(v_name_2983_);
v___x_3223_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2983_);
v___x_3224_ = lean_box(0);
lean_inc(v_levelParams_2984_);
v___x_3225_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2984_, v___x_3224_);
v___x_3226_ = l_Lean_mkConst(v___x_3223_, v___x_3225_);
if (v_useCongr_2973_ == 0)
{
lean_object* v___x_3227_; 
lean_dec(v_numFields_2982_);
lean_dec_ref(v_ctor_2970_);
lean_inc_ref(v_andEqs_2972_);
lean_inc_ref(v_eq_2971_);
v___x_3227_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2983_, v_eq_2971_, v_andEqs_2972_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_);
if (lean_obj_tag(v___x_3227_) == 0)
{
lean_object* v_a_3228_; 
v_a_3228_ = lean_ctor_get(v___x_3227_, 0);
lean_inc(v_a_3228_);
lean_dec_ref_known(v___x_3227_, 1);
v___y_3185_ = v___x_3224_;
v___y_3186_ = v___x_3226_;
v_rev_3187_ = v_a_3228_;
v___y_3188_ = v___y_3219_;
v___y_3189_ = v___y_3220_;
v___y_3190_ = v___y_3221_;
v___y_3191_ = v___y_3222_;
goto v___jp_3184_;
}
else
{
lean_object* v_a_3229_; lean_object* v___x_3231_; uint8_t v_isShared_3232_; uint8_t v_isSharedCheck_3236_; 
lean_dec_ref(v___x_3226_);
lean_dec(v_a_3183_);
lean_dec(v_name_2990_);
lean_del_object(v___x_2986_);
lean_dec(v_levelParams_2984_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
v_a_3229_ = lean_ctor_get(v___x_3227_, 0);
v_isSharedCheck_3236_ = !lean_is_exclusive(v___x_3227_);
if (v_isSharedCheck_3236_ == 0)
{
v___x_3231_ = v___x_3227_;
v_isShared_3232_ = v_isSharedCheck_3236_;
goto v_resetjp_3230_;
}
else
{
lean_inc(v_a_3229_);
lean_dec(v___x_3227_);
v___x_3231_ = lean_box(0);
v_isShared_3232_ = v_isSharedCheck_3236_;
goto v_resetjp_3230_;
}
v_resetjp_3230_:
{
lean_object* v___x_3234_; 
if (v_isShared_3232_ == 0)
{
v___x_3234_ = v___x_3231_;
goto v_reusejp_3233_;
}
else
{
lean_object* v_reuseFailAlloc_3235_; 
v_reuseFailAlloc_3235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3235_, 0, v_a_3229_);
v___x_3234_ = v_reuseFailAlloc_3235_;
goto v_reusejp_3233_;
}
v_reusejp_3233_:
{
return v___x_3234_;
}
}
}
}
else
{
lean_object* v___x_3237_; 
lean_dec(v_name_2983_);
lean_inc_ref(v_andEqs_2972_);
v___x_3237_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2970_, v_andEqs_2972_, v_numFields_2982_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_);
if (lean_obj_tag(v___x_3237_) == 0)
{
lean_object* v_a_3238_; 
v_a_3238_ = lean_ctor_get(v___x_3237_, 0);
lean_inc(v_a_3238_);
lean_dec_ref_known(v___x_3237_, 1);
v___y_3185_ = v___x_3224_;
v___y_3186_ = v___x_3226_;
v_rev_3187_ = v_a_3238_;
v___y_3188_ = v___y_3219_;
v___y_3189_ = v___y_3220_;
v___y_3190_ = v___y_3221_;
v___y_3191_ = v___y_3222_;
goto v___jp_3184_;
}
else
{
lean_object* v_a_3239_; lean_object* v___x_3241_; uint8_t v_isShared_3242_; uint8_t v_isSharedCheck_3246_; 
lean_dec_ref(v___x_3226_);
lean_dec(v_a_3183_);
lean_dec(v_name_2990_);
lean_del_object(v___x_2986_);
lean_dec(v_levelParams_2984_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
v_a_3239_ = lean_ctor_get(v___x_3237_, 0);
v_isSharedCheck_3246_ = !lean_is_exclusive(v___x_3237_);
if (v_isSharedCheck_3246_ == 0)
{
v___x_3241_ = v___x_3237_;
v_isShared_3242_ = v_isSharedCheck_3246_;
goto v_resetjp_3240_;
}
else
{
lean_inc(v_a_3239_);
lean_dec(v___x_3237_);
v___x_3241_ = lean_box(0);
v_isShared_3242_ = v_isSharedCheck_3246_;
goto v_resetjp_3240_;
}
v_resetjp_3240_:
{
lean_object* v___x_3244_; 
if (v_isShared_3242_ == 0)
{
v___x_3244_ = v___x_3241_;
goto v_reusejp_3243_;
}
else
{
lean_object* v_reuseFailAlloc_3245_; 
v_reuseFailAlloc_3245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3245_, 0, v_a_3239_);
v___x_3244_ = v_reuseFailAlloc_3245_;
goto v_reusejp_3243_;
}
v_reusejp_3243_:
{
return v___x_3244_;
}
}
}
}
}
}
else
{
lean_object* v_a_3251_; lean_object* v___x_3253_; uint8_t v_isShared_3254_; uint8_t v_isSharedCheck_3258_; 
lean_dec(v_name_2990_);
lean_del_object(v___x_2986_);
lean_dec(v_levelParams_2984_);
lean_dec(v_name_2983_);
lean_dec(v_numFields_2982_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
lean_dec_ref(v_ctor_2970_);
v_a_3251_ = lean_ctor_get(v___x_3182_, 0);
v_isSharedCheck_3258_ = !lean_is_exclusive(v___x_3182_);
if (v_isSharedCheck_3258_ == 0)
{
v___x_3253_ = v___x_3182_;
v_isShared_3254_ = v_isSharedCheck_3258_;
goto v_resetjp_3252_;
}
else
{
lean_inc(v_a_3251_);
lean_dec(v___x_3182_);
v___x_3253_ = lean_box(0);
v_isShared_3254_ = v_isSharedCheck_3258_;
goto v_resetjp_3252_;
}
v_resetjp_3252_:
{
lean_object* v___x_3256_; 
if (v_isShared_3254_ == 0)
{
v___x_3256_ = v___x_3253_;
goto v_reusejp_3255_;
}
else
{
lean_object* v_reuseFailAlloc_3257_; 
v_reuseFailAlloc_3257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3257_, 0, v_a_3251_);
v___x_3256_ = v_reuseFailAlloc_3257_;
goto v_reusejp_3255_;
}
v_reusejp_3255_:
{
return v___x_3256_;
}
}
}
}
else
{
lean_object* v_a_3259_; lean_object* v___x_3261_; uint8_t v_isShared_3262_; uint8_t v_isSharedCheck_3266_; 
lean_dec(v_name_2990_);
lean_del_object(v___x_2986_);
lean_dec(v_levelParams_2984_);
lean_dec(v_name_2983_);
lean_dec(v_numFields_2982_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
lean_dec_ref(v_ctor_2970_);
v_a_3259_ = lean_ctor_get(v___x_3179_, 0);
v_isSharedCheck_3266_ = !lean_is_exclusive(v___x_3179_);
if (v_isSharedCheck_3266_ == 0)
{
v___x_3261_ = v___x_3179_;
v_isShared_3262_ = v_isSharedCheck_3266_;
goto v_resetjp_3260_;
}
else
{
lean_inc(v_a_3259_);
lean_dec(v___x_3179_);
v___x_3261_ = lean_box(0);
v_isShared_3262_ = v_isSharedCheck_3266_;
goto v_resetjp_3260_;
}
v_resetjp_3260_:
{
lean_object* v___x_3264_; 
if (v_isShared_3262_ == 0)
{
v___x_3264_ = v___x_3261_;
goto v_reusejp_3263_;
}
else
{
lean_object* v_reuseFailAlloc_3265_; 
v_reuseFailAlloc_3265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3265_, 0, v_a_3259_);
v___x_3264_ = v_reuseFailAlloc_3265_;
goto v_reusejp_3263_;
}
v_reusejp_3263_:
{
return v___x_3264_;
}
}
}
}
else
{
lean_del_object(v___x_2986_);
goto v___jp_3135_;
}
}
else
{
lean_del_object(v___x_2986_);
goto v___jp_3135_;
}
v___jp_3072_:
{
lean_object* v___x_3076_; double v___x_3077_; double v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; 
v___x_3076_ = lean_io_get_num_heartbeats();
v___x_3077_ = lean_float_of_nat(v___y_3073_);
lean_dec(v___y_3073_);
v___x_3078_ = lean_float_of_nat(v___x_3076_);
lean_dec(v___x_3076_);
v___x_3079_ = lean_box_float(v___x_3077_);
v___x_3080_ = lean_box_float(v___x_3078_);
v___x_3081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3081_, 0, v___x_3079_);
lean_ctor_set(v___x_3081_, 1, v___x_3080_);
v___x_3082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3082_, 0, v_a_3075_);
lean_ctor_set(v___x_3082_, 1, v___x_3081_);
v___x_3083_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_3068_, v_hasTrace_2989_, v___x_3069_, v_options_2981_, v___x_3071_, v___y_3074_, v___f_3067_, v___x_3082_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
return v___x_3083_;
}
v___jp_3084_:
{
lean_object* v___x_3088_; 
v___x_3088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3088_, 0, v_a_3087_);
v___y_3073_ = v___y_3085_;
v___y_3074_ = v___y_3086_;
v_a_3075_ = v___x_3088_;
goto v___jp_3072_;
}
v___jp_3089_:
{
if (lean_obj_tag(v___y_3092_) == 0)
{
lean_object* v_a_3093_; lean_object* v___x_3095_; uint8_t v_isShared_3096_; uint8_t v_isSharedCheck_3100_; 
v_a_3093_ = lean_ctor_get(v___y_3092_, 0);
v_isSharedCheck_3100_ = !lean_is_exclusive(v___y_3092_);
if (v_isSharedCheck_3100_ == 0)
{
v___x_3095_ = v___y_3092_;
v_isShared_3096_ = v_isSharedCheck_3100_;
goto v_resetjp_3094_;
}
else
{
lean_inc(v_a_3093_);
lean_dec(v___y_3092_);
v___x_3095_ = lean_box(0);
v_isShared_3096_ = v_isSharedCheck_3100_;
goto v_resetjp_3094_;
}
v_resetjp_3094_:
{
lean_object* v___x_3098_; 
if (v_isShared_3096_ == 0)
{
lean_ctor_set_tag(v___x_3095_, 1);
v___x_3098_ = v___x_3095_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3099_; 
v_reuseFailAlloc_3099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3099_, 0, v_a_3093_);
v___x_3098_ = v_reuseFailAlloc_3099_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
v___y_3073_ = v___y_3090_;
v___y_3074_ = v___y_3091_;
v_a_3075_ = v___x_3098_;
goto v___jp_3072_;
}
}
}
else
{
lean_object* v_a_3101_; 
v_a_3101_ = lean_ctor_get(v___y_3092_, 0);
lean_inc(v_a_3101_);
lean_dec_ref_known(v___y_3092_, 1);
v___y_3085_ = v___y_3090_;
v___y_3086_ = v___y_3091_;
v_a_3087_ = v_a_3101_;
goto v___jp_3084_;
}
}
v___jp_3102_:
{
lean_object* v___x_3106_; double v___x_3107_; double v___x_3108_; double v___x_3109_; double v___x_3110_; double v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; 
v___x_3106_ = lean_io_mono_nanos_now();
v___x_3107_ = lean_float_of_nat(v___y_3103_);
lean_dec(v___y_3103_);
v___x_3108_ = lean_float_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4);
v___x_3109_ = lean_float_div(v___x_3107_, v___x_3108_);
v___x_3110_ = lean_float_of_nat(v___x_3106_);
lean_dec(v___x_3106_);
v___x_3111_ = lean_float_div(v___x_3110_, v___x_3108_);
v___x_3112_ = lean_box_float(v___x_3109_);
v___x_3113_ = lean_box_float(v___x_3111_);
v___x_3114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3114_, 0, v___x_3112_);
lean_ctor_set(v___x_3114_, 1, v___x_3113_);
v___x_3115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3115_, 0, v_a_3105_);
lean_ctor_set(v___x_3115_, 1, v___x_3114_);
v___x_3116_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_3068_, v_hasTrace_2989_, v___x_3069_, v_options_2981_, v___x_3071_, v___y_3104_, v___f_3067_, v___x_3115_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
return v___x_3116_;
}
v___jp_3117_:
{
lean_object* v___x_3121_; 
v___x_3121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3121_, 0, v_a_3120_);
v___y_3103_ = v___y_3118_;
v___y_3104_ = v___y_3119_;
v_a_3105_ = v___x_3121_;
goto v___jp_3102_;
}
v___jp_3122_:
{
if (lean_obj_tag(v___y_3125_) == 0)
{
lean_object* v_a_3126_; lean_object* v___x_3128_; uint8_t v_isShared_3129_; uint8_t v_isSharedCheck_3133_; 
v_a_3126_ = lean_ctor_get(v___y_3125_, 0);
v_isSharedCheck_3133_ = !lean_is_exclusive(v___y_3125_);
if (v_isSharedCheck_3133_ == 0)
{
v___x_3128_ = v___y_3125_;
v_isShared_3129_ = v_isSharedCheck_3133_;
goto v_resetjp_3127_;
}
else
{
lean_inc(v_a_3126_);
lean_dec(v___y_3125_);
v___x_3128_ = lean_box(0);
v_isShared_3129_ = v_isSharedCheck_3133_;
goto v_resetjp_3127_;
}
v_resetjp_3127_:
{
lean_object* v___x_3131_; 
if (v_isShared_3129_ == 0)
{
lean_ctor_set_tag(v___x_3128_, 1);
v___x_3131_ = v___x_3128_;
goto v_reusejp_3130_;
}
else
{
lean_object* v_reuseFailAlloc_3132_; 
v_reuseFailAlloc_3132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3132_, 0, v_a_3126_);
v___x_3131_ = v_reuseFailAlloc_3132_;
goto v_reusejp_3130_;
}
v_reusejp_3130_:
{
v___y_3103_ = v___y_3123_;
v___y_3104_ = v___y_3124_;
v_a_3105_ = v___x_3131_;
goto v___jp_3102_;
}
}
}
else
{
lean_object* v_a_3134_; 
v_a_3134_ = lean_ctor_get(v___y_3125_, 0);
lean_inc(v_a_3134_);
lean_dec_ref_known(v___y_3125_, 1);
v___y_3118_ = v___y_3123_;
v___y_3119_ = v___y_3124_;
v_a_3120_ = v_a_3134_;
goto v___jp_3117_;
}
}
v___jp_3135_:
{
lean_object* v___x_3136_; lean_object* v_a_3137_; lean_object* v___x_3138_; uint8_t v___x_3139_; 
v___x_3136_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v_a_2977_);
v_a_3137_ = lean_ctor_get(v___x_3136_, 0);
lean_inc(v_a_3137_);
lean_dec_ref(v___x_3136_);
v___x_3138_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3139_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_2981_, v___x_3138_);
if (v___x_3139_ == 0)
{
lean_object* v___x_3140_; lean_object* v___x_3141_; 
v___x_3140_ = lean_io_mono_nanos_now();
lean_inc_ref(v_andEqs_2972_);
lean_inc_ref(v_eq_2971_);
v___x_3141_ = l_Lean_Meta_mkEq(v_eq_2971_, v_andEqs_2972_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_3141_) == 0)
{
lean_object* v_a_3142_; uint8_t v___x_3143_; lean_object* v___x_3144_; 
v_a_3142_ = lean_ctor_get(v___x_3141_, 0);
lean_inc(v_a_3142_);
lean_dec_ref_known(v___x_3141_, 1);
v___x_3143_ = 1;
v___x_3144_ = l_Lean_Meta_mkForallFVars(v_xs_2969_, v_a_3142_, v___x_3139_, v_hasTrace_2989_, v_hasTrace_2989_, v___x_3143_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_3144_) == 0)
{
if (v___x_3071_ == 0)
{
lean_object* v_a_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; 
v_a_3145_ = lean_ctor_get(v___x_3144_, 0);
lean_inc(v_a_3145_);
lean_dec_ref_known(v___x_3144_, 1);
v___x_3146_ = lean_box(0);
v___x_3147_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(v_name_2983_, v_levelParams_2984_, v_xs_2969_, v_eq_2971_, v_andEqs_2972_, v___x_3139_, v_hasTrace_2989_, v___x_3143_, v_name_2990_, v_a_3145_, v_useCongr_2973_, v_ctor_2970_, v_numFields_2982_, v___x_3146_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
v___y_3123_ = v___x_3140_;
v___y_3124_ = v_a_3137_;
v___y_3125_ = v___x_3147_;
goto v___jp_3122_;
}
else
{
lean_object* v_a_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; 
v_a_3148_ = lean_ctor_get(v___x_3144_, 0);
lean_inc_n(v_a_3148_, 2);
lean_dec_ref_known(v___x_3144_, 1);
v___x_3149_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
v___x_3150_ = l_Lean_MessageData_ofExpr(v_a_3148_);
v___x_3151_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3151_, 0, v___x_3149_);
lean_ctor_set(v___x_3151_, 1, v___x_3150_);
v___x_3152_ = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_3068_, v___x_3151_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_3152_) == 0)
{
lean_object* v_a_3153_; lean_object* v___x_3154_; 
v_a_3153_ = lean_ctor_get(v___x_3152_, 0);
lean_inc(v_a_3153_);
lean_dec_ref_known(v___x_3152_, 1);
v___x_3154_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(v_name_2983_, v_levelParams_2984_, v_xs_2969_, v_eq_2971_, v_andEqs_2972_, v___x_3139_, v_hasTrace_2989_, v___x_3143_, v_name_2990_, v_a_3148_, v_useCongr_2973_, v_ctor_2970_, v_numFields_2982_, v_a_3153_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
v___y_3123_ = v___x_3140_;
v___y_3124_ = v_a_3137_;
v___y_3125_ = v___x_3154_;
goto v___jp_3122_;
}
else
{
lean_object* v_a_3155_; 
lean_dec(v_a_3148_);
lean_dec(v_name_2990_);
lean_dec(v_levelParams_2984_);
lean_dec(v_name_2983_);
lean_dec(v_numFields_2982_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
lean_dec_ref(v_ctor_2970_);
v_a_3155_ = lean_ctor_get(v___x_3152_, 0);
lean_inc(v_a_3155_);
lean_dec_ref_known(v___x_3152_, 1);
v___y_3118_ = v___x_3140_;
v___y_3119_ = v_a_3137_;
v_a_3120_ = v_a_3155_;
goto v___jp_3117_;
}
}
}
else
{
lean_object* v_a_3156_; 
lean_dec(v_name_2990_);
lean_dec(v_levelParams_2984_);
lean_dec(v_name_2983_);
lean_dec(v_numFields_2982_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
lean_dec_ref(v_ctor_2970_);
v_a_3156_ = lean_ctor_get(v___x_3144_, 0);
lean_inc(v_a_3156_);
lean_dec_ref_known(v___x_3144_, 1);
v___y_3118_ = v___x_3140_;
v___y_3119_ = v_a_3137_;
v_a_3120_ = v_a_3156_;
goto v___jp_3117_;
}
}
else
{
lean_object* v_a_3157_; 
lean_dec(v_name_2990_);
lean_dec(v_levelParams_2984_);
lean_dec(v_name_2983_);
lean_dec(v_numFields_2982_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
lean_dec_ref(v_ctor_2970_);
v_a_3157_ = lean_ctor_get(v___x_3141_, 0);
lean_inc(v_a_3157_);
lean_dec_ref_known(v___x_3141_, 1);
v___y_3118_ = v___x_3140_;
v___y_3119_ = v_a_3137_;
v_a_3120_ = v_a_3157_;
goto v___jp_3117_;
}
}
else
{
lean_object* v___x_3158_; lean_object* v___x_3159_; 
v___x_3158_ = lean_io_get_num_heartbeats();
lean_inc_ref(v_andEqs_2972_);
lean_inc_ref(v_eq_2971_);
v___x_3159_ = l_Lean_Meta_mkEq(v_eq_2971_, v_andEqs_2972_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_3159_) == 0)
{
lean_object* v_a_3160_; uint8_t v___x_3161_; uint8_t v___x_3162_; lean_object* v___x_3163_; 
v_a_3160_ = lean_ctor_get(v___x_3159_, 0);
lean_inc(v_a_3160_);
lean_dec_ref_known(v___x_3159_, 1);
v___x_3161_ = 0;
v___x_3162_ = 1;
v___x_3163_ = l_Lean_Meta_mkForallFVars(v_xs_2969_, v_a_3160_, v___x_3161_, v___x_3139_, v___x_3139_, v___x_3162_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_3163_) == 0)
{
if (v___x_3071_ == 0)
{
lean_object* v_a_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
v_a_3164_ = lean_ctor_get(v___x_3163_, 0);
lean_inc(v_a_3164_);
lean_dec_ref_known(v___x_3163_, 1);
v___x_3165_ = lean_box(0);
v___x_3166_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(v_name_2983_, v_levelParams_2984_, v_xs_2969_, v_eq_2971_, v_andEqs_2972_, v___x_3161_, v___x_3139_, v___x_3162_, v_name_2990_, v_a_3164_, v_useCongr_2973_, v_ctor_2970_, v_numFields_2982_, v___x_3165_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
v___y_3090_ = v___x_3158_;
v___y_3091_ = v_a_3137_;
v___y_3092_ = v___x_3166_;
goto v___jp_3089_;
}
else
{
lean_object* v_a_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; 
v_a_3167_ = lean_ctor_get(v___x_3163_, 0);
lean_inc_n(v_a_3167_, 2);
lean_dec_ref_known(v___x_3163_, 1);
v___x_3168_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
v___x_3169_ = l_Lean_MessageData_ofExpr(v_a_3167_);
v___x_3170_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3170_, 0, v___x_3168_);
lean_ctor_set(v___x_3170_, 1, v___x_3169_);
v___x_3171_ = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_3068_, v___x_3170_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
if (lean_obj_tag(v___x_3171_) == 0)
{
lean_object* v_a_3172_; lean_object* v___x_3173_; 
v_a_3172_ = lean_ctor_get(v___x_3171_, 0);
lean_inc(v_a_3172_);
lean_dec_ref_known(v___x_3171_, 1);
v___x_3173_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(v_name_2983_, v_levelParams_2984_, v_xs_2969_, v_eq_2971_, v_andEqs_2972_, v___x_3161_, v___x_3139_, v___x_3162_, v_name_2990_, v_a_3167_, v_useCongr_2973_, v_ctor_2970_, v_numFields_2982_, v_a_3172_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_);
v___y_3090_ = v___x_3158_;
v___y_3091_ = v_a_3137_;
v___y_3092_ = v___x_3173_;
goto v___jp_3089_;
}
else
{
lean_object* v_a_3174_; 
lean_dec(v_a_3167_);
lean_dec(v_name_2990_);
lean_dec(v_levelParams_2984_);
lean_dec(v_name_2983_);
lean_dec(v_numFields_2982_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
lean_dec_ref(v_ctor_2970_);
v_a_3174_ = lean_ctor_get(v___x_3171_, 0);
lean_inc(v_a_3174_);
lean_dec_ref_known(v___x_3171_, 1);
v___y_3085_ = v___x_3158_;
v___y_3086_ = v_a_3137_;
v_a_3087_ = v_a_3174_;
goto v___jp_3084_;
}
}
}
else
{
lean_object* v_a_3175_; 
lean_dec(v_name_2990_);
lean_dec(v_levelParams_2984_);
lean_dec(v_name_2983_);
lean_dec(v_numFields_2982_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
lean_dec_ref(v_ctor_2970_);
v_a_3175_ = lean_ctor_get(v___x_3163_, 0);
lean_inc(v_a_3175_);
lean_dec_ref_known(v___x_3163_, 1);
v___y_3085_ = v___x_3158_;
v___y_3086_ = v_a_3137_;
v_a_3087_ = v_a_3175_;
goto v___jp_3084_;
}
}
else
{
lean_object* v_a_3176_; 
lean_dec(v_name_2990_);
lean_dec(v_levelParams_2984_);
lean_dec(v_name_2983_);
lean_dec(v_numFields_2982_);
lean_dec_ref(v_andEqs_2972_);
lean_dec_ref(v_eq_2971_);
lean_dec_ref(v_ctor_2970_);
v_a_3176_ = lean_ctor_get(v___x_3159_, 0);
lean_inc(v_a_3176_);
lean_dec_ref_known(v___x_3159_, 1);
v___y_3085_ = v___x_3158_;
v___y_3086_ = v_a_3137_;
v_a_3087_ = v_a_3176_;
goto v___jp_3084_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___boxed(lean_object* v_ctorVal_3269_, lean_object* v_xs_3270_, lean_object* v_ctor_3271_, lean_object* v_eq_3272_, lean_object* v_andEqs_3273_, lean_object* v_useCongr_3274_, lean_object* v_a_3275_, lean_object* v_a_3276_, lean_object* v_a_3277_, lean_object* v_a_3278_, lean_object* v_a_3279_){
_start:
{
uint8_t v_useCongr_boxed_3280_; lean_object* v_res_3281_; 
v_useCongr_boxed_3280_ = lean_unbox(v_useCongr_3274_);
v_res_3281_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(v_ctorVal_3269_, v_xs_3270_, v_ctor_3271_, v_eq_3272_, v_andEqs_3273_, v_useCongr_boxed_3280_, v_a_3275_, v_a_3276_, v_a_3277_, v_a_3278_);
lean_dec(v_a_3278_);
lean_dec_ref(v_a_3277_);
lean_dec(v_a_3276_);
lean_dec_ref(v_a_3275_);
lean_dec_ref(v_xs_3270_);
return v_res_3281_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0___boxed(lean_object** _args){
lean_object* v_i_3282_ = _args[0];
lean_object* v_body_3283_ = _args[1];
lean_object* v_args2_3284_ = _args[2];
lean_object* v_args2New_3285_ = _args[3];
lean_object* v_nondep_3286_ = _args[4];
lean_object* v_ctorVal_3287_ = _args[5];
lean_object* v_us_3288_ = _args[6];
lean_object* v_params_3289_ = _args[7];
lean_object* v_args1_3290_ = _args[8];
lean_object* v_resultType_3291_ = _args[9];
lean_object* v___x_3292_ = _args[10];
lean_object* v_type_3293_ = _args[11];
lean_object* v_arg2_3294_ = _args[12];
lean_object* v___y_3295_ = _args[13];
lean_object* v___y_3296_ = _args[14];
lean_object* v___y_3297_ = _args[15];
lean_object* v___y_3298_ = _args[16];
lean_object* v___y_3299_ = _args[17];
_start:
{
uint8_t v_nondep_boxed_3300_; uint8_t v___x_1155__boxed_3301_; lean_object* v_res_3302_; 
v_nondep_boxed_3300_ = lean_unbox(v_nondep_3286_);
v___x_1155__boxed_3301_ = lean_unbox(v___x_3292_);
v_res_3302_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0(v_i_3282_, v_body_3283_, v_args2_3284_, v_args2New_3285_, v_nondep_boxed_3300_, v_ctorVal_3287_, v_us_3288_, v_params_3289_, v_args1_3290_, v_resultType_3291_, v___x_1155__boxed_3301_, v_type_3293_, v_arg2_3294_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_);
lean_dec(v___y_3298_);
lean_dec_ref(v___y_3297_);
lean_dec(v___y_3296_);
lean_dec_ref(v___y_3295_);
lean_dec_ref(v_type_3293_);
lean_dec_ref(v_body_3283_);
lean_dec(v_i_3282_);
return v_res_3302_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1(void){
_start:
{
lean_object* v___x_3304_; lean_object* v___x_3305_; 
v___x_3304_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__0));
v___x_3305_ = l_Lean_stringToMessageData(v___x_3304_);
return v___x_3305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(lean_object* v_ctorVal_3306_, lean_object* v_us_3307_, lean_object* v_params_3308_, lean_object* v_args1_3309_, lean_object* v_resultType_3310_, lean_object* v_i_3311_, lean_object* v_type_3312_, lean_object* v_args2_3313_, lean_object* v_args2New_3314_, uint8_t v_nondep_3315_, lean_object* v_a_3316_, lean_object* v_a_3317_, lean_object* v_a_3318_, lean_object* v_a_3319_){
_start:
{
lean_object* v___x_3321_; uint8_t v___x_3322_; 
v___x_3321_ = lean_array_get_size(v_args1_3309_);
v___x_3322_ = lean_nat_dec_lt(v_i_3311_, v___x_3321_);
if (v___x_3322_ == 0)
{
uint8_t v___x_3323_; lean_object* v___x_3324_; 
lean_dec_ref(v_type_3312_);
lean_dec(v_i_3311_);
lean_dec_ref(v_resultType_3310_);
v___x_3323_ = 1;
lean_inc_ref(v_args2_3313_);
v___x_3324_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v_args1_3309_, v_args2_3313_, v___x_3323_, v_a_3316_, v_a_3317_, v_a_3318_, v_a_3319_);
if (lean_obj_tag(v___x_3324_) == 0)
{
lean_object* v_a_3325_; lean_object* v___x_3327_; uint8_t v_isShared_3328_; uint8_t v_isSharedCheck_3359_; 
v_a_3325_ = lean_ctor_get(v___x_3324_, 0);
v_isSharedCheck_3359_ = !lean_is_exclusive(v___x_3324_);
if (v_isSharedCheck_3359_ == 0)
{
v___x_3327_ = v___x_3324_;
v_isShared_3328_ = v_isSharedCheck_3359_;
goto v_resetjp_3326_;
}
else
{
lean_inc(v_a_3325_);
lean_dec(v___x_3324_);
v___x_3327_ = lean_box(0);
v_isShared_3328_ = v_isSharedCheck_3359_;
goto v_resetjp_3326_;
}
v_resetjp_3326_:
{
lean_object* v___x_3329_; 
lean_inc(v_a_3325_);
v___x_3329_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f(v_a_3325_);
if (lean_obj_tag(v___x_3329_) == 1)
{
lean_object* v_toConstantVal_3330_; lean_object* v_val_3331_; lean_object* v_numFields_3332_; lean_object* v_name_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; 
lean_del_object(v___x_3327_);
v_toConstantVal_3330_ = lean_ctor_get(v_ctorVal_3306_, 0);
v_val_3331_ = lean_ctor_get(v___x_3329_, 0);
lean_inc(v_val_3331_);
lean_dec_ref_known(v___x_3329_, 1);
v_numFields_3332_ = lean_ctor_get(v_ctorVal_3306_, 4);
v_name_3333_ = lean_ctor_get(v_toConstantVal_3330_, 0);
lean_inc(v_name_3333_);
v___x_3334_ = l_Lean_mkConst(v_name_3333_, v_us_3307_);
v___x_3335_ = l_Lean_mkAppN(v___x_3334_, v_params_3308_);
lean_inc_ref_n(v___x_3335_, 2);
v___x_3336_ = l_Lean_mkAppN(v___x_3335_, v_args1_3309_);
v___x_3337_ = l_Lean_mkAppN(v___x_3335_, v_args2_3313_);
lean_dec_ref(v_args2_3313_);
v___x_3338_ = l_Lean_Meta_mkEq(v___x_3336_, v___x_3337_, v_a_3316_, v_a_3317_, v_a_3318_, v_a_3319_);
if (lean_obj_tag(v___x_3338_) == 0)
{
lean_object* v_a_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; 
v_a_3339_ = lean_ctor_get(v___x_3338_, 0);
lean_inc_n(v_a_3339_, 2);
lean_dec_ref_known(v___x_3338_, 1);
v___x_3340_ = l_Array_append___redArg(v_params_3308_, v_args1_3309_);
lean_dec_ref(v_args1_3309_);
v___x_3341_ = l_Array_append___redArg(v___x_3340_, v_args2New_3314_);
lean_dec_ref(v_args2New_3314_);
lean_inc(v_val_3331_);
lean_inc_ref(v___x_3341_);
lean_inc_ref(v_ctorVal_3306_);
v___x_3342_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem(v_ctorVal_3306_, v___x_3341_, v_a_3339_, v_val_3331_, v_a_3316_, v_a_3317_, v_a_3318_, v_a_3319_);
if (lean_obj_tag(v___x_3342_) == 0)
{
lean_dec_ref_known(v___x_3342_, 1);
if (v_nondep_3315_ == 0)
{
lean_object* v___x_3343_; 
lean_dec(v_a_3325_);
v___x_3343_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(v_ctorVal_3306_, v___x_3341_, v___x_3335_, v_a_3339_, v_val_3331_, v___x_3322_, v_a_3316_, v_a_3317_, v_a_3318_, v_a_3319_);
lean_dec_ref(v___x_3341_);
return v___x_3343_;
}
else
{
lean_object* v___x_3344_; uint8_t v___x_3345_; lean_object* v___x_3346_; 
v___x_3344_ = lean_array_get_size(v_a_3325_);
lean_dec(v_a_3325_);
v___x_3345_ = lean_nat_dec_eq(v___x_3344_, v_numFields_3332_);
v___x_3346_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(v_ctorVal_3306_, v___x_3341_, v___x_3335_, v_a_3339_, v_val_3331_, v___x_3345_, v_a_3316_, v_a_3317_, v_a_3318_, v_a_3319_);
lean_dec_ref(v___x_3341_);
return v___x_3346_;
}
}
else
{
lean_dec_ref(v___x_3341_);
lean_dec(v_a_3339_);
lean_dec_ref(v___x_3335_);
lean_dec(v_val_3331_);
lean_dec(v_a_3325_);
lean_dec_ref(v_ctorVal_3306_);
return v___x_3342_;
}
}
else
{
lean_object* v_a_3347_; lean_object* v___x_3349_; uint8_t v_isShared_3350_; uint8_t v_isSharedCheck_3354_; 
lean_dec_ref(v___x_3335_);
lean_dec(v_val_3331_);
lean_dec(v_a_3325_);
lean_dec_ref(v_args2New_3314_);
lean_dec_ref(v_args1_3309_);
lean_dec_ref(v_params_3308_);
lean_dec_ref(v_ctorVal_3306_);
v_a_3347_ = lean_ctor_get(v___x_3338_, 0);
v_isSharedCheck_3354_ = !lean_is_exclusive(v___x_3338_);
if (v_isSharedCheck_3354_ == 0)
{
v___x_3349_ = v___x_3338_;
v_isShared_3350_ = v_isSharedCheck_3354_;
goto v_resetjp_3348_;
}
else
{
lean_inc(v_a_3347_);
lean_dec(v___x_3338_);
v___x_3349_ = lean_box(0);
v_isShared_3350_ = v_isSharedCheck_3354_;
goto v_resetjp_3348_;
}
v_resetjp_3348_:
{
lean_object* v___x_3352_; 
if (v_isShared_3350_ == 0)
{
v___x_3352_ = v___x_3349_;
goto v_reusejp_3351_;
}
else
{
lean_object* v_reuseFailAlloc_3353_; 
v_reuseFailAlloc_3353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3353_, 0, v_a_3347_);
v___x_3352_ = v_reuseFailAlloc_3353_;
goto v_reusejp_3351_;
}
v_reusejp_3351_:
{
return v___x_3352_;
}
}
}
}
else
{
lean_object* v___x_3355_; lean_object* v___x_3357_; 
lean_dec(v___x_3329_);
lean_dec(v_a_3325_);
lean_dec_ref(v_args2New_3314_);
lean_dec_ref(v_args2_3313_);
lean_dec_ref(v_args1_3309_);
lean_dec_ref(v_params_3308_);
lean_dec(v_us_3307_);
lean_dec_ref(v_ctorVal_3306_);
v___x_3355_ = lean_box(0);
if (v_isShared_3328_ == 0)
{
lean_ctor_set(v___x_3327_, 0, v___x_3355_);
v___x_3357_ = v___x_3327_;
goto v_reusejp_3356_;
}
else
{
lean_object* v_reuseFailAlloc_3358_; 
v_reuseFailAlloc_3358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3358_, 0, v___x_3355_);
v___x_3357_ = v_reuseFailAlloc_3358_;
goto v_reusejp_3356_;
}
v_reusejp_3356_:
{
return v___x_3357_;
}
}
}
}
else
{
lean_object* v_a_3360_; lean_object* v___x_3362_; uint8_t v_isShared_3363_; uint8_t v_isSharedCheck_3367_; 
lean_dec_ref(v_args2New_3314_);
lean_dec_ref(v_args2_3313_);
lean_dec_ref(v_args1_3309_);
lean_dec_ref(v_params_3308_);
lean_dec(v_us_3307_);
lean_dec_ref(v_ctorVal_3306_);
v_a_3360_ = lean_ctor_get(v___x_3324_, 0);
v_isSharedCheck_3367_ = !lean_is_exclusive(v___x_3324_);
if (v_isSharedCheck_3367_ == 0)
{
v___x_3362_ = v___x_3324_;
v_isShared_3363_ = v_isSharedCheck_3367_;
goto v_resetjp_3361_;
}
else
{
lean_inc(v_a_3360_);
lean_dec(v___x_3324_);
v___x_3362_ = lean_box(0);
v_isShared_3363_ = v_isSharedCheck_3367_;
goto v_resetjp_3361_;
}
v_resetjp_3361_:
{
lean_object* v___x_3365_; 
if (v_isShared_3363_ == 0)
{
v___x_3365_ = v___x_3362_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v_a_3360_);
v___x_3365_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
return v___x_3365_;
}
}
}
}
else
{
lean_object* v___x_3368_; 
lean_inc_ref(v_type_3312_);
v___x_3368_ = lean_whnf(v_type_3312_, v_a_3316_, v_a_3317_, v_a_3318_, v_a_3319_);
if (lean_obj_tag(v___x_3368_) == 0)
{
lean_object* v_a_3369_; 
v_a_3369_ = lean_ctor_get(v___x_3368_, 0);
lean_inc(v_a_3369_);
lean_dec_ref_known(v___x_3368_, 1);
if (lean_obj_tag(v_a_3369_) == 7)
{
lean_object* v_binderName_3370_; lean_object* v_binderType_3371_; lean_object* v_body_3372_; lean_object* v_lctx_3373_; lean_object* v___x_3374_; uint8_t v___x_3375_; 
v_binderName_3370_ = lean_ctor_get(v_a_3369_, 0);
lean_inc(v_binderName_3370_);
v_binderType_3371_ = lean_ctor_get(v_a_3369_, 1);
lean_inc_ref(v_binderType_3371_);
v_body_3372_ = lean_ctor_get(v_a_3369_, 2);
lean_inc_ref(v_body_3372_);
lean_dec_ref_known(v_a_3369_, 3);
v_lctx_3373_ = lean_ctor_get(v_a_3316_, 2);
v___x_3374_ = lean_array_fget_borrowed(v_args1_3309_, v_i_3311_);
lean_inc(v___x_3374_);
lean_inc_ref(v_lctx_3373_);
v___x_3375_ = l_Lean_Meta_occursOrInType(v_lctx_3373_, v___x_3374_, v_resultType_3310_);
if (v___x_3375_ == 0)
{
lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___f_3378_; lean_object* v___x_3379_; 
v___x_3376_ = lean_box(v_nondep_3315_);
v___x_3377_ = lean_box(v___x_3375_);
v___f_3378_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0___boxed), 18, 12);
lean_closure_set(v___f_3378_, 0, v_i_3311_);
lean_closure_set(v___f_3378_, 1, v_body_3372_);
lean_closure_set(v___f_3378_, 2, v_args2_3313_);
lean_closure_set(v___f_3378_, 3, v_args2New_3314_);
lean_closure_set(v___f_3378_, 4, v___x_3376_);
lean_closure_set(v___f_3378_, 5, v_ctorVal_3306_);
lean_closure_set(v___f_3378_, 6, v_us_3307_);
lean_closure_set(v___f_3378_, 7, v_params_3308_);
lean_closure_set(v___f_3378_, 8, v_args1_3309_);
lean_closure_set(v___f_3378_, 9, v_resultType_3310_);
lean_closure_set(v___f_3378_, 10, v___x_3377_);
lean_closure_set(v___f_3378_, 11, v_type_3312_);
v___x_3379_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v_binderName_3370_, v_binderType_3371_, v___f_3378_, v_a_3316_, v_a_3317_, v_a_3318_, v_a_3319_);
return v___x_3379_;
}
else
{
lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; uint8_t v___x_3384_; 
lean_dec_ref(v_binderType_3371_);
lean_dec(v_binderName_3370_);
lean_dec_ref(v_type_3312_);
v___x_3380_ = lean_unsigned_to_nat(1u);
v___x_3381_ = lean_nat_add(v_i_3311_, v___x_3380_);
lean_dec(v_i_3311_);
v___x_3382_ = lean_expr_instantiate1(v_body_3372_, v___x_3374_);
lean_dec_ref(v_body_3372_);
lean_inc(v___x_3374_);
v___x_3383_ = lean_array_push(v_args2_3313_, v___x_3374_);
v___x_3384_ = 0;
v_i_3311_ = v___x_3381_;
v_type_3312_ = v___x_3382_;
v_args2_3313_ = v___x_3383_;
v_nondep_3315_ = v___x_3384_;
goto _start;
}
}
else
{
lean_object* v_toConstantVal_3386_; lean_object* v_name_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; 
lean_dec(v_a_3369_);
lean_dec_ref(v_args2New_3314_);
lean_dec_ref(v_args2_3313_);
lean_dec_ref(v_type_3312_);
lean_dec(v_i_3311_);
lean_dec_ref(v_resultType_3310_);
lean_dec_ref(v_args1_3309_);
lean_dec_ref(v_params_3308_);
lean_dec(v_us_3307_);
v_toConstantVal_3386_ = lean_ctor_get(v_ctorVal_3306_, 0);
lean_inc_ref(v_toConstantVal_3386_);
lean_dec_ref(v_ctorVal_3306_);
v_name_3387_ = lean_ctor_get(v_toConstantVal_3386_, 0);
lean_inc(v_name_3387_);
lean_dec_ref(v_toConstantVal_3386_);
v___x_3388_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1);
v___x_3389_ = l_Lean_MessageData_ofName(v_name_3387_);
v___x_3390_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3390_, 0, v___x_3388_);
lean_ctor_set(v___x_3390_, 1, v___x_3389_);
v___x_3391_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_3392_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3392_, 0, v___x_3390_);
lean_ctor_set(v___x_3392_, 1, v___x_3391_);
v___x_3393_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_3392_, v_a_3316_, v_a_3317_, v_a_3318_, v_a_3319_);
return v___x_3393_;
}
}
else
{
lean_object* v_a_3394_; lean_object* v___x_3396_; uint8_t v_isShared_3397_; uint8_t v_isSharedCheck_3401_; 
lean_dec_ref(v_args2New_3314_);
lean_dec_ref(v_args2_3313_);
lean_dec_ref(v_type_3312_);
lean_dec(v_i_3311_);
lean_dec_ref(v_resultType_3310_);
lean_dec_ref(v_args1_3309_);
lean_dec_ref(v_params_3308_);
lean_dec(v_us_3307_);
lean_dec_ref(v_ctorVal_3306_);
v_a_3394_ = lean_ctor_get(v___x_3368_, 0);
v_isSharedCheck_3401_ = !lean_is_exclusive(v___x_3368_);
if (v_isSharedCheck_3401_ == 0)
{
v___x_3396_ = v___x_3368_;
v_isShared_3397_ = v_isSharedCheck_3401_;
goto v_resetjp_3395_;
}
else
{
lean_inc(v_a_3394_);
lean_dec(v___x_3368_);
v___x_3396_ = lean_box(0);
v_isShared_3397_ = v_isSharedCheck_3401_;
goto v_resetjp_3395_;
}
v_resetjp_3395_:
{
lean_object* v___x_3399_; 
if (v_isShared_3397_ == 0)
{
v___x_3399_ = v___x_3396_;
goto v_reusejp_3398_;
}
else
{
lean_object* v_reuseFailAlloc_3400_; 
v_reuseFailAlloc_3400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3400_, 0, v_a_3394_);
v___x_3399_ = v_reuseFailAlloc_3400_;
goto v_reusejp_3398_;
}
v_reusejp_3398_:
{
return v___x_3399_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0(lean_object* v_i_3402_, lean_object* v_body_3403_, lean_object* v_args2_3404_, lean_object* v_args2New_3405_, uint8_t v_nondep_3406_, lean_object* v_ctorVal_3407_, lean_object* v_us_3408_, lean_object* v_params_3409_, lean_object* v_args1_3410_, lean_object* v_resultType_3411_, uint8_t v___x_3412_, lean_object* v_type_3413_, lean_object* v_arg2_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_){
_start:
{
lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; 
v___x_3420_ = lean_unsigned_to_nat(1u);
v___x_3421_ = lean_nat_add(v_i_3402_, v___x_3420_);
v___x_3422_ = lean_expr_instantiate1(v_body_3403_, v_arg2_3414_);
lean_inc_ref(v_arg2_3414_);
v___x_3423_ = lean_array_push(v_args2_3404_, v_arg2_3414_);
v___x_3424_ = lean_array_push(v_args2New_3405_, v_arg2_3414_);
if (v_nondep_3406_ == 0)
{
lean_object* v___x_3425_; 
v___x_3425_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_3407_, v_us_3408_, v_params_3409_, v_args1_3410_, v_resultType_3411_, v___x_3421_, v___x_3422_, v___x_3423_, v___x_3424_, v___x_3412_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_);
return v___x_3425_;
}
else
{
uint8_t v___x_3426_; lean_object* v___x_3427_; 
v___x_3426_ = l_Lean_Expr_isArrow(v_type_3413_);
v___x_3427_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_3407_, v_us_3408_, v_params_3409_, v_args1_3410_, v_resultType_3411_, v___x_3421_, v___x_3422_, v___x_3423_, v___x_3424_, v___x_3426_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_);
return v___x_3427_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___boxed(lean_object* v_ctorVal_3428_, lean_object* v_us_3429_, lean_object* v_params_3430_, lean_object* v_args1_3431_, lean_object* v_resultType_3432_, lean_object* v_i_3433_, lean_object* v_type_3434_, lean_object* v_args2_3435_, lean_object* v_args2New_3436_, lean_object* v_nondep_3437_, lean_object* v_a_3438_, lean_object* v_a_3439_, lean_object* v_a_3440_, lean_object* v_a_3441_, lean_object* v_a_3442_){
_start:
{
uint8_t v_nondep_boxed_3443_; lean_object* v_res_3444_; 
v_nondep_boxed_3443_ = lean_unbox(v_nondep_3437_);
v_res_3444_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_3428_, v_us_3429_, v_params_3430_, v_args1_3431_, v_resultType_3432_, v_i_3433_, v_type_3434_, v_args2_3435_, v_args2New_3436_, v_nondep_boxed_3443_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
lean_dec(v_a_3441_);
lean_dec_ref(v_a_3440_);
lean_dec(v_a_3439_);
lean_dec_ref(v_a_3438_);
return v_res_3444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(lean_object* v_type_3445_, lean_object* v_maxFVars_x3f_3446_, lean_object* v_k_3447_, uint8_t v_cleanupAnnotations_3448_, uint8_t v_whnfType_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_){
_start:
{
lean_object* v___f_3455_; lean_object* v___x_3456_; 
v___f_3455_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_3455_, 0, v_k_3447_);
v___x_3456_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_3445_, v_maxFVars_x3f_3446_, v___f_3455_, v_cleanupAnnotations_3448_, v_whnfType_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_);
if (lean_obj_tag(v___x_3456_) == 0)
{
lean_object* v_a_3457_; lean_object* v___x_3459_; uint8_t v_isShared_3460_; uint8_t v_isSharedCheck_3464_; 
v_a_3457_ = lean_ctor_get(v___x_3456_, 0);
v_isSharedCheck_3464_ = !lean_is_exclusive(v___x_3456_);
if (v_isSharedCheck_3464_ == 0)
{
v___x_3459_ = v___x_3456_;
v_isShared_3460_ = v_isSharedCheck_3464_;
goto v_resetjp_3458_;
}
else
{
lean_inc(v_a_3457_);
lean_dec(v___x_3456_);
v___x_3459_ = lean_box(0);
v_isShared_3460_ = v_isSharedCheck_3464_;
goto v_resetjp_3458_;
}
v_resetjp_3458_:
{
lean_object* v___x_3462_; 
if (v_isShared_3460_ == 0)
{
v___x_3462_ = v___x_3459_;
goto v_reusejp_3461_;
}
else
{
lean_object* v_reuseFailAlloc_3463_; 
v_reuseFailAlloc_3463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3463_, 0, v_a_3457_);
v___x_3462_ = v_reuseFailAlloc_3463_;
goto v_reusejp_3461_;
}
v_reusejp_3461_:
{
return v___x_3462_;
}
}
}
else
{
lean_object* v_a_3465_; lean_object* v___x_3467_; uint8_t v_isShared_3468_; uint8_t v_isSharedCheck_3472_; 
v_a_3465_ = lean_ctor_get(v___x_3456_, 0);
v_isSharedCheck_3472_ = !lean_is_exclusive(v___x_3456_);
if (v_isSharedCheck_3472_ == 0)
{
v___x_3467_ = v___x_3456_;
v_isShared_3468_ = v_isSharedCheck_3472_;
goto v_resetjp_3466_;
}
else
{
lean_inc(v_a_3465_);
lean_dec(v___x_3456_);
v___x_3467_ = lean_box(0);
v_isShared_3468_ = v_isSharedCheck_3472_;
goto v_resetjp_3466_;
}
v_resetjp_3466_:
{
lean_object* v___x_3470_; 
if (v_isShared_3468_ == 0)
{
v___x_3470_ = v___x_3467_;
goto v_reusejp_3469_;
}
else
{
lean_object* v_reuseFailAlloc_3471_; 
v_reuseFailAlloc_3471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3471_, 0, v_a_3465_);
v___x_3470_ = v_reuseFailAlloc_3471_;
goto v_reusejp_3469_;
}
v_reusejp_3469_:
{
return v___x_3470_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg___boxed(lean_object* v_type_3473_, lean_object* v_maxFVars_x3f_3474_, lean_object* v_k_3475_, lean_object* v_cleanupAnnotations_3476_, lean_object* v_whnfType_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3483_; uint8_t v_whnfType_boxed_3484_; lean_object* v_res_3485_; 
v_cleanupAnnotations_boxed_3483_ = lean_unbox(v_cleanupAnnotations_3476_);
v_whnfType_boxed_3484_ = lean_unbox(v_whnfType_3477_);
v_res_3485_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(v_type_3473_, v_maxFVars_x3f_3474_, v_k_3475_, v_cleanupAnnotations_boxed_3483_, v_whnfType_boxed_3484_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3480_);
lean_dec(v___y_3479_);
lean_dec_ref(v___y_3478_);
return v_res_3485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0(lean_object* v_00_u03b1_3486_, lean_object* v_type_3487_, lean_object* v_maxFVars_x3f_3488_, lean_object* v_k_3489_, uint8_t v_cleanupAnnotations_3490_, uint8_t v_whnfType_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_){
_start:
{
lean_object* v___x_3497_; 
v___x_3497_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(v_type_3487_, v_maxFVars_x3f_3488_, v_k_3489_, v_cleanupAnnotations_3490_, v_whnfType_3491_, v___y_3492_, v___y_3493_, v___y_3494_, v___y_3495_);
return v___x_3497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___boxed(lean_object* v_00_u03b1_3498_, lean_object* v_type_3499_, lean_object* v_maxFVars_x3f_3500_, lean_object* v_k_3501_, lean_object* v_cleanupAnnotations_3502_, lean_object* v_whnfType_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3509_; uint8_t v_whnfType_boxed_3510_; lean_object* v_res_3511_; 
v_cleanupAnnotations_boxed_3509_ = lean_unbox(v_cleanupAnnotations_3502_);
v_whnfType_boxed_3510_ = lean_unbox(v_whnfType_3503_);
v_res_3511_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0(v_00_u03b1_3498_, v_type_3499_, v_maxFVars_x3f_3500_, v_k_3501_, v_cleanupAnnotations_boxed_3509_, v_whnfType_boxed_3510_, v___y_3504_, v___y_3505_, v___y_3506_, v___y_3507_);
lean_dec(v___y_3507_);
lean_dec_ref(v___y_3506_);
lean_dec(v___y_3505_);
lean_dec_ref(v___y_3504_);
return v_res_3511_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0(lean_object* v_a_3512_, lean_object* v_type_3513_, lean_object* v_ctorVal_3514_, lean_object* v_us_3515_, lean_object* v_params_3516_, lean_object* v_type_3517_, lean_object* v_args1_3518_, lean_object* v_resultType_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_){
_start:
{
lean_object* v___x_3525_; lean_object* v___x_3526_; uint8_t v___x_3527_; lean_object* v___x_3528_; 
v___x_3525_ = lean_unsigned_to_nat(0u);
v___x_3526_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_3527_ = lean_expr_eqv(v_a_3512_, v_type_3513_);
v___x_3528_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_3514_, v_us_3515_, v_params_3516_, v_args1_3518_, v_resultType_3519_, v___x_3525_, v_type_3517_, v___x_3526_, v___x_3526_, v___x_3527_, v___y_3520_, v___y_3521_, v___y_3522_, v___y_3523_);
return v___x_3528_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0___boxed(lean_object* v_a_3529_, lean_object* v_type_3530_, lean_object* v_ctorVal_3531_, lean_object* v_us_3532_, lean_object* v_params_3533_, lean_object* v_type_3534_, lean_object* v_args1_3535_, lean_object* v_resultType_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_){
_start:
{
lean_object* v_res_3542_; 
v_res_3542_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0(v_a_3529_, v_type_3530_, v_ctorVal_3531_, v_us_3532_, v_params_3533_, v_type_3534_, v_args1_3535_, v_resultType_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_);
lean_dec(v___y_3540_);
lean_dec_ref(v___y_3539_);
lean_dec(v___y_3538_);
lean_dec_ref(v___y_3537_);
lean_dec_ref(v_type_3530_);
lean_dec_ref(v_a_3529_);
return v_res_3542_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1(lean_object* v_a_3543_, lean_object* v_type_3544_, lean_object* v_ctorVal_3545_, lean_object* v_us_3546_, lean_object* v_params_3547_, lean_object* v_type_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_){
_start:
{
lean_object* v___f_3554_; uint8_t v___x_3555_; lean_object* v___x_3556_; 
lean_inc_ref(v_type_3548_);
v___f_3554_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0___boxed), 13, 6);
lean_closure_set(v___f_3554_, 0, v_a_3543_);
lean_closure_set(v___f_3554_, 1, v_type_3544_);
lean_closure_set(v___f_3554_, 2, v_ctorVal_3545_);
lean_closure_set(v___f_3554_, 3, v_us_3546_);
lean_closure_set(v___f_3554_, 4, v_params_3547_);
lean_closure_set(v___f_3554_, 5, v_type_3548_);
v___x_3555_ = 0;
v___x_3556_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v_type_3548_, v___f_3554_, v___x_3555_, v___y_3549_, v___y_3550_, v___y_3551_, v___y_3552_);
return v___x_3556_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1___boxed(lean_object* v_a_3557_, lean_object* v_type_3558_, lean_object* v_ctorVal_3559_, lean_object* v_us_3560_, lean_object* v_params_3561_, lean_object* v_type_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_){
_start:
{
lean_object* v_res_3568_; 
v_res_3568_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1(v_a_3557_, v_type_3558_, v_ctorVal_3559_, v_us_3560_, v_params_3561_, v_type_3562_, v___y_3563_, v___y_3564_, v___y_3565_, v___y_3566_);
lean_dec(v___y_3566_);
lean_dec_ref(v___y_3565_);
lean_dec(v___y_3564_);
lean_dec_ref(v___y_3563_);
return v_res_3568_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor(lean_object* v_ctorVal_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_){
_start:
{
lean_object* v_toConstantVal_3575_; lean_object* v_numParams_3576_; lean_object* v_levelParams_3577_; lean_object* v_type_3578_; lean_object* v___x_3579_; lean_object* v_us_3580_; lean_object* v___x_3581_; 
v_toConstantVal_3575_ = lean_ctor_get(v_ctorVal_3569_, 0);
v_numParams_3576_ = lean_ctor_get(v_ctorVal_3569_, 3);
lean_inc(v_numParams_3576_);
v_levelParams_3577_ = lean_ctor_get(v_toConstantVal_3575_, 1);
v_type_3578_ = lean_ctor_get(v_toConstantVal_3575_, 2);
lean_inc_ref_n(v_type_3578_, 2);
v___x_3579_ = lean_box(0);
lean_inc(v_levelParams_3577_);
v_us_3580_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_3577_, v___x_3579_);
v___x_3581_ = l_Lean_Meta_elimOptParam(v_type_3578_, v_a_3572_, v_a_3573_);
if (lean_obj_tag(v___x_3581_) == 0)
{
lean_object* v_a_3582_; lean_object* v___f_3583_; lean_object* v___x_3584_; uint8_t v___x_3585_; lean_object* v___x_3586_; 
v_a_3582_ = lean_ctor_get(v___x_3581_, 0);
lean_inc_n(v_a_3582_, 2);
lean_dec_ref_known(v___x_3581_, 1);
v___f_3583_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1___boxed), 11, 4);
lean_closure_set(v___f_3583_, 0, v_a_3582_);
lean_closure_set(v___f_3583_, 1, v_type_3578_);
lean_closure_set(v___f_3583_, 2, v_ctorVal_3569_);
lean_closure_set(v___f_3583_, 3, v_us_3580_);
v___x_3584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3584_, 0, v_numParams_3576_);
v___x_3585_ = 0;
v___x_3586_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(v_a_3582_, v___x_3584_, v___f_3583_, v___x_3585_, v___x_3585_, v_a_3570_, v_a_3571_, v_a_3572_, v_a_3573_);
return v___x_3586_;
}
else
{
lean_object* v_a_3587_; lean_object* v___x_3589_; uint8_t v_isShared_3590_; uint8_t v_isSharedCheck_3594_; 
lean_dec(v_us_3580_);
lean_dec_ref(v_type_3578_);
lean_dec(v_numParams_3576_);
lean_dec_ref(v_ctorVal_3569_);
v_a_3587_ = lean_ctor_get(v___x_3581_, 0);
v_isSharedCheck_3594_ = !lean_is_exclusive(v___x_3581_);
if (v_isSharedCheck_3594_ == 0)
{
v___x_3589_ = v___x_3581_;
v_isShared_3590_ = v_isSharedCheck_3594_;
goto v_resetjp_3588_;
}
else
{
lean_inc(v_a_3587_);
lean_dec(v___x_3581_);
v___x_3589_ = lean_box(0);
v_isShared_3590_ = v_isSharedCheck_3594_;
goto v_resetjp_3588_;
}
v_resetjp_3588_:
{
lean_object* v___x_3592_; 
if (v_isShared_3590_ == 0)
{
v___x_3592_ = v___x_3589_;
goto v_reusejp_3591_;
}
else
{
lean_object* v_reuseFailAlloc_3593_; 
v_reuseFailAlloc_3593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3593_, 0, v_a_3587_);
v___x_3592_ = v_reuseFailAlloc_3593_;
goto v_reusejp_3591_;
}
v_reusejp_3591_:
{
return v___x_3592_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___boxed(lean_object* v_ctorVal_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_){
_start:
{
lean_object* v_res_3601_; 
v_res_3601_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor(v_ctorVal_3595_, v_a_3596_, v_a_3597_, v_a_3598_, v_a_3599_);
lean_dec(v_a_3599_);
lean_dec_ref(v_a_3598_);
lean_dec(v_a_3597_);
lean_dec_ref(v_a_3596_);
return v_res_3601_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0(lean_object* v_name_3602_, lean_object* v_decl_3603_, lean_object* v_ref_3604_){
_start:
{
lean_object* v_defValue_3606_; lean_object* v_descr_3607_; lean_object* v_deprecation_x3f_3608_; lean_object* v___x_3609_; uint8_t v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; 
v_defValue_3606_ = lean_ctor_get(v_decl_3603_, 0);
v_descr_3607_ = lean_ctor_get(v_decl_3603_, 1);
v_deprecation_x3f_3608_ = lean_ctor_get(v_decl_3603_, 2);
v___x_3609_ = lean_alloc_ctor(1, 0, 1);
v___x_3610_ = lean_unbox(v_defValue_3606_);
lean_ctor_set_uint8(v___x_3609_, 0, v___x_3610_);
lean_inc(v_deprecation_x3f_3608_);
lean_inc_ref(v_descr_3607_);
lean_inc_n(v_name_3602_, 2);
v___x_3611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3611_, 0, v_name_3602_);
lean_ctor_set(v___x_3611_, 1, v_ref_3604_);
lean_ctor_set(v___x_3611_, 2, v___x_3609_);
lean_ctor_set(v___x_3611_, 3, v_descr_3607_);
lean_ctor_set(v___x_3611_, 4, v_deprecation_x3f_3608_);
v___x_3612_ = lean_register_option(v_name_3602_, v___x_3611_);
if (lean_obj_tag(v___x_3612_) == 0)
{
lean_object* v___x_3614_; uint8_t v_isShared_3615_; uint8_t v_isSharedCheck_3620_; 
v_isSharedCheck_3620_ = !lean_is_exclusive(v___x_3612_);
if (v_isSharedCheck_3620_ == 0)
{
lean_object* v_unused_3621_; 
v_unused_3621_ = lean_ctor_get(v___x_3612_, 0);
lean_dec(v_unused_3621_);
v___x_3614_ = v___x_3612_;
v_isShared_3615_ = v_isSharedCheck_3620_;
goto v_resetjp_3613_;
}
else
{
lean_dec(v___x_3612_);
v___x_3614_ = lean_box(0);
v_isShared_3615_ = v_isSharedCheck_3620_;
goto v_resetjp_3613_;
}
v_resetjp_3613_:
{
lean_object* v___x_3616_; lean_object* v___x_3618_; 
lean_inc(v_defValue_3606_);
v___x_3616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3616_, 0, v_name_3602_);
lean_ctor_set(v___x_3616_, 1, v_defValue_3606_);
if (v_isShared_3615_ == 0)
{
lean_ctor_set(v___x_3614_, 0, v___x_3616_);
v___x_3618_ = v___x_3614_;
goto v_reusejp_3617_;
}
else
{
lean_object* v_reuseFailAlloc_3619_; 
v_reuseFailAlloc_3619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3619_, 0, v___x_3616_);
v___x_3618_ = v_reuseFailAlloc_3619_;
goto v_reusejp_3617_;
}
v_reusejp_3617_:
{
return v___x_3618_;
}
}
}
else
{
lean_object* v_a_3622_; lean_object* v___x_3624_; uint8_t v_isShared_3625_; uint8_t v_isSharedCheck_3629_; 
lean_dec(v_name_3602_);
v_a_3622_ = lean_ctor_get(v___x_3612_, 0);
v_isSharedCheck_3629_ = !lean_is_exclusive(v___x_3612_);
if (v_isSharedCheck_3629_ == 0)
{
v___x_3624_ = v___x_3612_;
v_isShared_3625_ = v_isSharedCheck_3629_;
goto v_resetjp_3623_;
}
else
{
lean_inc(v_a_3622_);
lean_dec(v___x_3612_);
v___x_3624_ = lean_box(0);
v_isShared_3625_ = v_isSharedCheck_3629_;
goto v_resetjp_3623_;
}
v_resetjp_3623_:
{
lean_object* v___x_3627_; 
if (v_isShared_3625_ == 0)
{
v___x_3627_ = v___x_3624_;
goto v_reusejp_3626_;
}
else
{
lean_object* v_reuseFailAlloc_3628_; 
v_reuseFailAlloc_3628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3628_, 0, v_a_3622_);
v___x_3627_ = v_reuseFailAlloc_3628_;
goto v_reusejp_3626_;
}
v_reusejp_3626_:
{
return v___x_3627_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_3630_, lean_object* v_decl_3631_, lean_object* v_ref_3632_, lean_object* v_a_3633_){
_start:
{
lean_object* v_res_3634_; 
v_res_3634_ = l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0(v_name_3630_, v_decl_3631_, v_ref_3632_);
lean_dec_ref(v_decl_3631_);
return v_res_3634_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; 
v___x_3649_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_));
v___x_3650_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_));
v___x_3651_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_));
v___x_3652_ = l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0(v___x_3649_, v___x_3650_, v___x_3651_);
return v___x_3652_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4____boxed(lean_object* v_a_3653_){
_start:
{
lean_object* v_res_3654_; 
v_res_3654_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_();
return v_res_3654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(lean_object* v_lctx_3655_, lean_object* v_localInsts_3656_, lean_object* v_x_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_){
_start:
{
lean_object* v___x_3663_; 
v___x_3663_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_3655_, v_localInsts_3656_, v_x_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
if (lean_obj_tag(v___x_3663_) == 0)
{
lean_object* v_a_3664_; lean_object* v___x_3666_; uint8_t v_isShared_3667_; uint8_t v_isSharedCheck_3671_; 
v_a_3664_ = lean_ctor_get(v___x_3663_, 0);
v_isSharedCheck_3671_ = !lean_is_exclusive(v___x_3663_);
if (v_isSharedCheck_3671_ == 0)
{
v___x_3666_ = v___x_3663_;
v_isShared_3667_ = v_isSharedCheck_3671_;
goto v_resetjp_3665_;
}
else
{
lean_inc(v_a_3664_);
lean_dec(v___x_3663_);
v___x_3666_ = lean_box(0);
v_isShared_3667_ = v_isSharedCheck_3671_;
goto v_resetjp_3665_;
}
v_resetjp_3665_:
{
lean_object* v___x_3669_; 
if (v_isShared_3667_ == 0)
{
v___x_3669_ = v___x_3666_;
goto v_reusejp_3668_;
}
else
{
lean_object* v_reuseFailAlloc_3670_; 
v_reuseFailAlloc_3670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3670_, 0, v_a_3664_);
v___x_3669_ = v_reuseFailAlloc_3670_;
goto v_reusejp_3668_;
}
v_reusejp_3668_:
{
return v___x_3669_;
}
}
}
else
{
lean_object* v_a_3672_; lean_object* v___x_3674_; uint8_t v_isShared_3675_; uint8_t v_isSharedCheck_3679_; 
v_a_3672_ = lean_ctor_get(v___x_3663_, 0);
v_isSharedCheck_3679_ = !lean_is_exclusive(v___x_3663_);
if (v_isSharedCheck_3679_ == 0)
{
v___x_3674_ = v___x_3663_;
v_isShared_3675_ = v_isSharedCheck_3679_;
goto v_resetjp_3673_;
}
else
{
lean_inc(v_a_3672_);
lean_dec(v___x_3663_);
v___x_3674_ = lean_box(0);
v_isShared_3675_ = v_isSharedCheck_3679_;
goto v_resetjp_3673_;
}
v_resetjp_3673_:
{
lean_object* v___x_3677_; 
if (v_isShared_3675_ == 0)
{
v___x_3677_ = v___x_3674_;
goto v_reusejp_3676_;
}
else
{
lean_object* v_reuseFailAlloc_3678_; 
v_reuseFailAlloc_3678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3678_, 0, v_a_3672_);
v___x_3677_ = v_reuseFailAlloc_3678_;
goto v_reusejp_3676_;
}
v_reusejp_3676_:
{
return v___x_3677_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg___boxed(lean_object* v_lctx_3680_, lean_object* v_localInsts_3681_, lean_object* v_x_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_, lean_object* v___y_3687_){
_start:
{
lean_object* v_res_3688_; 
v_res_3688_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v_lctx_3680_, v_localInsts_3681_, v_x_3682_, v___y_3683_, v___y_3684_, v___y_3685_, v___y_3686_);
lean_dec(v___y_3686_);
lean_dec_ref(v___y_3685_);
lean_dec(v___y_3684_);
lean_dec_ref(v___y_3683_);
return v_res_3688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5(lean_object* v_00_u03b1_3689_, lean_object* v_lctx_3690_, lean_object* v_localInsts_3691_, lean_object* v_x_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_, lean_object* v___y_3696_){
_start:
{
lean_object* v___x_3698_; 
v___x_3698_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v_lctx_3690_, v_localInsts_3691_, v_x_3692_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_);
return v___x_3698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___boxed(lean_object* v_00_u03b1_3699_, lean_object* v_lctx_3700_, lean_object* v_localInsts_3701_, lean_object* v_x_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_){
_start:
{
lean_object* v_res_3708_; 
v_res_3708_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5(v_00_u03b1_3699_, v_lctx_3700_, v_localInsts_3701_, v_x_3702_, v___y_3703_, v___y_3704_, v___y_3705_, v___y_3706_);
lean_dec(v___y_3706_);
lean_dec_ref(v___y_3705_);
lean_dec(v___y_3704_);
lean_dec_ref(v___y_3703_);
return v_res_3708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__0(lean_object* v_declName_3709_, lean_object* v_x_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_){
_start:
{
lean_object* v___x_3716_; lean_object* v___x_3717_; 
v___x_3716_ = l_Lean_MessageData_ofName(v_declName_3709_);
v___x_3717_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3717_, 0, v___x_3716_);
return v___x_3717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__0___boxed(lean_object* v_declName_3718_, lean_object* v_x_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_){
_start:
{
lean_object* v_res_3725_; 
v_res_3725_ = l_Lean_Meta_mkInjectiveTheorems___lam__0(v_declName_3718_, v_x_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_);
lean_dec(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec(v___y_3721_);
lean_dec_ref(v___y_3720_);
lean_dec_ref(v_x_3719_);
return v_res_3725_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_3726_; 
v___x_3726_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_3726_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_3727_; lean_object* v___x_3728_; 
v___x_3727_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_3728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3728_, 0, v___x_3727_);
return v___x_3728_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg(){
_start:
{
lean_object* v___x_3730_; 
v___x_3730_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1);
return v___x_3730_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___boxed(lean_object* v___dummy_3731_){
_start:
{
lean_object* v_res_3732_; 
v_res_3732_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg();
return v_res_3732_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_3733_; lean_object* v___x_3734_; 
v___x_3733_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_3734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3734_, 0, v___x_3733_);
return v___x_3734_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg(){
_start:
{
lean_object* v___x_3736_; 
v___x_3736_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0);
return v___x_3736_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___boxed(lean_object* v___dummy_3737_){
_start:
{
lean_object* v_res_3738_; 
v_res_3738_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg();
return v_res_3738_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(lean_object* v___y_3739_, uint8_t v_isExporting_3740_, lean_object* v___x_3741_, lean_object* v___y_3742_, lean_object* v___x_3743_, lean_object* v_a_x3f_3744_){
_start:
{
lean_object* v___x_3746_; lean_object* v_env_3747_; lean_object* v_nextMacroScope_3748_; lean_object* v_ngen_3749_; lean_object* v_auxDeclNGen_3750_; lean_object* v_traceState_3751_; lean_object* v_recordedDeps_3752_; lean_object* v_messages_3753_; lean_object* v_infoState_3754_; lean_object* v_snapshotTasks_3755_; lean_object* v___x_3757_; uint8_t v_isShared_3758_; uint8_t v_isSharedCheck_3780_; 
v___x_3746_ = lean_st_ref_take(v___y_3739_);
v_env_3747_ = lean_ctor_get(v___x_3746_, 0);
v_nextMacroScope_3748_ = lean_ctor_get(v___x_3746_, 1);
v_ngen_3749_ = lean_ctor_get(v___x_3746_, 2);
v_auxDeclNGen_3750_ = lean_ctor_get(v___x_3746_, 3);
v_traceState_3751_ = lean_ctor_get(v___x_3746_, 4);
v_recordedDeps_3752_ = lean_ctor_get(v___x_3746_, 6);
v_messages_3753_ = lean_ctor_get(v___x_3746_, 7);
v_infoState_3754_ = lean_ctor_get(v___x_3746_, 8);
v_snapshotTasks_3755_ = lean_ctor_get(v___x_3746_, 9);
v_isSharedCheck_3780_ = !lean_is_exclusive(v___x_3746_);
if (v_isSharedCheck_3780_ == 0)
{
lean_object* v_unused_3781_; 
v_unused_3781_ = lean_ctor_get(v___x_3746_, 5);
lean_dec(v_unused_3781_);
v___x_3757_ = v___x_3746_;
v_isShared_3758_ = v_isSharedCheck_3780_;
goto v_resetjp_3756_;
}
else
{
lean_inc(v_snapshotTasks_3755_);
lean_inc(v_infoState_3754_);
lean_inc(v_messages_3753_);
lean_inc(v_recordedDeps_3752_);
lean_inc(v_traceState_3751_);
lean_inc(v_auxDeclNGen_3750_);
lean_inc(v_ngen_3749_);
lean_inc(v_nextMacroScope_3748_);
lean_inc(v_env_3747_);
lean_dec(v___x_3746_);
v___x_3757_ = lean_box(0);
v_isShared_3758_ = v_isSharedCheck_3780_;
goto v_resetjp_3756_;
}
v_resetjp_3756_:
{
lean_object* v___x_3759_; lean_object* v___x_3761_; 
v___x_3759_ = l_Lean_Environment_setExporting(v_env_3747_, v_isExporting_3740_);
if (v_isShared_3758_ == 0)
{
lean_ctor_set(v___x_3757_, 5, v___x_3741_);
lean_ctor_set(v___x_3757_, 0, v___x_3759_);
v___x_3761_ = v___x_3757_;
goto v_reusejp_3760_;
}
else
{
lean_object* v_reuseFailAlloc_3779_; 
v_reuseFailAlloc_3779_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3779_, 0, v___x_3759_);
lean_ctor_set(v_reuseFailAlloc_3779_, 1, v_nextMacroScope_3748_);
lean_ctor_set(v_reuseFailAlloc_3779_, 2, v_ngen_3749_);
lean_ctor_set(v_reuseFailAlloc_3779_, 3, v_auxDeclNGen_3750_);
lean_ctor_set(v_reuseFailAlloc_3779_, 4, v_traceState_3751_);
lean_ctor_set(v_reuseFailAlloc_3779_, 5, v___x_3741_);
lean_ctor_set(v_reuseFailAlloc_3779_, 6, v_recordedDeps_3752_);
lean_ctor_set(v_reuseFailAlloc_3779_, 7, v_messages_3753_);
lean_ctor_set(v_reuseFailAlloc_3779_, 8, v_infoState_3754_);
lean_ctor_set(v_reuseFailAlloc_3779_, 9, v_snapshotTasks_3755_);
v___x_3761_ = v_reuseFailAlloc_3779_;
goto v_reusejp_3760_;
}
v_reusejp_3760_:
{
lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v_mctx_3764_; lean_object* v_zetaDeltaFVarIds_3765_; lean_object* v_postponed_3766_; lean_object* v_diag_3767_; lean_object* v___x_3769_; uint8_t v_isShared_3770_; uint8_t v_isSharedCheck_3777_; 
v___x_3762_ = lean_st_ref_put(v___y_3739_, v___x_3761_);
v___x_3763_ = lean_st_ref_take(v___y_3742_);
v_mctx_3764_ = lean_ctor_get(v___x_3763_, 0);
v_zetaDeltaFVarIds_3765_ = lean_ctor_get(v___x_3763_, 2);
v_postponed_3766_ = lean_ctor_get(v___x_3763_, 3);
v_diag_3767_ = lean_ctor_get(v___x_3763_, 4);
v_isSharedCheck_3777_ = !lean_is_exclusive(v___x_3763_);
if (v_isSharedCheck_3777_ == 0)
{
lean_object* v_unused_3778_; 
v_unused_3778_ = lean_ctor_get(v___x_3763_, 1);
lean_dec(v_unused_3778_);
v___x_3769_ = v___x_3763_;
v_isShared_3770_ = v_isSharedCheck_3777_;
goto v_resetjp_3768_;
}
else
{
lean_inc(v_diag_3767_);
lean_inc(v_postponed_3766_);
lean_inc(v_zetaDeltaFVarIds_3765_);
lean_inc(v_mctx_3764_);
lean_dec(v___x_3763_);
v___x_3769_ = lean_box(0);
v_isShared_3770_ = v_isSharedCheck_3777_;
goto v_resetjp_3768_;
}
v_resetjp_3768_:
{
lean_object* v___x_3771_; lean_object* v___x_3773_; 
v___x_3771_ = lean_box(0);
if (v_isShared_3770_ == 0)
{
lean_ctor_set(v___x_3769_, 1, v___x_3743_);
v___x_3773_ = v___x_3769_;
goto v_reusejp_3772_;
}
else
{
lean_object* v_reuseFailAlloc_3776_; 
v_reuseFailAlloc_3776_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3776_, 0, v_mctx_3764_);
lean_ctor_set(v_reuseFailAlloc_3776_, 1, v___x_3743_);
lean_ctor_set(v_reuseFailAlloc_3776_, 2, v_zetaDeltaFVarIds_3765_);
lean_ctor_set(v_reuseFailAlloc_3776_, 3, v_postponed_3766_);
lean_ctor_set(v_reuseFailAlloc_3776_, 4, v_diag_3767_);
v___x_3773_ = v_reuseFailAlloc_3776_;
goto v_reusejp_3772_;
}
v_reusejp_3772_:
{
lean_object* v___x_3774_; lean_object* v___x_3775_; 
v___x_3774_ = lean_st_ref_put(v___y_3742_, v___x_3773_);
v___x_3775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3775_, 0, v___x_3771_);
return v___x_3775_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0___boxed(lean_object* v___y_3782_, lean_object* v_isExporting_3783_, lean_object* v___x_3784_, lean_object* v___y_3785_, lean_object* v___x_3786_, lean_object* v_a_x3f_3787_, lean_object* v___y_3788_){
_start:
{
uint8_t v_isExporting_boxed_3789_; lean_object* v_res_3790_; 
v_isExporting_boxed_3789_ = lean_unbox(v_isExporting_3783_);
v_res_3790_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(v___y_3782_, v_isExporting_boxed_3789_, v___x_3784_, v___y_3785_, v___x_3786_, v_a_x3f_3787_);
lean_dec(v_a_x3f_3787_);
lean_dec(v___y_3785_);
lean_dec(v___y_3782_);
return v_res_3790_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_3791_; lean_object* v___x_3792_; 
v___x_3791_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_3792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3792_, 0, v___x_3791_);
return v___x_3792_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_3793_; lean_object* v___x_3794_; 
v___x_3793_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3794_, 0, v___x_3793_);
lean_ctor_set(v___x_3794_, 1, v___x_3793_);
return v___x_3794_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_3795_; 
v___x_3795_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg();
return v___x_3795_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_3796_; lean_object* v___x_3797_; 
v___x_3796_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3797_, 0, v___x_3796_);
lean_ctor_set(v___x_3797_, 1, v___x_3796_);
return v___x_3797_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; 
v___x_3798_ = lean_unsigned_to_nat(0u);
v___x_3799_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3800_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3800_, 0, v___x_3799_);
lean_ctor_set(v___x_3800_, 1, v___x_3799_);
lean_ctor_set(v___x_3800_, 2, v___x_3798_);
return v___x_3800_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_3801_; 
v___x_3801_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg();
return v___x_3801_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6(void){
_start:
{
lean_object* v___x_3802_; lean_object* v___x_3803_; 
v___x_3802_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
v___x_3803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3803_, 0, v___x_3802_);
lean_ctor_set(v___x_3803_, 1, v___x_3802_);
return v___x_3803_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7(void){
_start:
{
lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v___x_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; 
v___x_3804_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
v___x_3805_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6);
v___x_3806_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4);
v___x_3807_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3);
v___x_3808_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3809_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
v___x_3810_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3810_, 0, v___x_3809_);
lean_ctor_set(v___x_3810_, 1, v___x_3808_);
lean_ctor_set(v___x_3810_, 2, v___x_3807_);
lean_ctor_set(v___x_3810_, 3, v___x_3808_);
lean_ctor_set(v___x_3810_, 4, v___x_3808_);
lean_ctor_set(v___x_3810_, 5, v___x_3808_);
lean_ctor_set(v___x_3810_, 6, v___x_3806_);
lean_ctor_set(v___x_3810_, 7, v___x_3805_);
lean_ctor_set(v___x_3810_, 8, v___x_3804_);
return v___x_3810_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(lean_object* v_x_3811_, uint8_t v_isExporting_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_){
_start:
{
lean_object* v___x_3818_; lean_object* v_env_3819_; lean_object* v___x_3820_; uint8_t v_isModule_3821_; 
v___x_3818_ = lean_st_ref_get(v___y_3816_);
v_env_3819_ = lean_ctor_get(v___x_3818_, 0);
lean_inc_ref(v_env_3819_);
lean_dec(v___x_3818_);
v___x_3820_ = l_Lean_Environment_header(v_env_3819_);
v_isModule_3821_ = lean_ctor_get_uint8(v___x_3820_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_3820_);
if (v_isModule_3821_ == 0)
{
lean_object* v___x_3822_; 
lean_dec_ref(v_env_3819_);
lean_inc(v___y_3816_);
lean_inc_ref(v___y_3815_);
lean_inc(v___y_3814_);
lean_inc_ref(v___y_3813_);
v___x_3822_ = lean_apply_5(v_x_3811_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, lean_box(0));
return v___x_3822_;
}
else
{
uint8_t v_isExporting_3823_; 
v_isExporting_3823_ = lean_ctor_get_uint8(v_env_3819_, sizeof(void*)*13);
lean_dec_ref(v_env_3819_);
if (v_isExporting_3812_ == 0)
{
if (v_isExporting_3823_ == 0)
{
lean_object* v___x_3890_; 
lean_inc(v___y_3816_);
lean_inc_ref(v___y_3815_);
lean_inc(v___y_3814_);
lean_inc_ref(v___y_3813_);
v___x_3890_ = lean_apply_5(v_x_3811_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, lean_box(0));
return v___x_3890_;
}
else
{
goto v___jp_3824_;
}
}
else
{
if (v_isExporting_3823_ == 0)
{
goto v___jp_3824_;
}
else
{
lean_object* v___x_3891_; 
lean_inc(v___y_3816_);
lean_inc_ref(v___y_3815_);
lean_inc(v___y_3814_);
lean_inc_ref(v___y_3813_);
v___x_3891_ = lean_apply_5(v_x_3811_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, lean_box(0));
return v___x_3891_;
}
}
v___jp_3824_:
{
lean_object* v___x_3825_; lean_object* v_env_3826_; lean_object* v_nextMacroScope_3827_; lean_object* v_ngen_3828_; lean_object* v_auxDeclNGen_3829_; lean_object* v_traceState_3830_; lean_object* v_recordedDeps_3831_; lean_object* v_messages_3832_; lean_object* v_infoState_3833_; lean_object* v_snapshotTasks_3834_; lean_object* v___x_3836_; uint8_t v_isShared_3837_; uint8_t v_isSharedCheck_3888_; 
v___x_3825_ = lean_st_ref_take(v___y_3816_);
v_env_3826_ = lean_ctor_get(v___x_3825_, 0);
v_nextMacroScope_3827_ = lean_ctor_get(v___x_3825_, 1);
v_ngen_3828_ = lean_ctor_get(v___x_3825_, 2);
v_auxDeclNGen_3829_ = lean_ctor_get(v___x_3825_, 3);
v_traceState_3830_ = lean_ctor_get(v___x_3825_, 4);
v_recordedDeps_3831_ = lean_ctor_get(v___x_3825_, 6);
v_messages_3832_ = lean_ctor_get(v___x_3825_, 7);
v_infoState_3833_ = lean_ctor_get(v___x_3825_, 8);
v_snapshotTasks_3834_ = lean_ctor_get(v___x_3825_, 9);
v_isSharedCheck_3888_ = !lean_is_exclusive(v___x_3825_);
if (v_isSharedCheck_3888_ == 0)
{
lean_object* v_unused_3889_; 
v_unused_3889_ = lean_ctor_get(v___x_3825_, 5);
lean_dec(v_unused_3889_);
v___x_3836_ = v___x_3825_;
v_isShared_3837_ = v_isSharedCheck_3888_;
goto v_resetjp_3835_;
}
else
{
lean_inc(v_snapshotTasks_3834_);
lean_inc(v_infoState_3833_);
lean_inc(v_messages_3832_);
lean_inc(v_recordedDeps_3831_);
lean_inc(v_traceState_3830_);
lean_inc(v_auxDeclNGen_3829_);
lean_inc(v_ngen_3828_);
lean_inc(v_nextMacroScope_3827_);
lean_inc(v_env_3826_);
lean_dec(v___x_3825_);
v___x_3836_ = lean_box(0);
v_isShared_3837_ = v_isSharedCheck_3888_;
goto v_resetjp_3835_;
}
v_resetjp_3835_:
{
lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3841_; 
v___x_3838_ = l_Lean_Environment_setExporting(v_env_3826_, v_isExporting_3812_);
v___x_3839_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1);
if (v_isShared_3837_ == 0)
{
lean_ctor_set(v___x_3836_, 5, v___x_3839_);
lean_ctor_set(v___x_3836_, 0, v___x_3838_);
v___x_3841_ = v___x_3836_;
goto v_reusejp_3840_;
}
else
{
lean_object* v_reuseFailAlloc_3887_; 
v_reuseFailAlloc_3887_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3887_, 0, v___x_3838_);
lean_ctor_set(v_reuseFailAlloc_3887_, 1, v_nextMacroScope_3827_);
lean_ctor_set(v_reuseFailAlloc_3887_, 2, v_ngen_3828_);
lean_ctor_set(v_reuseFailAlloc_3887_, 3, v_auxDeclNGen_3829_);
lean_ctor_set(v_reuseFailAlloc_3887_, 4, v_traceState_3830_);
lean_ctor_set(v_reuseFailAlloc_3887_, 5, v___x_3839_);
lean_ctor_set(v_reuseFailAlloc_3887_, 6, v_recordedDeps_3831_);
lean_ctor_set(v_reuseFailAlloc_3887_, 7, v_messages_3832_);
lean_ctor_set(v_reuseFailAlloc_3887_, 8, v_infoState_3833_);
lean_ctor_set(v_reuseFailAlloc_3887_, 9, v_snapshotTasks_3834_);
v___x_3841_ = v_reuseFailAlloc_3887_;
goto v_reusejp_3840_;
}
v_reusejp_3840_:
{
lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v_mctx_3844_; lean_object* v_zetaDeltaFVarIds_3845_; lean_object* v_postponed_3846_; lean_object* v_diag_3847_; lean_object* v___x_3849_; uint8_t v_isShared_3850_; uint8_t v_isSharedCheck_3885_; 
v___x_3842_ = lean_st_ref_put(v___y_3816_, v___x_3841_);
v___x_3843_ = lean_st_ref_take(v___y_3814_);
v_mctx_3844_ = lean_ctor_get(v___x_3843_, 0);
v_zetaDeltaFVarIds_3845_ = lean_ctor_get(v___x_3843_, 2);
v_postponed_3846_ = lean_ctor_get(v___x_3843_, 3);
v_diag_3847_ = lean_ctor_get(v___x_3843_, 4);
v_isSharedCheck_3885_ = !lean_is_exclusive(v___x_3843_);
if (v_isSharedCheck_3885_ == 0)
{
lean_object* v_unused_3886_; 
v_unused_3886_ = lean_ctor_get(v___x_3843_, 1);
lean_dec(v_unused_3886_);
v___x_3849_ = v___x_3843_;
v_isShared_3850_ = v_isSharedCheck_3885_;
goto v_resetjp_3848_;
}
else
{
lean_inc(v_diag_3847_);
lean_inc(v_postponed_3846_);
lean_inc(v_zetaDeltaFVarIds_3845_);
lean_inc(v_mctx_3844_);
lean_dec(v___x_3843_);
v___x_3849_ = lean_box(0);
v_isShared_3850_ = v_isSharedCheck_3885_;
goto v_resetjp_3848_;
}
v_resetjp_3848_:
{
lean_object* v___x_3851_; lean_object* v___x_3853_; 
v___x_3851_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7);
if (v_isShared_3850_ == 0)
{
lean_ctor_set(v___x_3849_, 1, v___x_3851_);
v___x_3853_ = v___x_3849_;
goto v_reusejp_3852_;
}
else
{
lean_object* v_reuseFailAlloc_3884_; 
v_reuseFailAlloc_3884_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3884_, 0, v_mctx_3844_);
lean_ctor_set(v_reuseFailAlloc_3884_, 1, v___x_3851_);
lean_ctor_set(v_reuseFailAlloc_3884_, 2, v_zetaDeltaFVarIds_3845_);
lean_ctor_set(v_reuseFailAlloc_3884_, 3, v_postponed_3846_);
lean_ctor_set(v_reuseFailAlloc_3884_, 4, v_diag_3847_);
v___x_3853_ = v_reuseFailAlloc_3884_;
goto v_reusejp_3852_;
}
v_reusejp_3852_:
{
lean_object* v___x_3854_; lean_object* v_r_3855_; 
v___x_3854_ = lean_st_ref_put(v___y_3814_, v___x_3853_);
lean_inc(v___y_3816_);
lean_inc_ref(v___y_3815_);
lean_inc(v___y_3814_);
lean_inc_ref(v___y_3813_);
v_r_3855_ = lean_apply_5(v_x_3811_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, lean_box(0));
if (lean_obj_tag(v_r_3855_) == 0)
{
lean_object* v_a_3856_; lean_object* v___x_3858_; uint8_t v_isShared_3859_; uint8_t v_isSharedCheck_3872_; 
v_a_3856_ = lean_ctor_get(v_r_3855_, 0);
v_isSharedCheck_3872_ = !lean_is_exclusive(v_r_3855_);
if (v_isSharedCheck_3872_ == 0)
{
v___x_3858_ = v_r_3855_;
v_isShared_3859_ = v_isSharedCheck_3872_;
goto v_resetjp_3857_;
}
else
{
lean_inc(v_a_3856_);
lean_dec(v_r_3855_);
v___x_3858_ = lean_box(0);
v_isShared_3859_ = v_isSharedCheck_3872_;
goto v_resetjp_3857_;
}
v_resetjp_3857_:
{
lean_object* v___x_3861_; 
lean_inc(v_a_3856_);
if (v_isShared_3859_ == 0)
{
lean_ctor_set_tag(v___x_3858_, 1);
v___x_3861_ = v___x_3858_;
goto v_reusejp_3860_;
}
else
{
lean_object* v_reuseFailAlloc_3871_; 
v_reuseFailAlloc_3871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3871_, 0, v_a_3856_);
v___x_3861_ = v_reuseFailAlloc_3871_;
goto v_reusejp_3860_;
}
v_reusejp_3860_:
{
lean_object* v___x_3862_; lean_object* v___x_3864_; uint8_t v_isShared_3865_; uint8_t v_isSharedCheck_3869_; 
v___x_3862_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(v___y_3816_, v_isExporting_3823_, v___x_3839_, v___y_3814_, v___x_3851_, v___x_3861_);
lean_dec_ref(v___x_3861_);
v_isSharedCheck_3869_ = !lean_is_exclusive(v___x_3862_);
if (v_isSharedCheck_3869_ == 0)
{
lean_object* v_unused_3870_; 
v_unused_3870_ = lean_ctor_get(v___x_3862_, 0);
lean_dec(v_unused_3870_);
v___x_3864_ = v___x_3862_;
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
else
{
lean_dec(v___x_3862_);
v___x_3864_ = lean_box(0);
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
v_resetjp_3863_:
{
lean_object* v___x_3867_; 
if (v_isShared_3865_ == 0)
{
lean_ctor_set(v___x_3864_, 0, v_a_3856_);
v___x_3867_ = v___x_3864_;
goto v_reusejp_3866_;
}
else
{
lean_object* v_reuseFailAlloc_3868_; 
v_reuseFailAlloc_3868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3868_, 0, v_a_3856_);
v___x_3867_ = v_reuseFailAlloc_3868_;
goto v_reusejp_3866_;
}
v_reusejp_3866_:
{
return v___x_3867_;
}
}
}
}
}
else
{
lean_object* v_a_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3877_; uint8_t v_isShared_3878_; uint8_t v_isSharedCheck_3882_; 
v_a_3873_ = lean_ctor_get(v_r_3855_, 0);
lean_inc(v_a_3873_);
lean_dec_ref_known(v_r_3855_, 1);
v___x_3874_ = lean_box(0);
v___x_3875_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(v___y_3816_, v_isExporting_3823_, v___x_3839_, v___y_3814_, v___x_3851_, v___x_3874_);
v_isSharedCheck_3882_ = !lean_is_exclusive(v___x_3875_);
if (v_isSharedCheck_3882_ == 0)
{
lean_object* v_unused_3883_; 
v_unused_3883_ = lean_ctor_get(v___x_3875_, 0);
lean_dec(v_unused_3883_);
v___x_3877_ = v___x_3875_;
v_isShared_3878_ = v_isSharedCheck_3882_;
goto v_resetjp_3876_;
}
else
{
lean_dec(v___x_3875_);
v___x_3877_ = lean_box(0);
v_isShared_3878_ = v_isSharedCheck_3882_;
goto v_resetjp_3876_;
}
v_resetjp_3876_:
{
lean_object* v___x_3880_; 
if (v_isShared_3878_ == 0)
{
lean_ctor_set_tag(v___x_3877_, 1);
lean_ctor_set(v___x_3877_, 0, v_a_3873_);
v___x_3880_ = v___x_3877_;
goto v_reusejp_3879_;
}
else
{
lean_object* v_reuseFailAlloc_3881_; 
v_reuseFailAlloc_3881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3881_, 0, v_a_3873_);
v___x_3880_ = v_reuseFailAlloc_3881_;
goto v_reusejp_3879_;
}
v_reusejp_3879_:
{
return v___x_3880_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___boxed(lean_object* v_x_3892_, lean_object* v_isExporting_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_){
_start:
{
uint8_t v_isExporting_boxed_3899_; lean_object* v_res_3900_; 
v_isExporting_boxed_3899_ = lean_unbox(v_isExporting_3893_);
v_res_3900_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(v_x_3892_, v_isExporting_boxed_3899_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_);
lean_dec(v___y_3897_);
lean_dec_ref(v___y_3896_);
lean_dec(v___y_3895_);
lean_dec_ref(v___y_3894_);
return v_res_3900_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_3901_; 
v___x_3901_ = l_instMonadEIO___redArg();
return v___x_3901_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3(lean_object* v_msg_3906_, lean_object* v___y_3907_, lean_object* v___y_3908_, lean_object* v___y_3909_, lean_object* v___y_3910_){
_start:
{
lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v_toApplicative_3914_; lean_object* v___x_3916_; uint8_t v_isShared_3917_; uint8_t v_isSharedCheck_3975_; 
v___x_3912_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0);
v___x_3913_ = l_StateRefT_x27_instMonad___redArg(v___x_3912_);
v_toApplicative_3914_ = lean_ctor_get(v___x_3913_, 0);
v_isSharedCheck_3975_ = !lean_is_exclusive(v___x_3913_);
if (v_isSharedCheck_3975_ == 0)
{
lean_object* v_unused_3976_; 
v_unused_3976_ = lean_ctor_get(v___x_3913_, 1);
lean_dec(v_unused_3976_);
v___x_3916_ = v___x_3913_;
v_isShared_3917_ = v_isSharedCheck_3975_;
goto v_resetjp_3915_;
}
else
{
lean_inc(v_toApplicative_3914_);
lean_dec(v___x_3913_);
v___x_3916_ = lean_box(0);
v_isShared_3917_ = v_isSharedCheck_3975_;
goto v_resetjp_3915_;
}
v_resetjp_3915_:
{
lean_object* v_toFunctor_3918_; lean_object* v_toSeq_3919_; lean_object* v_toSeqLeft_3920_; lean_object* v_toSeqRight_3921_; lean_object* v___x_3923_; uint8_t v_isShared_3924_; uint8_t v_isSharedCheck_3973_; 
v_toFunctor_3918_ = lean_ctor_get(v_toApplicative_3914_, 0);
v_toSeq_3919_ = lean_ctor_get(v_toApplicative_3914_, 2);
v_toSeqLeft_3920_ = lean_ctor_get(v_toApplicative_3914_, 3);
v_toSeqRight_3921_ = lean_ctor_get(v_toApplicative_3914_, 4);
v_isSharedCheck_3973_ = !lean_is_exclusive(v_toApplicative_3914_);
if (v_isSharedCheck_3973_ == 0)
{
lean_object* v_unused_3974_; 
v_unused_3974_ = lean_ctor_get(v_toApplicative_3914_, 1);
lean_dec(v_unused_3974_);
v___x_3923_ = v_toApplicative_3914_;
v_isShared_3924_ = v_isSharedCheck_3973_;
goto v_resetjp_3922_;
}
else
{
lean_inc(v_toSeqRight_3921_);
lean_inc(v_toSeqLeft_3920_);
lean_inc(v_toSeq_3919_);
lean_inc(v_toFunctor_3918_);
lean_dec(v_toApplicative_3914_);
v___x_3923_ = lean_box(0);
v_isShared_3924_ = v_isSharedCheck_3973_;
goto v_resetjp_3922_;
}
v_resetjp_3922_:
{
lean_object* v___f_3925_; lean_object* v___f_3926_; lean_object* v___f_3927_; lean_object* v___f_3928_; lean_object* v___x_3929_; lean_object* v___f_3930_; lean_object* v___f_3931_; lean_object* v___f_3932_; lean_object* v___x_3934_; 
v___f_3925_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__1));
v___f_3926_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__2));
lean_inc_ref(v_toFunctor_3918_);
v___f_3927_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3927_, 0, v_toFunctor_3918_);
v___f_3928_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3928_, 0, v_toFunctor_3918_);
v___x_3929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3929_, 0, v___f_3927_);
lean_ctor_set(v___x_3929_, 1, v___f_3928_);
v___f_3930_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3930_, 0, v_toSeqRight_3921_);
v___f_3931_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3931_, 0, v_toSeqLeft_3920_);
v___f_3932_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3932_, 0, v_toSeq_3919_);
if (v_isShared_3924_ == 0)
{
lean_ctor_set(v___x_3923_, 4, v___f_3930_);
lean_ctor_set(v___x_3923_, 3, v___f_3931_);
lean_ctor_set(v___x_3923_, 2, v___f_3932_);
lean_ctor_set(v___x_3923_, 1, v___f_3925_);
lean_ctor_set(v___x_3923_, 0, v___x_3929_);
v___x_3934_ = v___x_3923_;
goto v_reusejp_3933_;
}
else
{
lean_object* v_reuseFailAlloc_3972_; 
v_reuseFailAlloc_3972_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3972_, 0, v___x_3929_);
lean_ctor_set(v_reuseFailAlloc_3972_, 1, v___f_3925_);
lean_ctor_set(v_reuseFailAlloc_3972_, 2, v___f_3932_);
lean_ctor_set(v_reuseFailAlloc_3972_, 3, v___f_3931_);
lean_ctor_set(v_reuseFailAlloc_3972_, 4, v___f_3930_);
v___x_3934_ = v_reuseFailAlloc_3972_;
goto v_reusejp_3933_;
}
v_reusejp_3933_:
{
lean_object* v___x_3936_; 
if (v_isShared_3917_ == 0)
{
lean_ctor_set(v___x_3916_, 1, v___f_3926_);
lean_ctor_set(v___x_3916_, 0, v___x_3934_);
v___x_3936_ = v___x_3916_;
goto v_reusejp_3935_;
}
else
{
lean_object* v_reuseFailAlloc_3971_; 
v_reuseFailAlloc_3971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3971_, 0, v___x_3934_);
lean_ctor_set(v_reuseFailAlloc_3971_, 1, v___f_3926_);
v___x_3936_ = v_reuseFailAlloc_3971_;
goto v_reusejp_3935_;
}
v_reusejp_3935_:
{
lean_object* v___x_3937_; lean_object* v_toApplicative_3938_; lean_object* v___x_3940_; uint8_t v_isShared_3941_; uint8_t v_isSharedCheck_3969_; 
v___x_3937_ = l_StateRefT_x27_instMonad___redArg(v___x_3936_);
v_toApplicative_3938_ = lean_ctor_get(v___x_3937_, 0);
v_isSharedCheck_3969_ = !lean_is_exclusive(v___x_3937_);
if (v_isSharedCheck_3969_ == 0)
{
lean_object* v_unused_3970_; 
v_unused_3970_ = lean_ctor_get(v___x_3937_, 1);
lean_dec(v_unused_3970_);
v___x_3940_ = v___x_3937_;
v_isShared_3941_ = v_isSharedCheck_3969_;
goto v_resetjp_3939_;
}
else
{
lean_inc(v_toApplicative_3938_);
lean_dec(v___x_3937_);
v___x_3940_ = lean_box(0);
v_isShared_3941_ = v_isSharedCheck_3969_;
goto v_resetjp_3939_;
}
v_resetjp_3939_:
{
lean_object* v_toFunctor_3942_; lean_object* v_toSeq_3943_; lean_object* v_toSeqLeft_3944_; lean_object* v_toSeqRight_3945_; lean_object* v___x_3947_; uint8_t v_isShared_3948_; uint8_t v_isSharedCheck_3967_; 
v_toFunctor_3942_ = lean_ctor_get(v_toApplicative_3938_, 0);
v_toSeq_3943_ = lean_ctor_get(v_toApplicative_3938_, 2);
v_toSeqLeft_3944_ = lean_ctor_get(v_toApplicative_3938_, 3);
v_toSeqRight_3945_ = lean_ctor_get(v_toApplicative_3938_, 4);
v_isSharedCheck_3967_ = !lean_is_exclusive(v_toApplicative_3938_);
if (v_isSharedCheck_3967_ == 0)
{
lean_object* v_unused_3968_; 
v_unused_3968_ = lean_ctor_get(v_toApplicative_3938_, 1);
lean_dec(v_unused_3968_);
v___x_3947_ = v_toApplicative_3938_;
v_isShared_3948_ = v_isSharedCheck_3967_;
goto v_resetjp_3946_;
}
else
{
lean_inc(v_toSeqRight_3945_);
lean_inc(v_toSeqLeft_3944_);
lean_inc(v_toSeq_3943_);
lean_inc(v_toFunctor_3942_);
lean_dec(v_toApplicative_3938_);
v___x_3947_ = lean_box(0);
v_isShared_3948_ = v_isSharedCheck_3967_;
goto v_resetjp_3946_;
}
v_resetjp_3946_:
{
lean_object* v___f_3949_; lean_object* v___f_3950_; lean_object* v___f_3951_; lean_object* v___f_3952_; lean_object* v___x_3953_; lean_object* v___f_3954_; lean_object* v___f_3955_; lean_object* v___f_3956_; lean_object* v___x_3958_; 
v___f_3949_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__3));
v___f_3950_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__4));
lean_inc_ref(v_toFunctor_3942_);
v___f_3951_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3951_, 0, v_toFunctor_3942_);
v___f_3952_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3952_, 0, v_toFunctor_3942_);
v___x_3953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3953_, 0, v___f_3951_);
lean_ctor_set(v___x_3953_, 1, v___f_3952_);
v___f_3954_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3954_, 0, v_toSeqRight_3945_);
v___f_3955_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3955_, 0, v_toSeqLeft_3944_);
v___f_3956_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3956_, 0, v_toSeq_3943_);
if (v_isShared_3948_ == 0)
{
lean_ctor_set(v___x_3947_, 4, v___f_3954_);
lean_ctor_set(v___x_3947_, 3, v___f_3955_);
lean_ctor_set(v___x_3947_, 2, v___f_3956_);
lean_ctor_set(v___x_3947_, 1, v___f_3949_);
lean_ctor_set(v___x_3947_, 0, v___x_3953_);
v___x_3958_ = v___x_3947_;
goto v_reusejp_3957_;
}
else
{
lean_object* v_reuseFailAlloc_3966_; 
v_reuseFailAlloc_3966_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3966_, 0, v___x_3953_);
lean_ctor_set(v_reuseFailAlloc_3966_, 1, v___f_3949_);
lean_ctor_set(v_reuseFailAlloc_3966_, 2, v___f_3956_);
lean_ctor_set(v_reuseFailAlloc_3966_, 3, v___f_3955_);
lean_ctor_set(v_reuseFailAlloc_3966_, 4, v___f_3954_);
v___x_3958_ = v_reuseFailAlloc_3966_;
goto v_reusejp_3957_;
}
v_reusejp_3957_:
{
lean_object* v___x_3960_; 
if (v_isShared_3941_ == 0)
{
lean_ctor_set(v___x_3940_, 1, v___f_3950_);
lean_ctor_set(v___x_3940_, 0, v___x_3958_);
v___x_3960_ = v___x_3940_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_3965_; 
v_reuseFailAlloc_3965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3965_, 0, v___x_3958_);
lean_ctor_set(v_reuseFailAlloc_3965_, 1, v___f_3950_);
v___x_3960_ = v_reuseFailAlloc_3965_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_17703__overap_3963_; lean_object* v___x_3964_; 
v___x_3961_ = lean_box(0);
v___x_3962_ = l_instInhabitedOfMonad___redArg(v___x_3960_, v___x_3961_);
v___x_17703__overap_3963_ = lean_panic_fn_borrowed(v___x_3962_, v_msg_3906_);
lean_dec(v___x_3962_);
lean_inc(v___y_3910_);
lean_inc_ref(v___y_3909_);
lean_inc(v___y_3908_);
lean_inc_ref(v___y_3907_);
v___x_3964_ = lean_apply_5(v___x_17703__overap_3963_, v___y_3907_, v___y_3908_, v___y_3909_, v___y_3910_, lean_box(0));
return v___x_3964_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___boxed(lean_object* v_msg_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_){
_start:
{
lean_object* v_res_3983_; 
v_res_3983_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3(v_msg_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_);
lean_dec(v___y_3981_);
lean_dec_ref(v___y_3980_);
lean_dec(v___y_3979_);
lean_dec_ref(v___y_3978_);
return v_res_3983_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1(void){
_start:
{
lean_object* v___x_3985_; lean_object* v___x_3986_; 
v___x_3985_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__0));
v___x_3986_ = l_Lean_stringToMessageData(v___x_3985_);
return v___x_3986_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5(void){
_start:
{
lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; 
v___x_3990_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__4));
v___x_3991_ = lean_unsigned_to_nat(11u);
v___x_3992_ = lean_unsigned_to_nat(122u);
v___x_3993_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__3));
v___x_3994_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__2));
v___x_3995_ = l_mkPanicMessageWithDecl(v___x_3994_, v___x_3993_, v___x_3992_, v___x_3991_, v___x_3990_);
return v___x_3995_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2(lean_object* v_constName_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_){
_start:
{
lean_object* v___x_4010_; lean_object* v_env_4011_; uint8_t v___x_4012_; lean_object* v___x_4013_; 
v___x_4010_ = lean_st_ref_get(v___y_4000_);
v_env_4011_ = lean_ctor_get(v___x_4010_, 0);
lean_inc_ref(v_env_4011_);
lean_dec(v___x_4010_);
v___x_4012_ = 0;
v___x_4013_ = l_Lean_Environment_findAsync_x3f(v_env_4011_, v_constName_3996_, v___x_4012_);
lean_dec_ref(v_env_4011_);
if (lean_obj_tag(v___x_4013_) == 1)
{
lean_object* v_val_4014_; uint8_t v_kind_4015_; 
v_val_4014_ = lean_ctor_get(v___x_4013_, 0);
lean_inc(v_val_4014_);
lean_dec_ref_known(v___x_4013_, 1);
v_kind_4015_ = lean_ctor_get_uint8(v_val_4014_, sizeof(void*)*3);
if (v_kind_4015_ == 6)
{
lean_object* v___x_4016_; 
v___x_4016_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_4014_);
if (lean_obj_tag(v___x_4016_) == 6)
{
lean_object* v_val_4017_; lean_object* v___x_4019_; uint8_t v_isShared_4020_; uint8_t v_isSharedCheck_4024_; 
lean_dec(v_constName_3996_);
v_val_4017_ = lean_ctor_get(v___x_4016_, 0);
v_isSharedCheck_4024_ = !lean_is_exclusive(v___x_4016_);
if (v_isSharedCheck_4024_ == 0)
{
v___x_4019_ = v___x_4016_;
v_isShared_4020_ = v_isSharedCheck_4024_;
goto v_resetjp_4018_;
}
else
{
lean_inc(v_val_4017_);
lean_dec(v___x_4016_);
v___x_4019_ = lean_box(0);
v_isShared_4020_ = v_isSharedCheck_4024_;
goto v_resetjp_4018_;
}
v_resetjp_4018_:
{
lean_object* v___x_4022_; 
if (v_isShared_4020_ == 0)
{
lean_ctor_set_tag(v___x_4019_, 0);
v___x_4022_ = v___x_4019_;
goto v_reusejp_4021_;
}
else
{
lean_object* v_reuseFailAlloc_4023_; 
v_reuseFailAlloc_4023_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4023_, 0, v_val_4017_);
v___x_4022_ = v_reuseFailAlloc_4023_;
goto v_reusejp_4021_;
}
v_reusejp_4021_:
{
return v___x_4022_;
}
}
}
else
{
lean_object* v___x_4025_; lean_object* v___x_4026_; 
lean_dec_ref(v___x_4016_);
v___x_4025_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5);
v___x_4026_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3(v___x_4025_, v___y_3997_, v___y_3998_, v___y_3999_, v___y_4000_);
if (lean_obj_tag(v___x_4026_) == 0)
{
lean_object* v_a_4027_; lean_object* v___x_4029_; uint8_t v_isShared_4030_; uint8_t v_isSharedCheck_4035_; 
v_a_4027_ = lean_ctor_get(v___x_4026_, 0);
v_isSharedCheck_4035_ = !lean_is_exclusive(v___x_4026_);
if (v_isSharedCheck_4035_ == 0)
{
v___x_4029_ = v___x_4026_;
v_isShared_4030_ = v_isSharedCheck_4035_;
goto v_resetjp_4028_;
}
else
{
lean_inc(v_a_4027_);
lean_dec(v___x_4026_);
v___x_4029_ = lean_box(0);
v_isShared_4030_ = v_isSharedCheck_4035_;
goto v_resetjp_4028_;
}
v_resetjp_4028_:
{
if (lean_obj_tag(v_a_4027_) == 0)
{
lean_del_object(v___x_4029_);
goto v___jp_4002_;
}
else
{
lean_object* v_val_4031_; lean_object* v___x_4033_; 
lean_dec(v_constName_3996_);
v_val_4031_ = lean_ctor_get(v_a_4027_, 0);
lean_inc(v_val_4031_);
lean_dec_ref_known(v_a_4027_, 1);
if (v_isShared_4030_ == 0)
{
lean_ctor_set(v___x_4029_, 0, v_val_4031_);
v___x_4033_ = v___x_4029_;
goto v_reusejp_4032_;
}
else
{
lean_object* v_reuseFailAlloc_4034_; 
v_reuseFailAlloc_4034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4034_, 0, v_val_4031_);
v___x_4033_ = v_reuseFailAlloc_4034_;
goto v_reusejp_4032_;
}
v_reusejp_4032_:
{
return v___x_4033_;
}
}
}
}
else
{
lean_object* v_a_4036_; lean_object* v___x_4038_; uint8_t v_isShared_4039_; uint8_t v_isSharedCheck_4043_; 
lean_dec(v_constName_3996_);
v_a_4036_ = lean_ctor_get(v___x_4026_, 0);
v_isSharedCheck_4043_ = !lean_is_exclusive(v___x_4026_);
if (v_isSharedCheck_4043_ == 0)
{
v___x_4038_ = v___x_4026_;
v_isShared_4039_ = v_isSharedCheck_4043_;
goto v_resetjp_4037_;
}
else
{
lean_inc(v_a_4036_);
lean_dec(v___x_4026_);
v___x_4038_ = lean_box(0);
v_isShared_4039_ = v_isSharedCheck_4043_;
goto v_resetjp_4037_;
}
v_resetjp_4037_:
{
lean_object* v___x_4041_; 
if (v_isShared_4039_ == 0)
{
v___x_4041_ = v___x_4038_;
goto v_reusejp_4040_;
}
else
{
lean_object* v_reuseFailAlloc_4042_; 
v_reuseFailAlloc_4042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4042_, 0, v_a_4036_);
v___x_4041_ = v_reuseFailAlloc_4042_;
goto v_reusejp_4040_;
}
v_reusejp_4040_:
{
return v___x_4041_;
}
}
}
}
}
else
{
lean_dec(v_val_4014_);
goto v___jp_4002_;
}
}
else
{
lean_dec(v___x_4013_);
goto v___jp_4002_;
}
v___jp_4002_:
{
lean_object* v___x_4003_; uint8_t v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; 
v___x_4003_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_4004_ = 0;
v___x_4005_ = l_Lean_MessageData_ofConstName(v_constName_3996_, v___x_4004_);
v___x_4006_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4006_, 0, v___x_4003_);
lean_ctor_set(v___x_4006_, 1, v___x_4005_);
v___x_4007_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1);
v___x_4008_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4008_, 0, v___x_4006_);
lean_ctor_set(v___x_4008_, 1, v___x_4007_);
v___x_4009_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_4008_, v___y_3997_, v___y_3998_, v___y_3999_, v___y_4000_);
return v___x_4009_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___boxed(lean_object* v_constName_4044_, lean_object* v___y_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_){
_start:
{
lean_object* v_res_4050_; 
v_res_4050_ = l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2(v_constName_4044_, v___y_4045_, v___y_4046_, v___y_4047_, v___y_4048_);
lean_dec(v___y_4048_);
lean_dec_ref(v___y_4047_);
lean_dec(v___y_4046_);
lean_dec_ref(v___y_4045_);
return v_res_4050_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0(lean_object* v_head_4051_, lean_object* v___x_4052_, lean_object* v___x_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_){
_start:
{
lean_object* v___x_4059_; 
v___x_4059_ = l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2(v_head_4051_, v___y_4054_, v___y_4055_, v___y_4056_, v___y_4057_);
if (lean_obj_tag(v___x_4059_) == 0)
{
lean_object* v_a_4060_; lean_object* v___x_4062_; uint8_t v_isShared_4063_; uint8_t v_isSharedCheck_4070_; 
v_a_4060_ = lean_ctor_get(v___x_4059_, 0);
v_isSharedCheck_4070_ = !lean_is_exclusive(v___x_4059_);
if (v_isSharedCheck_4070_ == 0)
{
v___x_4062_ = v___x_4059_;
v_isShared_4063_ = v_isSharedCheck_4070_;
goto v_resetjp_4061_;
}
else
{
lean_inc(v_a_4060_);
lean_dec(v___x_4059_);
v___x_4062_ = lean_box(0);
v_isShared_4063_ = v_isSharedCheck_4070_;
goto v_resetjp_4061_;
}
v_resetjp_4061_:
{
lean_object* v_numFields_4064_; uint8_t v___x_4065_; 
v_numFields_4064_ = lean_ctor_get(v_a_4060_, 4);
v___x_4065_ = lean_nat_dec_lt(v___x_4052_, v_numFields_4064_);
if (v___x_4065_ == 0)
{
lean_object* v___x_4067_; 
lean_dec(v_a_4060_);
if (v_isShared_4063_ == 0)
{
lean_ctor_set(v___x_4062_, 0, v___x_4053_);
v___x_4067_ = v___x_4062_;
goto v_reusejp_4066_;
}
else
{
lean_object* v_reuseFailAlloc_4068_; 
v_reuseFailAlloc_4068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4068_, 0, v___x_4053_);
v___x_4067_ = v_reuseFailAlloc_4068_;
goto v_reusejp_4066_;
}
v_reusejp_4066_:
{
return v___x_4067_;
}
}
else
{
lean_object* v___x_4069_; 
lean_del_object(v___x_4062_);
v___x_4069_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor(v_a_4060_, v___y_4054_, v___y_4055_, v___y_4056_, v___y_4057_);
return v___x_4069_;
}
}
}
else
{
lean_object* v_a_4071_; lean_object* v___x_4073_; uint8_t v_isShared_4074_; uint8_t v_isSharedCheck_4078_; 
v_a_4071_ = lean_ctor_get(v___x_4059_, 0);
v_isSharedCheck_4078_ = !lean_is_exclusive(v___x_4059_);
if (v_isSharedCheck_4078_ == 0)
{
v___x_4073_ = v___x_4059_;
v_isShared_4074_ = v_isSharedCheck_4078_;
goto v_resetjp_4072_;
}
else
{
lean_inc(v_a_4071_);
lean_dec(v___x_4059_);
v___x_4073_ = lean_box(0);
v_isShared_4074_ = v_isSharedCheck_4078_;
goto v_resetjp_4072_;
}
v_resetjp_4072_:
{
lean_object* v___x_4076_; 
if (v_isShared_4074_ == 0)
{
v___x_4076_ = v___x_4073_;
goto v_reusejp_4075_;
}
else
{
lean_object* v_reuseFailAlloc_4077_; 
v_reuseFailAlloc_4077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4077_, 0, v_a_4071_);
v___x_4076_ = v_reuseFailAlloc_4077_;
goto v_reusejp_4075_;
}
v_reusejp_4075_:
{
return v___x_4076_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0___boxed(lean_object* v_head_4079_, lean_object* v___x_4080_, lean_object* v___x_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_){
_start:
{
lean_object* v_res_4087_; 
v_res_4087_ = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0(v_head_4079_, v___x_4080_, v___x_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_);
lean_dec(v___y_4085_);
lean_dec_ref(v___y_4084_);
lean_dec(v___y_4083_);
lean_dec_ref(v___y_4082_);
lean_dec(v___x_4080_);
return v_res_4087_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(uint8_t v_a_4088_, uint8_t v___x_4089_, lean_object* v_as_x27_4090_, lean_object* v_b_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_){
_start:
{
if (lean_obj_tag(v_as_x27_4090_) == 0)
{
lean_object* v___x_4097_; 
v___x_4097_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4097_, 0, v_b_4091_);
return v___x_4097_;
}
else
{
lean_object* v_head_4098_; lean_object* v_tail_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___f_4102_; uint8_t v___y_4104_; uint8_t v___x_4107_; 
v_head_4098_ = lean_ctor_get(v_as_x27_4090_, 0);
v_tail_4099_ = lean_ctor_get(v_as_x27_4090_, 1);
v___x_4100_ = lean_unsigned_to_nat(0u);
v___x_4101_ = lean_box(0);
lean_inc(v_head_4098_);
v___f_4102_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4102_, 0, v_head_4098_);
lean_closure_set(v___f_4102_, 1, v___x_4100_);
lean_closure_set(v___f_4102_, 2, v___x_4101_);
v___x_4107_ = l_Lean_isPrivateName(v_head_4098_);
if (v___x_4107_ == 0)
{
v___y_4104_ = v_a_4088_;
goto v___jp_4103_;
}
else
{
v___y_4104_ = v___x_4089_;
goto v___jp_4103_;
}
v___jp_4103_:
{
lean_object* v___x_4105_; 
v___x_4105_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(v___f_4102_, v___y_4104_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_);
if (lean_obj_tag(v___x_4105_) == 0)
{
lean_dec_ref_known(v___x_4105_, 1);
v_as_x27_4090_ = v_tail_4099_;
v_b_4091_ = v___x_4101_;
goto _start;
}
else
{
return v___x_4105_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___boxed(lean_object* v_a_4108_, lean_object* v___x_4109_, lean_object* v_as_x27_4110_, lean_object* v_b_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_, lean_object* v___y_4116_){
_start:
{
uint8_t v_a_20708__boxed_4117_; uint8_t v___x_20709__boxed_4118_; lean_object* v_res_4119_; 
v_a_20708__boxed_4117_ = lean_unbox(v_a_4108_);
v___x_20709__boxed_4118_ = lean_unbox(v___x_4109_);
v_res_4119_ = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(v_a_20708__boxed_4117_, v___x_20709__boxed_4118_, v_as_x27_4110_, v_b_4111_, v___y_4112_, v___y_4113_, v___y_4114_, v___y_4115_);
lean_dec(v___y_4115_);
lean_dec_ref(v___y_4114_);
lean_dec(v___y_4113_);
lean_dec_ref(v___y_4112_);
lean_dec(v_as_x27_4110_);
return v_res_4119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__1(uint8_t v_a_4120_, uint8_t v_isUnsafe_4121_, lean_object* v_ctors_4122_, lean_object* v___x_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_){
_start:
{
lean_object* v___x_4129_; 
v___x_4129_ = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(v_a_4120_, v_isUnsafe_4121_, v_ctors_4122_, v___x_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_);
if (lean_obj_tag(v___x_4129_) == 0)
{
lean_object* v___x_4131_; uint8_t v_isShared_4132_; uint8_t v_isSharedCheck_4136_; 
v_isSharedCheck_4136_ = !lean_is_exclusive(v___x_4129_);
if (v_isSharedCheck_4136_ == 0)
{
lean_object* v_unused_4137_; 
v_unused_4137_ = lean_ctor_get(v___x_4129_, 0);
lean_dec(v_unused_4137_);
v___x_4131_ = v___x_4129_;
v_isShared_4132_ = v_isSharedCheck_4136_;
goto v_resetjp_4130_;
}
else
{
lean_dec(v___x_4129_);
v___x_4131_ = lean_box(0);
v_isShared_4132_ = v_isSharedCheck_4136_;
goto v_resetjp_4130_;
}
v_resetjp_4130_:
{
lean_object* v___x_4134_; 
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 0, v___x_4123_);
v___x_4134_ = v___x_4131_;
goto v_reusejp_4133_;
}
else
{
lean_object* v_reuseFailAlloc_4135_; 
v_reuseFailAlloc_4135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4135_, 0, v___x_4123_);
v___x_4134_ = v_reuseFailAlloc_4135_;
goto v_reusejp_4133_;
}
v_reusejp_4133_:
{
return v___x_4134_;
}
}
}
else
{
return v___x_4129_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed(lean_object* v_a_4138_, lean_object* v_isUnsafe_4139_, lean_object* v_ctors_4140_, lean_object* v___x_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_){
_start:
{
uint8_t v_a_20753__boxed_4147_; uint8_t v_isUnsafe_boxed_4148_; lean_object* v_res_4149_; 
v_a_20753__boxed_4147_ = lean_unbox(v_a_4138_);
v_isUnsafe_boxed_4148_ = lean_unbox(v_isUnsafe_4139_);
v_res_4149_ = l_Lean_Meta_mkInjectiveTheorems___lam__1(v_a_20753__boxed_4147_, v_isUnsafe_boxed_4148_, v_ctors_4140_, v___x_4141_, v___y_4142_, v___y_4143_, v___y_4144_, v___y_4145_);
lean_dec(v___y_4145_);
lean_dec_ref(v___y_4144_);
lean_dec(v___y_4143_);
lean_dec_ref(v___y_4142_);
lean_dec(v_ctors_4140_);
return v_res_4149_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1(void){
_start:
{
lean_object* v___x_4151_; lean_object* v___x_4152_; 
v___x_4151_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__0));
v___x_4152_ = l_Lean_stringToMessageData(v___x_4151_);
return v___x_4152_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(lean_object* v_constName_4153_, lean_object* v___y_4154_, lean_object* v___y_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_){
_start:
{
lean_object* v___x_4159_; lean_object* v_env_4160_; lean_object* v___x_4161_; 
v___x_4159_ = lean_st_ref_get(v___y_4157_);
v_env_4160_ = lean_ctor_get(v___x_4159_, 0);
lean_inc_ref(v_env_4160_);
lean_dec(v___x_4159_);
v___x_4161_ = l_Lean_isInductiveCore_x3f(v_env_4160_, v_constName_4153_);
lean_dec_ref(v_env_4160_);
if (lean_obj_tag(v___x_4161_) == 0)
{
lean_object* v___x_4162_; uint8_t v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; 
v___x_4162_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_4163_ = 0;
v___x_4164_ = l_Lean_MessageData_ofConstName(v_constName_4153_, v___x_4163_);
v___x_4165_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4165_, 0, v___x_4162_);
lean_ctor_set(v___x_4165_, 1, v___x_4164_);
v___x_4166_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1);
v___x_4167_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4167_, 0, v___x_4165_);
lean_ctor_set(v___x_4167_, 1, v___x_4166_);
v___x_4168_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_4167_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_);
return v___x_4168_;
}
else
{
lean_object* v_val_4169_; lean_object* v___x_4171_; uint8_t v_isShared_4172_; uint8_t v_isSharedCheck_4176_; 
lean_dec(v_constName_4153_);
v_val_4169_ = lean_ctor_get(v___x_4161_, 0);
v_isSharedCheck_4176_ = !lean_is_exclusive(v___x_4161_);
if (v_isSharedCheck_4176_ == 0)
{
v___x_4171_ = v___x_4161_;
v_isShared_4172_ = v_isSharedCheck_4176_;
goto v_resetjp_4170_;
}
else
{
lean_inc(v_val_4169_);
lean_dec(v___x_4161_);
v___x_4171_ = lean_box(0);
v_isShared_4172_ = v_isSharedCheck_4176_;
goto v_resetjp_4170_;
}
v_resetjp_4170_:
{
lean_object* v___x_4174_; 
if (v_isShared_4172_ == 0)
{
lean_ctor_set_tag(v___x_4171_, 0);
v___x_4174_ = v___x_4171_;
goto v_reusejp_4173_;
}
else
{
lean_object* v_reuseFailAlloc_4175_; 
v_reuseFailAlloc_4175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4175_, 0, v_val_4169_);
v___x_4174_ = v_reuseFailAlloc_4175_;
goto v_reusejp_4173_;
}
v_reusejp_4173_:
{
return v___x_4174_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___boxed(lean_object* v_constName_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_){
_start:
{
lean_object* v_res_4183_; 
v_res_4183_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_constName_4177_, v___y_4178_, v___y_4179_, v___y_4180_, v___y_4181_);
lean_dec(v___y_4181_);
lean_dec_ref(v___y_4180_);
lean_dec(v___y_4179_);
lean_dec_ref(v___y_4178_);
return v_res_4183_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0(void){
_start:
{
lean_object* v___x_4184_; lean_object* v___x_4185_; 
v___x_4184_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_4185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4185_, 0, v___x_4184_);
return v___x_4185_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1(void){
_start:
{
lean_object* v___x_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; 
v___x_4186_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0);
v___x_4187_ = lean_unsigned_to_nat(0u);
v___x_4188_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_4188_, 0, v___x_4187_);
lean_ctor_set(v___x_4188_, 1, v___x_4187_);
lean_ctor_set(v___x_4188_, 2, v___x_4187_);
lean_ctor_set(v___x_4188_, 3, v___x_4187_);
lean_ctor_set(v___x_4188_, 4, v___x_4186_);
lean_ctor_set(v___x_4188_, 5, v___x_4186_);
lean_ctor_set(v___x_4188_, 6, v___x_4186_);
lean_ctor_set(v___x_4188_, 7, v___x_4186_);
lean_ctor_set(v___x_4188_, 8, v___x_4186_);
lean_ctor_set(v___x_4188_, 9, v___x_4186_);
lean_ctor_set(v___x_4188_, 10, v___x_4186_);
return v___x_4188_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2(void){
_start:
{
lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; 
v___x_4189_ = lean_unsigned_to_nat(32u);
v___x_4190_ = lean_mk_empty_array_with_capacity(v___x_4189_);
v___x_4191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4191_, 0, v___x_4190_);
return v___x_4191_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3(void){
_start:
{
size_t v___x_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; lean_object* v___x_4197_; 
v___x_4192_ = ((size_t)5ULL);
v___x_4193_ = lean_unsigned_to_nat(0u);
v___x_4194_ = lean_unsigned_to_nat(32u);
v___x_4195_ = lean_mk_empty_array_with_capacity(v___x_4194_);
v___x_4196_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2);
v___x_4197_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4197_, 0, v___x_4196_);
lean_ctor_set(v___x_4197_, 1, v___x_4195_);
lean_ctor_set(v___x_4197_, 2, v___x_4193_);
lean_ctor_set(v___x_4197_, 3, v___x_4193_);
lean_ctor_set_usize(v___x_4197_, 4, v___x_4192_);
return v___x_4197_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4(void){
_start:
{
lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; lean_object* v___x_4201_; 
v___x_4198_ = lean_box(1);
v___x_4199_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3);
v___x_4200_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0);
v___x_4201_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4201_, 0, v___x_4200_);
lean_ctor_set(v___x_4201_, 1, v___x_4199_);
lean_ctor_set(v___x_4201_, 2, v___x_4198_);
return v___x_4201_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6(void){
_start:
{
lean_object* v___x_4203_; lean_object* v___x_4204_; 
v___x_4203_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__5));
v___x_4204_ = l_Lean_stringToMessageData(v___x_4203_);
return v___x_4204_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8(void){
_start:
{
lean_object* v___x_4206_; lean_object* v___x_4207_; 
v___x_4206_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__7));
v___x_4207_ = l_Lean_stringToMessageData(v___x_4206_);
return v___x_4207_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10(void){
_start:
{
lean_object* v___x_4209_; lean_object* v___x_4210_; 
v___x_4209_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__9));
v___x_4210_ = l_Lean_stringToMessageData(v___x_4209_);
return v___x_4210_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12(void){
_start:
{
lean_object* v___x_4212_; lean_object* v___x_4213_; 
v___x_4212_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__11));
v___x_4213_ = l_Lean_stringToMessageData(v___x_4212_);
return v___x_4213_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14(void){
_start:
{
lean_object* v___x_4215_; lean_object* v___x_4216_; 
v___x_4215_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__13));
v___x_4216_ = l_Lean_stringToMessageData(v___x_4215_);
return v___x_4216_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16(void){
_start:
{
lean_object* v___x_4218_; lean_object* v___x_4219_; 
v___x_4218_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__15));
v___x_4219_ = l_Lean_stringToMessageData(v___x_4218_);
return v___x_4219_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18(void){
_start:
{
lean_object* v___x_4221_; lean_object* v___x_4222_; 
v___x_4221_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__17));
v___x_4222_ = l_Lean_stringToMessageData(v___x_4221_);
return v___x_4222_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20(void){
_start:
{
lean_object* v___x_4224_; lean_object* v___x_4225_; 
v___x_4224_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__19));
v___x_4225_ = l_Lean_stringToMessageData(v___x_4224_);
return v___x_4225_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22(void){
_start:
{
lean_object* v___x_4227_; lean_object* v___x_4228_; 
v___x_4227_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__21));
v___x_4228_ = l_Lean_stringToMessageData(v___x_4227_);
return v___x_4228_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24(void){
_start:
{
lean_object* v___x_4230_; lean_object* v___x_4231_; 
v___x_4230_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__23));
v___x_4231_ = l_Lean_stringToMessageData(v___x_4230_);
return v___x_4231_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26(void){
_start:
{
lean_object* v___x_4233_; lean_object* v___x_4234_; 
v___x_4233_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__25));
v___x_4234_ = l_Lean_stringToMessageData(v___x_4233_);
return v___x_4234_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(lean_object* v_msg_4235_, lean_object* v_declHint_4236_, lean_object* v___y_4237_){
_start:
{
lean_object* v___x_4239_; lean_object* v___x_4240_; lean_object* v_env_4241_; uint8_t v___x_4242_; 
v___x_4239_ = lean_box(0);
v___x_4240_ = lean_st_ref_get(v___y_4237_);
v_env_4241_ = lean_ctor_get(v___x_4240_, 0);
lean_inc_ref(v_env_4241_);
lean_dec(v___x_4240_);
v___x_4242_ = l_Lean_Name_isAnonymous(v_declHint_4236_);
if (v___x_4242_ == 0)
{
uint8_t v_isExporting_4243_; 
v_isExporting_4243_ = lean_ctor_get_uint8(v_env_4241_, sizeof(void*)*13);
if (v_isExporting_4243_ == 0)
{
lean_object* v___x_4244_; 
lean_dec_ref(v_env_4241_);
lean_dec(v_declHint_4236_);
v___x_4244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4244_, 0, v_msg_4235_);
return v___x_4244_;
}
else
{
lean_object* v___x_4245_; uint8_t v___x_4246_; 
lean_inc_ref(v_env_4241_);
v___x_4245_ = l_Lean_Environment_setExporting(v_env_4241_, v___x_4242_);
v___x_4246_ = l_Lean_Environment_contains(v___x_4245_, v_declHint_4236_, v_isExporting_4243_);
if (v___x_4246_ == 0)
{
lean_object* v___x_4247_; 
lean_dec_ref(v___x_4245_);
lean_dec_ref(v_env_4241_);
lean_dec(v_declHint_4236_);
v___x_4247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4247_, 0, v_msg_4235_);
return v___x_4247_;
}
else
{
lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v_c_4253_; lean_object* v___x_4254_; 
v___x_4248_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1);
v___x_4249_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4);
v___x_4250_ = l_Lean_Options_empty;
lean_inc_ref(v___x_4245_);
v___x_4251_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4251_, 0, v___x_4245_);
lean_ctor_set(v___x_4251_, 1, v___x_4248_);
lean_ctor_set(v___x_4251_, 2, v___x_4249_);
lean_ctor_set(v___x_4251_, 3, v___x_4250_);
lean_inc(v_declHint_4236_);
v___x_4252_ = l_Lean_MessageData_ofConstName(v_declHint_4236_, v___x_4242_);
v_c_4253_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_4253_, 0, v___x_4251_);
lean_ctor_set(v_c_4253_, 1, v___x_4252_);
v___x_4254_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_4245_, v_declHint_4236_);
lean_dec_ref(v___x_4245_);
if (lean_obj_tag(v___x_4254_) == 0)
{
lean_object* v___x_4255_; lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; 
lean_dec_ref(v_env_4241_);
lean_dec(v_declHint_4236_);
v___x_4255_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_4256_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4256_, 0, v___x_4255_);
lean_ctor_set(v___x_4256_, 1, v_c_4253_);
v___x_4257_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8);
v___x_4258_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4258_, 0, v___x_4256_);
lean_ctor_set(v___x_4258_, 1, v___x_4257_);
v___x_4259_ = l_Lean_MessageData_note(v___x_4258_);
v___x_4260_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4260_, 0, v_msg_4235_);
lean_ctor_set(v___x_4260_, 1, v___x_4259_);
v___x_4261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4261_, 0, v___x_4260_);
return v___x_4261_;
}
else
{
lean_object* v_val_4262_; lean_object* v___x_4264_; uint8_t v_isShared_4265_; uint8_t v_isSharedCheck_4315_; 
v_val_4262_ = lean_ctor_get(v___x_4254_, 0);
v_isSharedCheck_4315_ = !lean_is_exclusive(v___x_4254_);
if (v_isSharedCheck_4315_ == 0)
{
v___x_4264_ = v___x_4254_;
v_isShared_4265_ = v_isSharedCheck_4315_;
goto v_resetjp_4263_;
}
else
{
lean_inc(v_val_4262_);
lean_dec(v___x_4254_);
v___x_4264_ = lean_box(0);
v_isShared_4265_ = v_isSharedCheck_4315_;
goto v_resetjp_4263_;
}
v_resetjp_4263_:
{
lean_object* v___x_4266_; lean_object* v_modules_4267_; lean_object* v_moduleNames_4268_; lean_object* v_mod_4269_; uint8_t v___x_4284_; 
v___x_4266_ = l_Lean_Environment_header(v_env_4241_);
lean_dec_ref(v_env_4241_);
v_modules_4267_ = lean_ctor_get(v___x_4266_, 3);
lean_inc_ref(v_modules_4267_);
v_moduleNames_4268_ = lean_ctor_get(v___x_4266_, 4);
lean_inc_ref(v_moduleNames_4268_);
lean_dec_ref(v___x_4266_);
v_mod_4269_ = lean_array_get(v___x_4239_, v_moduleNames_4268_, v_val_4262_);
lean_dec_ref(v_moduleNames_4268_);
v___x_4284_ = l_Lean_isPrivateName(v_declHint_4236_);
lean_dec(v_declHint_4236_);
if (v___x_4284_ == 0)
{
lean_object* v___x_4285_; uint8_t v___x_4286_; 
v___x_4285_ = lean_array_get_size(v_modules_4267_);
v___x_4286_ = lean_nat_dec_lt(v_val_4262_, v___x_4285_);
if (v___x_4286_ == 0)
{
lean_dec_ref(v_modules_4267_);
lean_dec(v_val_4262_);
goto v___jp_4270_;
}
else
{
lean_object* v___x_4287_; lean_object* v_toImport_4288_; uint8_t v_isExported_4289_; 
v___x_4287_ = lean_array_fget(v_modules_4267_, v_val_4262_);
lean_dec(v_val_4262_);
lean_dec_ref(v_modules_4267_);
v_toImport_4288_ = lean_ctor_get(v___x_4287_, 0);
lean_inc_ref(v_toImport_4288_);
lean_dec(v___x_4287_);
v_isExported_4289_ = lean_ctor_get_uint8(v_toImport_4288_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_4288_);
if (v_isExported_4289_ == 0)
{
goto v___jp_4270_;
}
else
{
lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; lean_object* v___x_4303_; 
lean_del_object(v___x_4264_);
v___x_4290_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16);
v___x_4291_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4291_, 0, v___x_4290_);
lean_ctor_set(v___x_4291_, 1, v_c_4253_);
v___x_4292_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18);
v___x_4293_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4293_, 0, v___x_4291_);
lean_ctor_set(v___x_4293_, 1, v___x_4292_);
v___x_4294_ = l_Lean_MessageData_ofName(v_mod_4269_);
lean_inc_ref(v___x_4294_);
v___x_4295_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4295_, 0, v___x_4293_);
lean_ctor_set(v___x_4295_, 1, v___x_4294_);
v___x_4296_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20);
v___x_4297_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4297_, 0, v___x_4295_);
lean_ctor_set(v___x_4297_, 1, v___x_4296_);
v___x_4298_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4298_, 0, v___x_4297_);
lean_ctor_set(v___x_4298_, 1, v___x_4294_);
v___x_4299_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22);
v___x_4300_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4300_, 0, v___x_4298_);
lean_ctor_set(v___x_4300_, 1, v___x_4299_);
v___x_4301_ = l_Lean_MessageData_note(v___x_4300_);
v___x_4302_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4302_, 0, v_msg_4235_);
lean_ctor_set(v___x_4302_, 1, v___x_4301_);
v___x_4303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4303_, 0, v___x_4302_);
return v___x_4303_;
}
}
}
else
{
lean_object* v___x_4304_; lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; 
lean_dec_ref(v_modules_4267_);
lean_del_object(v___x_4264_);
lean_dec(v_val_4262_);
v___x_4304_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_4305_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4305_, 0, v___x_4304_);
lean_ctor_set(v___x_4305_, 1, v_c_4253_);
v___x_4306_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24);
v___x_4307_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4307_, 0, v___x_4305_);
lean_ctor_set(v___x_4307_, 1, v___x_4306_);
v___x_4308_ = l_Lean_MessageData_ofName(v_mod_4269_);
v___x_4309_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4309_, 0, v___x_4307_);
lean_ctor_set(v___x_4309_, 1, v___x_4308_);
v___x_4310_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26);
v___x_4311_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4311_, 0, v___x_4309_);
lean_ctor_set(v___x_4311_, 1, v___x_4310_);
v___x_4312_ = l_Lean_MessageData_note(v___x_4311_);
v___x_4313_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4313_, 0, v_msg_4235_);
lean_ctor_set(v___x_4313_, 1, v___x_4312_);
v___x_4314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4314_, 0, v___x_4313_);
return v___x_4314_;
}
v___jp_4270_:
{
lean_object* v___x_4271_; lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; lean_object* v___x_4275_; lean_object* v___x_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4282_; 
v___x_4271_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10);
v___x_4272_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4272_, 0, v___x_4271_);
lean_ctor_set(v___x_4272_, 1, v_c_4253_);
v___x_4273_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12);
v___x_4274_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4274_, 0, v___x_4272_);
lean_ctor_set(v___x_4274_, 1, v___x_4273_);
v___x_4275_ = l_Lean_MessageData_ofName(v_mod_4269_);
v___x_4276_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4276_, 0, v___x_4274_);
lean_ctor_set(v___x_4276_, 1, v___x_4275_);
v___x_4277_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14);
v___x_4278_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4278_, 0, v___x_4276_);
lean_ctor_set(v___x_4278_, 1, v___x_4277_);
v___x_4279_ = l_Lean_MessageData_note(v___x_4278_);
v___x_4280_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4280_, 0, v_msg_4235_);
lean_ctor_set(v___x_4280_, 1, v___x_4279_);
if (v_isShared_4265_ == 0)
{
lean_ctor_set_tag(v___x_4264_, 0);
lean_ctor_set(v___x_4264_, 0, v___x_4280_);
v___x_4282_ = v___x_4264_;
goto v_reusejp_4281_;
}
else
{
lean_object* v_reuseFailAlloc_4283_; 
v_reuseFailAlloc_4283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4283_, 0, v___x_4280_);
v___x_4282_ = v_reuseFailAlloc_4283_;
goto v_reusejp_4281_;
}
v_reusejp_4281_:
{
return v___x_4282_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_4316_; 
lean_dec_ref(v_env_4241_);
lean_dec(v_declHint_4236_);
v___x_4316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4316_, 0, v_msg_4235_);
return v___x_4316_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___boxed(lean_object* v_msg_4317_, lean_object* v_declHint_4318_, lean_object* v___y_4319_, lean_object* v___y_4320_){
_start:
{
lean_object* v_res_4321_; 
v_res_4321_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(v_msg_4317_, v_declHint_4318_, v___y_4319_);
lean_dec(v___y_4319_);
return v_res_4321_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13(lean_object* v_msg_4322_, lean_object* v_declHint_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_){
_start:
{
lean_object* v___x_4329_; lean_object* v_a_4330_; lean_object* v___x_4332_; uint8_t v_isShared_4333_; uint8_t v_isSharedCheck_4339_; 
v___x_4329_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(v_msg_4322_, v_declHint_4323_, v___y_4327_);
v_a_4330_ = lean_ctor_get(v___x_4329_, 0);
v_isSharedCheck_4339_ = !lean_is_exclusive(v___x_4329_);
if (v_isSharedCheck_4339_ == 0)
{
v___x_4332_ = v___x_4329_;
v_isShared_4333_ = v_isSharedCheck_4339_;
goto v_resetjp_4331_;
}
else
{
lean_inc(v_a_4330_);
lean_dec(v___x_4329_);
v___x_4332_ = lean_box(0);
v_isShared_4333_ = v_isSharedCheck_4339_;
goto v_resetjp_4331_;
}
v_resetjp_4331_:
{
lean_object* v___x_4334_; lean_object* v___x_4335_; lean_object* v___x_4337_; 
v___x_4334_ = l_Lean_unknownIdentifierMessageTag;
v___x_4335_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4335_, 0, v___x_4334_);
lean_ctor_set(v___x_4335_, 1, v_a_4330_);
if (v_isShared_4333_ == 0)
{
lean_ctor_set(v___x_4332_, 0, v___x_4335_);
v___x_4337_ = v___x_4332_;
goto v_reusejp_4336_;
}
else
{
lean_object* v_reuseFailAlloc_4338_; 
v_reuseFailAlloc_4338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4338_, 0, v___x_4335_);
v___x_4337_ = v_reuseFailAlloc_4338_;
goto v_reusejp_4336_;
}
v_reusejp_4336_:
{
return v___x_4337_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13___boxed(lean_object* v_msg_4340_, lean_object* v_declHint_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_, lean_object* v___y_4345_, lean_object* v___y_4346_){
_start:
{
lean_object* v_res_4347_; 
v_res_4347_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13(v_msg_4340_, v_declHint_4341_, v___y_4342_, v___y_4343_, v___y_4344_, v___y_4345_);
lean_dec(v___y_4345_);
lean_dec_ref(v___y_4344_);
lean_dec(v___y_4343_);
lean_dec_ref(v___y_4342_);
return v_res_4347_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(lean_object* v_ref_4348_, lean_object* v_msg_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_){
_start:
{
lean_object* v_toCold_4355_; lean_object* v_currRecDepth_4356_; lean_object* v_ref_4357_; uint16_t v_optionFlags_4358_; uint8_t v_suppressElabErrors_4359_; uint8_t v_checkDeprecated_4360_; uint8_t v_isRecordingDeps_4361_; lean_object* v_ref_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; 
v_toCold_4355_ = lean_ctor_get(v___y_4352_, 0);
v_currRecDepth_4356_ = lean_ctor_get(v___y_4352_, 1);
v_ref_4357_ = lean_ctor_get(v___y_4352_, 2);
v_optionFlags_4358_ = lean_ctor_get_uint16(v___y_4352_, sizeof(void*)*3);
v_suppressElabErrors_4359_ = lean_ctor_get_uint8(v___y_4352_, sizeof(void*)*3 + 2);
v_checkDeprecated_4360_ = lean_ctor_get_uint8(v___y_4352_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4361_ = lean_ctor_get_uint8(v___y_4352_, sizeof(void*)*3 + 4);
v_ref_4362_ = l_Lean_replaceRef(v_ref_4348_, v_ref_4357_);
lean_inc(v_currRecDepth_4356_);
lean_inc_ref(v_toCold_4355_);
v___x_4363_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4363_, 0, v_toCold_4355_);
lean_ctor_set(v___x_4363_, 1, v_currRecDepth_4356_);
lean_ctor_set(v___x_4363_, 2, v_ref_4362_);
lean_ctor_set_uint16(v___x_4363_, sizeof(void*)*3, v_optionFlags_4358_);
lean_ctor_set_uint8(v___x_4363_, sizeof(void*)*3 + 2, v_suppressElabErrors_4359_);
lean_ctor_set_uint8(v___x_4363_, sizeof(void*)*3 + 3, v_checkDeprecated_4360_);
lean_ctor_set_uint8(v___x_4363_, sizeof(void*)*3 + 4, v_isRecordingDeps_4361_);
v___x_4364_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v_msg_4349_, v___y_4350_, v___y_4351_, v___x_4363_, v___y_4353_);
lean_dec_ref_known(v___x_4363_, 3);
return v___x_4364_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg___boxed(lean_object* v_ref_4365_, lean_object* v_msg_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_){
_start:
{
lean_object* v_res_4372_; 
v_res_4372_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(v_ref_4365_, v_msg_4366_, v___y_4367_, v___y_4368_, v___y_4369_, v___y_4370_);
lean_dec(v___y_4370_);
lean_dec_ref(v___y_4369_);
lean_dec(v___y_4368_);
lean_dec_ref(v___y_4367_);
lean_dec(v_ref_4365_);
return v_res_4372_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(lean_object* v_ref_4373_, lean_object* v_msg_4374_, lean_object* v_declHint_4375_, lean_object* v___y_4376_, lean_object* v___y_4377_, lean_object* v___y_4378_, lean_object* v___y_4379_){
_start:
{
lean_object* v___x_4381_; lean_object* v_a_4382_; lean_object* v___x_4383_; 
v___x_4381_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13(v_msg_4374_, v_declHint_4375_, v___y_4376_, v___y_4377_, v___y_4378_, v___y_4379_);
v_a_4382_ = lean_ctor_get(v___x_4381_, 0);
lean_inc(v_a_4382_);
lean_dec_ref(v___x_4381_);
v___x_4383_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(v_ref_4373_, v_a_4382_, v___y_4376_, v___y_4377_, v___y_4378_, v___y_4379_);
return v___x_4383_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg___boxed(lean_object* v_ref_4384_, lean_object* v_msg_4385_, lean_object* v_declHint_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_, lean_object* v___y_4390_, lean_object* v___y_4391_){
_start:
{
lean_object* v_res_4392_; 
v_res_4392_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(v_ref_4384_, v_msg_4385_, v_declHint_4386_, v___y_4387_, v___y_4388_, v___y_4389_, v___y_4390_);
lean_dec(v___y_4390_);
lean_dec_ref(v___y_4389_);
lean_dec(v___y_4388_);
lean_dec_ref(v___y_4387_);
lean_dec(v_ref_4384_);
return v_res_4392_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_4394_; lean_object* v___x_4395_; 
v___x_4394_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__0));
v___x_4395_ = l_Lean_stringToMessageData(v___x_4394_);
return v___x_4395_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(lean_object* v_ref_4396_, lean_object* v_constName_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_){
_start:
{
lean_object* v___x_4403_; uint8_t v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; lean_object* v___x_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; 
v___x_4403_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1);
v___x_4404_ = 0;
lean_inc(v_constName_4397_);
v___x_4405_ = l_Lean_MessageData_ofConstName(v_constName_4397_, v___x_4404_);
v___x_4406_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4406_, 0, v___x_4403_);
lean_ctor_set(v___x_4406_, 1, v___x_4405_);
v___x_4407_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_4408_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4408_, 0, v___x_4406_);
lean_ctor_set(v___x_4408_, 1, v___x_4407_);
v___x_4409_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(v_ref_4396_, v___x_4408_, v_constName_4397_, v___y_4398_, v___y_4399_, v___y_4400_, v___y_4401_);
return v___x_4409_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___boxed(lean_object* v_ref_4410_, lean_object* v_constName_4411_, lean_object* v___y_4412_, lean_object* v___y_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_, lean_object* v___y_4416_){
_start:
{
lean_object* v_res_4417_; 
v_res_4417_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(v_ref_4410_, v_constName_4411_, v___y_4412_, v___y_4413_, v___y_4414_, v___y_4415_);
lean_dec(v___y_4415_);
lean_dec_ref(v___y_4414_);
lean_dec(v___y_4413_);
lean_dec_ref(v___y_4412_);
lean_dec(v_ref_4410_);
return v_res_4417_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(lean_object* v_constName_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_){
_start:
{
lean_object* v_ref_4424_; lean_object* v___x_4425_; 
v_ref_4424_ = lean_ctor_get(v___y_4421_, 2);
v___x_4425_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(v_ref_4424_, v_constName_4418_, v___y_4419_, v___y_4420_, v___y_4421_, v___y_4422_);
return v___x_4425_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_constName_4426_, lean_object* v___y_4427_, lean_object* v___y_4428_, lean_object* v___y_4429_, lean_object* v___y_4430_, lean_object* v___y_4431_){
_start:
{
lean_object* v_res_4432_; 
v_res_4432_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(v_constName_4426_, v___y_4427_, v___y_4428_, v___y_4429_, v___y_4430_);
lean_dec(v___y_4430_);
lean_dec_ref(v___y_4429_);
lean_dec(v___y_4428_);
lean_dec_ref(v___y_4427_);
return v_res_4432_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(lean_object* v_constName_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_){
_start:
{
lean_object* v___x_4439_; lean_object* v_env_4440_; uint8_t v___x_4441_; lean_object* v___x_4442_; 
v___x_4439_ = lean_st_ref_get(v___y_4437_);
v_env_4440_ = lean_ctor_get(v___x_4439_, 0);
lean_inc_ref(v_env_4440_);
lean_dec(v___x_4439_);
v___x_4441_ = 0;
v___x_4442_ = l_Lean_Environment_find_x3f(v_env_4440_, v_constName_4433_, v___x_4441_);
lean_dec_ref(v_env_4440_);
if (lean_obj_tag(v___x_4442_) == 0)
{
lean_object* v___x_4443_; 
v___x_4443_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(v_constName_4433_, v___y_4434_, v___y_4435_, v___y_4436_, v___y_4437_);
return v___x_4443_;
}
else
{
lean_object* v_val_4444_; lean_object* v___x_4446_; uint8_t v_isShared_4447_; uint8_t v_isSharedCheck_4451_; 
lean_dec(v_constName_4433_);
v_val_4444_ = lean_ctor_get(v___x_4442_, 0);
v_isSharedCheck_4451_ = !lean_is_exclusive(v___x_4442_);
if (v_isSharedCheck_4451_ == 0)
{
v___x_4446_ = v___x_4442_;
v_isShared_4447_ = v_isSharedCheck_4451_;
goto v_resetjp_4445_;
}
else
{
lean_inc(v_val_4444_);
lean_dec(v___x_4442_);
v___x_4446_ = lean_box(0);
v_isShared_4447_ = v_isSharedCheck_4451_;
goto v_resetjp_4445_;
}
v_resetjp_4445_:
{
lean_object* v___x_4449_; 
if (v_isShared_4447_ == 0)
{
lean_ctor_set_tag(v___x_4446_, 0);
v___x_4449_ = v___x_4446_;
goto v_reusejp_4448_;
}
else
{
lean_object* v_reuseFailAlloc_4450_; 
v_reuseFailAlloc_4450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4450_, 0, v_val_4444_);
v___x_4449_ = v_reuseFailAlloc_4450_;
goto v_reusejp_4448_;
}
v_reusejp_4448_:
{
return v___x_4449_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0___boxed(lean_object* v_constName_4452_, lean_object* v___y_4453_, lean_object* v___y_4454_, lean_object* v___y_4455_, lean_object* v___y_4456_, lean_object* v___y_4457_){
_start:
{
lean_object* v_res_4458_; 
v_res_4458_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(v_constName_4452_, v___y_4453_, v___y_4454_, v___y_4455_, v___y_4456_);
lean_dec(v___y_4456_);
lean_dec_ref(v___y_4455_);
lean_dec(v___y_4454_);
lean_dec_ref(v___y_4453_);
return v_res_4458_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0(lean_object* v_declName_4459_, lean_object* v___y_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_){
_start:
{
lean_object* v___x_4465_; 
v___x_4465_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(v_declName_4459_, v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_);
if (lean_obj_tag(v___x_4465_) == 0)
{
lean_object* v_a_4466_; lean_object* v___x_4468_; uint8_t v_isShared_4469_; uint8_t v_isSharedCheck_4481_; 
v_a_4466_ = lean_ctor_get(v___x_4465_, 0);
v_isSharedCheck_4481_ = !lean_is_exclusive(v___x_4465_);
if (v_isSharedCheck_4481_ == 0)
{
v___x_4468_ = v___x_4465_;
v_isShared_4469_ = v_isSharedCheck_4481_;
goto v_resetjp_4467_;
}
else
{
lean_inc(v_a_4466_);
lean_dec(v___x_4465_);
v___x_4468_ = lean_box(0);
v_isShared_4469_ = v_isSharedCheck_4481_;
goto v_resetjp_4467_;
}
v_resetjp_4467_:
{
if (lean_obj_tag(v_a_4466_) == 5)
{
lean_object* v_val_4470_; uint8_t v_hasLargeElim_4471_; lean_object* v___x_4472_; lean_object* v___x_4474_; 
v_val_4470_ = lean_ctor_get(v_a_4466_, 0);
lean_inc_ref(v_val_4470_);
lean_dec_ref_known(v_a_4466_, 1);
v_hasLargeElim_4471_ = lean_ctor_get_uint8(v_val_4470_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_4470_);
v___x_4472_ = lean_box(v_hasLargeElim_4471_);
if (v_isShared_4469_ == 0)
{
lean_ctor_set(v___x_4468_, 0, v___x_4472_);
v___x_4474_ = v___x_4468_;
goto v_reusejp_4473_;
}
else
{
lean_object* v_reuseFailAlloc_4475_; 
v_reuseFailAlloc_4475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4475_, 0, v___x_4472_);
v___x_4474_ = v_reuseFailAlloc_4475_;
goto v_reusejp_4473_;
}
v_reusejp_4473_:
{
return v___x_4474_;
}
}
else
{
uint8_t v___x_4476_; lean_object* v___x_4477_; lean_object* v___x_4479_; 
lean_dec(v_a_4466_);
v___x_4476_ = 0;
v___x_4477_ = lean_box(v___x_4476_);
if (v_isShared_4469_ == 0)
{
lean_ctor_set(v___x_4468_, 0, v___x_4477_);
v___x_4479_ = v___x_4468_;
goto v_reusejp_4478_;
}
else
{
lean_object* v_reuseFailAlloc_4480_; 
v_reuseFailAlloc_4480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4480_, 0, v___x_4477_);
v___x_4479_ = v_reuseFailAlloc_4480_;
goto v_reusejp_4478_;
}
v_reusejp_4478_:
{
return v___x_4479_;
}
}
}
}
else
{
lean_object* v_a_4482_; lean_object* v___x_4484_; uint8_t v_isShared_4485_; uint8_t v_isSharedCheck_4489_; 
v_a_4482_ = lean_ctor_get(v___x_4465_, 0);
v_isSharedCheck_4489_ = !lean_is_exclusive(v___x_4465_);
if (v_isSharedCheck_4489_ == 0)
{
v___x_4484_ = v___x_4465_;
v_isShared_4485_ = v_isSharedCheck_4489_;
goto v_resetjp_4483_;
}
else
{
lean_inc(v_a_4482_);
lean_dec(v___x_4465_);
v___x_4484_ = lean_box(0);
v_isShared_4485_ = v_isSharedCheck_4489_;
goto v_resetjp_4483_;
}
v_resetjp_4483_:
{
lean_object* v___x_4487_; 
if (v_isShared_4485_ == 0)
{
v___x_4487_ = v___x_4484_;
goto v_reusejp_4486_;
}
else
{
lean_object* v_reuseFailAlloc_4488_; 
v_reuseFailAlloc_4488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4488_, 0, v_a_4482_);
v___x_4487_ = v_reuseFailAlloc_4488_;
goto v_reusejp_4486_;
}
v_reusejp_4486_:
{
return v___x_4487_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0___boxed(lean_object* v_declName_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_, lean_object* v___y_4494_, lean_object* v___y_4495_){
_start:
{
lean_object* v_res_4496_; 
v_res_4496_ = l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0(v_declName_4490_, v___y_4491_, v___y_4492_, v___y_4493_, v___y_4494_);
lean_dec(v___y_4494_);
lean_dec_ref(v___y_4493_);
lean_dec(v___y_4492_);
lean_dec_ref(v___y_4491_);
return v_res_4496_;
}
}
static lean_object* _init_l_Lean_Meta_mkInjectiveTheorems___closed__0(void){
_start:
{
lean_object* v___x_4497_; lean_object* v___x_4498_; 
v___x_4497_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_4498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4498_, 0, v___x_4497_);
return v___x_4498_;
}
}
static lean_object* _init_l_Lean_Meta_mkInjectiveTheorems___closed__1(void){
_start:
{
lean_object* v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; 
v___x_4499_ = lean_box(1);
v___x_4500_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3);
v___x_4501_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_4502_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4502_, 0, v___x_4501_);
lean_ctor_set(v___x_4502_, 1, v___x_4500_);
lean_ctor_set(v___x_4502_, 2, v___x_4499_);
return v___x_4502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems(lean_object* v_declName_4505_, lean_object* v_a_4506_, lean_object* v_a_4507_, lean_object* v_a_4508_, lean_object* v_a_4509_){
_start:
{
lean_object* v___f_4511_; lean_object* v___x_4512_; lean_object* v_env_4513_; lean_object* v___x_4514_; lean_object* v___x_4515_; 
lean_inc(v_declName_4505_);
v___f_4511_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__0___boxed), 7, 1);
lean_closure_set(v___f_4511_, 0, v_declName_4505_);
v___x_4512_ = lean_st_ref_get(v_a_4509_);
v_env_4513_ = lean_ctor_get(v___x_4512_, 0);
lean_inc_ref(v_env_4513_);
lean_dec(v___x_4512_);
v___x_4514_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_4508_);
v___x_4515_ = l_Lean_Meta_isInductivePredicate(v_declName_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
if (lean_obj_tag(v___x_4515_) == 0)
{
lean_object* v_a_4516_; lean_object* v___x_4517_; 
v_a_4516_ = lean_ctor_get(v___x_4515_, 0);
lean_inc(v_a_4516_);
lean_dec_ref_known(v___x_4515_, 1);
lean_inc(v_declName_4505_);
v___x_4517_ = l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0(v_declName_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
if (lean_obj_tag(v___x_4517_) == 0)
{
lean_object* v_a_4518_; lean_object* v___x_4520_; uint8_t v_isShared_4521_; uint8_t v_isSharedCheck_4678_; 
v_a_4518_ = lean_ctor_get(v___x_4517_, 0);
v_isSharedCheck_4678_ = !lean_is_exclusive(v___x_4517_);
if (v_isSharedCheck_4678_ == 0)
{
v___x_4520_ = v___x_4517_;
v_isShared_4521_ = v_isSharedCheck_4678_;
goto v_resetjp_4519_;
}
else
{
lean_inc(v_a_4518_);
lean_dec(v___x_4517_);
v___x_4520_ = lean_box(0);
v_isShared_4521_ = v_isSharedCheck_4678_;
goto v_resetjp_4519_;
}
v_resetjp_4519_:
{
lean_object* v___x_4527_; uint8_t v___x_4528_; uint8_t v___x_4529_; 
v___x_4527_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1));
v___x_4528_ = 1;
v___x_4529_ = l_Lean_Environment_contains(v_env_4513_, v___x_4527_, v___x_4528_);
lean_dec_ref(v_env_4513_);
if (v___x_4529_ == 0)
{
lean_dec(v_a_4518_);
lean_dec(v_a_4516_);
lean_dec_ref(v___x_4514_);
lean_dec_ref(v___f_4511_);
lean_dec(v_declName_4505_);
goto v___jp_4522_;
}
else
{
lean_object* v___x_4530_; uint8_t v___x_4531_; 
v___x_4530_ = l_Lean_Meta_genInjectivity;
v___x_4531_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v___x_4514_, v___x_4530_);
lean_dec_ref(v___x_4514_);
if (v___x_4531_ == 0)
{
lean_dec(v_a_4518_);
lean_dec(v_a_4516_);
lean_dec_ref(v___f_4511_);
lean_dec(v_declName_4505_);
goto v___jp_4522_;
}
else
{
uint8_t v___x_4532_; 
v___x_4532_ = lean_unbox(v_a_4516_);
lean_dec(v_a_4516_);
if (v___x_4532_ == 0)
{
uint8_t v___x_4533_; 
v___x_4533_ = lean_unbox(v_a_4518_);
if (v___x_4533_ == 0)
{
lean_dec(v_a_4518_);
lean_dec_ref(v___f_4511_);
lean_dec(v_declName_4505_);
goto v___jp_4522_;
}
else
{
lean_object* v_toCold_4534_; lean_object* v_options_4535_; uint8_t v_hasTrace_4536_; 
lean_del_object(v___x_4520_);
v_toCold_4534_ = lean_ctor_get(v_a_4508_, 0);
v_options_4535_ = lean_ctor_get(v_toCold_4534_, 2);
v_hasTrace_4536_ = lean_ctor_get_uint8(v_options_4535_, sizeof(void*)*1);
if (v_hasTrace_4536_ == 0)
{
lean_object* v___x_4537_; 
lean_dec_ref(v___f_4511_);
v___x_4537_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
if (lean_obj_tag(v___x_4537_) == 0)
{
lean_object* v_a_4538_; lean_object* v___x_4540_; uint8_t v_isShared_4541_; uint8_t v_isSharedCheck_4554_; 
v_a_4538_ = lean_ctor_get(v___x_4537_, 0);
v_isSharedCheck_4554_ = !lean_is_exclusive(v___x_4537_);
if (v_isSharedCheck_4554_ == 0)
{
v___x_4540_ = v___x_4537_;
v_isShared_4541_ = v_isSharedCheck_4554_;
goto v_resetjp_4539_;
}
else
{
lean_inc(v_a_4538_);
lean_dec(v___x_4537_);
v___x_4540_ = lean_box(0);
v_isShared_4541_ = v_isSharedCheck_4554_;
goto v_resetjp_4539_;
}
v_resetjp_4539_:
{
uint8_t v_isUnsafe_4542_; 
v_isUnsafe_4542_ = lean_ctor_get_uint8(v_a_4538_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4542_ == 0)
{
lean_object* v_ctors_4543_; lean_object* v___x_4544_; lean_object* v___x_4545_; lean_object* v___x_4546_; lean_object* v___x_4547_; lean_object* v___f_4548_; lean_object* v___x_4549_; 
lean_del_object(v___x_4540_);
v_ctors_4543_ = lean_ctor_get(v_a_4538_, 4);
lean_inc(v_ctors_4543_);
lean_dec(v_a_4538_);
v___x_4544_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_4545_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_4546_ = lean_box(0);
v___x_4547_ = lean_box(v_isUnsafe_4542_);
v___f_4548_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4548_, 0, v_a_4518_);
lean_closure_set(v___f_4548_, 1, v___x_4547_);
lean_closure_set(v___f_4548_, 2, v_ctors_4543_);
lean_closure_set(v___f_4548_, 3, v___x_4546_);
v___x_4549_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_4544_, v___x_4545_, v___f_4548_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
return v___x_4549_;
}
else
{
lean_object* v___x_4550_; lean_object* v___x_4552_; 
lean_dec(v_a_4538_);
lean_dec(v_a_4518_);
v___x_4550_ = lean_box(0);
if (v_isShared_4541_ == 0)
{
lean_ctor_set(v___x_4540_, 0, v___x_4550_);
v___x_4552_ = v___x_4540_;
goto v_reusejp_4551_;
}
else
{
lean_object* v_reuseFailAlloc_4553_; 
v_reuseFailAlloc_4553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4553_, 0, v___x_4550_);
v___x_4552_ = v_reuseFailAlloc_4553_;
goto v_reusejp_4551_;
}
v_reusejp_4551_:
{
return v___x_4552_;
}
}
}
}
else
{
lean_object* v_a_4555_; lean_object* v___x_4557_; uint8_t v_isShared_4558_; uint8_t v_isSharedCheck_4562_; 
lean_dec(v_a_4518_);
v_a_4555_ = lean_ctor_get(v___x_4537_, 0);
v_isSharedCheck_4562_ = !lean_is_exclusive(v___x_4537_);
if (v_isSharedCheck_4562_ == 0)
{
v___x_4557_ = v___x_4537_;
v_isShared_4558_ = v_isSharedCheck_4562_;
goto v_resetjp_4556_;
}
else
{
lean_inc(v_a_4555_);
lean_dec(v___x_4537_);
v___x_4557_ = lean_box(0);
v_isShared_4558_ = v_isSharedCheck_4562_;
goto v_resetjp_4556_;
}
v_resetjp_4556_:
{
lean_object* v___x_4560_; 
if (v_isShared_4558_ == 0)
{
v___x_4560_ = v___x_4557_;
goto v_reusejp_4559_;
}
else
{
lean_object* v_reuseFailAlloc_4561_; 
v_reuseFailAlloc_4561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4561_, 0, v_a_4555_);
v___x_4560_ = v_reuseFailAlloc_4561_;
goto v_reusejp_4559_;
}
v_reusejp_4559_:
{
return v___x_4560_;
}
}
}
}
else
{
lean_object* v_inheritedTraceOptions_4563_; lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; uint8_t v___x_4567_; lean_object* v___y_4569_; lean_object* v___y_4570_; lean_object* v_a_4571_; lean_object* v___y_4584_; lean_object* v___y_4585_; lean_object* v_a_4586_; lean_object* v___y_4589_; lean_object* v___y_4590_; lean_object* v_a_4591_; lean_object* v___y_4594_; lean_object* v___y_4595_; lean_object* v_a_4596_; lean_object* v___y_4606_; lean_object* v___y_4607_; lean_object* v_a_4608_; lean_object* v___y_4611_; lean_object* v___y_4612_; lean_object* v_a_4613_; 
v_inheritedTraceOptions_4563_ = lean_ctor_get(v_toCold_4534_, 11);
v___x_4564_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_4565_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1));
v___x_4566_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3);
v___x_4567_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4563_, v_options_4535_, v___x_4566_);
if (v___x_4567_ == 0)
{
lean_object* v___x_4650_; uint8_t v___x_4651_; 
v___x_4650_ = l_Lean_trace_profiler;
v___x_4651_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_4535_, v___x_4650_);
if (v___x_4651_ == 0)
{
lean_object* v___x_4652_; 
lean_dec_ref(v___f_4511_);
v___x_4652_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
if (lean_obj_tag(v___x_4652_) == 0)
{
lean_object* v_a_4653_; lean_object* v___x_4655_; uint8_t v_isShared_4656_; uint8_t v_isSharedCheck_4669_; 
v_a_4653_ = lean_ctor_get(v___x_4652_, 0);
v_isSharedCheck_4669_ = !lean_is_exclusive(v___x_4652_);
if (v_isSharedCheck_4669_ == 0)
{
v___x_4655_ = v___x_4652_;
v_isShared_4656_ = v_isSharedCheck_4669_;
goto v_resetjp_4654_;
}
else
{
lean_inc(v_a_4653_);
lean_dec(v___x_4652_);
v___x_4655_ = lean_box(0);
v_isShared_4656_ = v_isSharedCheck_4669_;
goto v_resetjp_4654_;
}
v_resetjp_4654_:
{
uint8_t v_isUnsafe_4657_; 
v_isUnsafe_4657_ = lean_ctor_get_uint8(v_a_4653_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4657_ == 0)
{
lean_object* v_ctors_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; lean_object* v___f_4663_; lean_object* v___x_4664_; 
lean_del_object(v___x_4655_);
v_ctors_4658_ = lean_ctor_get(v_a_4653_, 4);
lean_inc(v_ctors_4658_);
lean_dec(v_a_4653_);
v___x_4659_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_4660_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_4661_ = lean_box(0);
v___x_4662_ = lean_box(v_isUnsafe_4657_);
v___f_4663_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4663_, 0, v_a_4518_);
lean_closure_set(v___f_4663_, 1, v___x_4662_);
lean_closure_set(v___f_4663_, 2, v_ctors_4658_);
lean_closure_set(v___f_4663_, 3, v___x_4661_);
v___x_4664_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_4659_, v___x_4660_, v___f_4663_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
return v___x_4664_;
}
else
{
lean_object* v___x_4665_; lean_object* v___x_4667_; 
lean_dec(v_a_4653_);
lean_dec(v_a_4518_);
v___x_4665_ = lean_box(0);
if (v_isShared_4656_ == 0)
{
lean_ctor_set(v___x_4655_, 0, v___x_4665_);
v___x_4667_ = v___x_4655_;
goto v_reusejp_4666_;
}
else
{
lean_object* v_reuseFailAlloc_4668_; 
v_reuseFailAlloc_4668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4668_, 0, v___x_4665_);
v___x_4667_ = v_reuseFailAlloc_4668_;
goto v_reusejp_4666_;
}
v_reusejp_4666_:
{
return v___x_4667_;
}
}
}
}
else
{
lean_object* v_a_4670_; lean_object* v___x_4672_; uint8_t v_isShared_4673_; uint8_t v_isSharedCheck_4677_; 
lean_dec(v_a_4518_);
v_a_4670_ = lean_ctor_get(v___x_4652_, 0);
v_isSharedCheck_4677_ = !lean_is_exclusive(v___x_4652_);
if (v_isSharedCheck_4677_ == 0)
{
v___x_4672_ = v___x_4652_;
v_isShared_4673_ = v_isSharedCheck_4677_;
goto v_resetjp_4671_;
}
else
{
lean_inc(v_a_4670_);
lean_dec(v___x_4652_);
v___x_4672_ = lean_box(0);
v_isShared_4673_ = v_isSharedCheck_4677_;
goto v_resetjp_4671_;
}
v_resetjp_4671_:
{
lean_object* v___x_4675_; 
if (v_isShared_4673_ == 0)
{
v___x_4675_ = v___x_4672_;
goto v_reusejp_4674_;
}
else
{
lean_object* v_reuseFailAlloc_4676_; 
v_reuseFailAlloc_4676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4676_, 0, v_a_4670_);
v___x_4675_ = v_reuseFailAlloc_4676_;
goto v_reusejp_4674_;
}
v_reusejp_4674_:
{
return v___x_4675_;
}
}
}
}
else
{
goto v___jp_4615_;
}
}
else
{
goto v___jp_4615_;
}
v___jp_4568_:
{
lean_object* v___x_4572_; double v___x_4573_; double v___x_4574_; double v___x_4575_; double v___x_4576_; double v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; 
v___x_4572_ = lean_io_mono_nanos_now();
v___x_4573_ = lean_float_of_nat(v___y_4570_);
lean_dec(v___y_4570_);
v___x_4574_ = lean_float_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__4);
v___x_4575_ = lean_float_div(v___x_4573_, v___x_4574_);
v___x_4576_ = lean_float_of_nat(v___x_4572_);
lean_dec(v___x_4572_);
v___x_4577_ = lean_float_div(v___x_4576_, v___x_4574_);
v___x_4578_ = lean_box_float(v___x_4575_);
v___x_4579_ = lean_box_float(v___x_4577_);
v___x_4580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4580_, 0, v___x_4578_);
lean_ctor_set(v___x_4580_, 1, v___x_4579_);
v___x_4581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4581_, 0, v_a_4571_);
lean_ctor_set(v___x_4581_, 1, v___x_4580_);
v___x_4582_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v___x_4564_, v___x_4528_, v___x_4565_, v_options_4535_, v___x_4567_, v___y_4569_, v___f_4511_, v___x_4581_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
return v___x_4582_;
}
v___jp_4583_:
{
lean_object* v___x_4587_; 
v___x_4587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4587_, 0, v_a_4586_);
v___y_4569_ = v___y_4584_;
v___y_4570_ = v___y_4585_;
v_a_4571_ = v___x_4587_;
goto v___jp_4568_;
}
v___jp_4588_:
{
lean_object* v___x_4592_; 
v___x_4592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4592_, 0, v_a_4591_);
v___y_4569_ = v___y_4589_;
v___y_4570_ = v___y_4590_;
v_a_4571_ = v___x_4592_;
goto v___jp_4568_;
}
v___jp_4593_:
{
lean_object* v___x_4597_; double v___x_4598_; double v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; lean_object* v___x_4604_; 
v___x_4597_ = lean_io_get_num_heartbeats();
v___x_4598_ = lean_float_of_nat(v___y_4594_);
lean_dec(v___y_4594_);
v___x_4599_ = lean_float_of_nat(v___x_4597_);
lean_dec(v___x_4597_);
v___x_4600_ = lean_box_float(v___x_4598_);
v___x_4601_ = lean_box_float(v___x_4599_);
v___x_4602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4602_, 0, v___x_4600_);
lean_ctor_set(v___x_4602_, 1, v___x_4601_);
v___x_4603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4603_, 0, v_a_4596_);
lean_ctor_set(v___x_4603_, 1, v___x_4602_);
v___x_4604_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v___x_4564_, v___x_4528_, v___x_4565_, v_options_4535_, v___x_4567_, v___y_4595_, v___f_4511_, v___x_4603_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
return v___x_4604_;
}
v___jp_4605_:
{
lean_object* v___x_4609_; 
v___x_4609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4609_, 0, v_a_4608_);
v___y_4594_ = v___y_4606_;
v___y_4595_ = v___y_4607_;
v_a_4596_ = v___x_4609_;
goto v___jp_4593_;
}
v___jp_4610_:
{
lean_object* v___x_4614_; 
v___x_4614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4614_, 0, v_a_4613_);
v___y_4594_ = v___y_4611_;
v___y_4595_ = v___y_4612_;
v_a_4596_ = v___x_4614_;
goto v___jp_4593_;
}
v___jp_4615_:
{
lean_object* v___x_4616_; lean_object* v_a_4617_; lean_object* v___x_4618_; uint8_t v___x_4619_; 
v___x_4616_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v_a_4509_);
v_a_4617_ = lean_ctor_get(v___x_4616_, 0);
lean_inc(v_a_4617_);
lean_dec_ref(v___x_4616_);
v___x_4618_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4619_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_4535_, v___x_4618_);
if (v___x_4619_ == 0)
{
lean_object* v___x_4620_; lean_object* v___x_4621_; 
v___x_4620_ = lean_io_mono_nanos_now();
v___x_4621_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
if (lean_obj_tag(v___x_4621_) == 0)
{
lean_object* v_a_4622_; uint8_t v_isUnsafe_4623_; 
v_a_4622_ = lean_ctor_get(v___x_4621_, 0);
lean_inc(v_a_4622_);
lean_dec_ref_known(v___x_4621_, 1);
v_isUnsafe_4623_ = lean_ctor_get_uint8(v_a_4622_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4623_ == 0)
{
lean_object* v_ctors_4624_; lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___x_4628_; lean_object* v___f_4629_; lean_object* v___x_4630_; 
v_ctors_4624_ = lean_ctor_get(v_a_4622_, 4);
lean_inc(v_ctors_4624_);
lean_dec(v_a_4622_);
v___x_4625_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_4626_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_4627_ = lean_box(0);
v___x_4628_ = lean_box(v_isUnsafe_4623_);
v___f_4629_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4629_, 0, v_a_4518_);
lean_closure_set(v___f_4629_, 1, v___x_4628_);
lean_closure_set(v___f_4629_, 2, v_ctors_4624_);
lean_closure_set(v___f_4629_, 3, v___x_4627_);
v___x_4630_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_4625_, v___x_4626_, v___f_4629_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
if (lean_obj_tag(v___x_4630_) == 0)
{
lean_object* v_a_4631_; 
v_a_4631_ = lean_ctor_get(v___x_4630_, 0);
lean_inc(v_a_4631_);
lean_dec_ref_known(v___x_4630_, 1);
v___y_4589_ = v_a_4617_;
v___y_4590_ = v___x_4620_;
v_a_4591_ = v_a_4631_;
goto v___jp_4588_;
}
else
{
lean_object* v_a_4632_; 
v_a_4632_ = lean_ctor_get(v___x_4630_, 0);
lean_inc(v_a_4632_);
lean_dec_ref_known(v___x_4630_, 1);
v___y_4584_ = v_a_4617_;
v___y_4585_ = v___x_4620_;
v_a_4586_ = v_a_4632_;
goto v___jp_4583_;
}
}
else
{
lean_object* v___x_4633_; 
lean_dec(v_a_4622_);
lean_dec(v_a_4518_);
v___x_4633_ = lean_box(0);
v___y_4589_ = v_a_4617_;
v___y_4590_ = v___x_4620_;
v_a_4591_ = v___x_4633_;
goto v___jp_4588_;
}
}
else
{
lean_object* v_a_4634_; 
lean_dec(v_a_4518_);
v_a_4634_ = lean_ctor_get(v___x_4621_, 0);
lean_inc(v_a_4634_);
lean_dec_ref_known(v___x_4621_, 1);
v___y_4584_ = v_a_4617_;
v___y_4585_ = v___x_4620_;
v_a_4586_ = v_a_4634_;
goto v___jp_4583_;
}
}
else
{
lean_object* v___x_4635_; lean_object* v___x_4636_; 
v___x_4635_ = lean_io_get_num_heartbeats();
v___x_4636_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
if (lean_obj_tag(v___x_4636_) == 0)
{
lean_object* v_a_4637_; uint8_t v_isUnsafe_4638_; 
v_a_4637_ = lean_ctor_get(v___x_4636_, 0);
lean_inc(v_a_4637_);
lean_dec_ref_known(v___x_4636_, 1);
v_isUnsafe_4638_ = lean_ctor_get_uint8(v_a_4637_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4638_ == 0)
{
lean_object* v_ctors_4639_; lean_object* v___x_4640_; lean_object* v___x_4641_; lean_object* v___x_4642_; lean_object* v___x_4643_; lean_object* v___f_4644_; lean_object* v___x_4645_; 
v_ctors_4639_ = lean_ctor_get(v_a_4637_, 4);
lean_inc(v_ctors_4639_);
lean_dec(v_a_4637_);
v___x_4640_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_4641_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_4642_ = lean_box(0);
v___x_4643_ = lean_box(v_isUnsafe_4638_);
v___f_4644_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4644_, 0, v_a_4518_);
lean_closure_set(v___f_4644_, 1, v___x_4643_);
lean_closure_set(v___f_4644_, 2, v_ctors_4639_);
lean_closure_set(v___f_4644_, 3, v___x_4642_);
v___x_4645_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_4640_, v___x_4641_, v___f_4644_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
if (lean_obj_tag(v___x_4645_) == 0)
{
lean_object* v_a_4646_; 
v_a_4646_ = lean_ctor_get(v___x_4645_, 0);
lean_inc(v_a_4646_);
lean_dec_ref_known(v___x_4645_, 1);
v___y_4606_ = v___x_4635_;
v___y_4607_ = v_a_4617_;
v_a_4608_ = v_a_4646_;
goto v___jp_4605_;
}
else
{
lean_object* v_a_4647_; 
v_a_4647_ = lean_ctor_get(v___x_4645_, 0);
lean_inc(v_a_4647_);
lean_dec_ref_known(v___x_4645_, 1);
v___y_4611_ = v___x_4635_;
v___y_4612_ = v_a_4617_;
v_a_4613_ = v_a_4647_;
goto v___jp_4610_;
}
}
else
{
lean_object* v___x_4648_; 
lean_dec(v_a_4637_);
lean_dec(v_a_4518_);
v___x_4648_ = lean_box(0);
v___y_4606_ = v___x_4635_;
v___y_4607_ = v_a_4617_;
v_a_4608_ = v___x_4648_;
goto v___jp_4605_;
}
}
else
{
lean_object* v_a_4649_; 
lean_dec(v_a_4518_);
v_a_4649_ = lean_ctor_get(v___x_4636_, 0);
lean_inc(v_a_4649_);
lean_dec_ref_known(v___x_4636_, 1);
v___y_4611_ = v___x_4635_;
v___y_4612_ = v_a_4617_;
v_a_4613_ = v_a_4649_;
goto v___jp_4610_;
}
}
}
}
}
}
else
{
lean_dec(v_a_4518_);
lean_dec_ref(v___f_4511_);
lean_dec(v_declName_4505_);
goto v___jp_4522_;
}
}
}
v___jp_4522_:
{
lean_object* v___x_4523_; lean_object* v___x_4525_; 
v___x_4523_ = lean_box(0);
if (v_isShared_4521_ == 0)
{
lean_ctor_set(v___x_4520_, 0, v___x_4523_);
v___x_4525_ = v___x_4520_;
goto v_reusejp_4524_;
}
else
{
lean_object* v_reuseFailAlloc_4526_; 
v_reuseFailAlloc_4526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4526_, 0, v___x_4523_);
v___x_4525_ = v_reuseFailAlloc_4526_;
goto v_reusejp_4524_;
}
v_reusejp_4524_:
{
return v___x_4525_;
}
}
}
}
else
{
lean_object* v_a_4679_; lean_object* v___x_4681_; uint8_t v_isShared_4682_; uint8_t v_isSharedCheck_4686_; 
lean_dec(v_a_4516_);
lean_dec_ref(v___x_4514_);
lean_dec_ref(v_env_4513_);
lean_dec_ref(v___f_4511_);
lean_dec(v_declName_4505_);
v_a_4679_ = lean_ctor_get(v___x_4517_, 0);
v_isSharedCheck_4686_ = !lean_is_exclusive(v___x_4517_);
if (v_isSharedCheck_4686_ == 0)
{
v___x_4681_ = v___x_4517_;
v_isShared_4682_ = v_isSharedCheck_4686_;
goto v_resetjp_4680_;
}
else
{
lean_inc(v_a_4679_);
lean_dec(v___x_4517_);
v___x_4681_ = lean_box(0);
v_isShared_4682_ = v_isSharedCheck_4686_;
goto v_resetjp_4680_;
}
v_resetjp_4680_:
{
lean_object* v___x_4684_; 
if (v_isShared_4682_ == 0)
{
v___x_4684_ = v___x_4681_;
goto v_reusejp_4683_;
}
else
{
lean_object* v_reuseFailAlloc_4685_; 
v_reuseFailAlloc_4685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4685_, 0, v_a_4679_);
v___x_4684_ = v_reuseFailAlloc_4685_;
goto v_reusejp_4683_;
}
v_reusejp_4683_:
{
return v___x_4684_;
}
}
}
}
else
{
lean_object* v_a_4687_; lean_object* v___x_4689_; uint8_t v_isShared_4690_; uint8_t v_isSharedCheck_4694_; 
lean_dec_ref(v___x_4514_);
lean_dec_ref(v_env_4513_);
lean_dec_ref(v___f_4511_);
lean_dec(v_declName_4505_);
v_a_4687_ = lean_ctor_get(v___x_4515_, 0);
v_isSharedCheck_4694_ = !lean_is_exclusive(v___x_4515_);
if (v_isSharedCheck_4694_ == 0)
{
v___x_4689_ = v___x_4515_;
v_isShared_4690_ = v_isSharedCheck_4694_;
goto v_resetjp_4688_;
}
else
{
lean_inc(v_a_4687_);
lean_dec(v___x_4515_);
v___x_4689_ = lean_box(0);
v_isShared_4690_ = v_isSharedCheck_4694_;
goto v_resetjp_4688_;
}
v_resetjp_4688_:
{
lean_object* v___x_4692_; 
if (v_isShared_4690_ == 0)
{
v___x_4692_ = v___x_4689_;
goto v_reusejp_4691_;
}
else
{
lean_object* v_reuseFailAlloc_4693_; 
v_reuseFailAlloc_4693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4693_, 0, v_a_4687_);
v___x_4692_ = v_reuseFailAlloc_4693_;
goto v_reusejp_4691_;
}
v_reusejp_4691_:
{
return v___x_4692_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___boxed(lean_object* v_declName_4695_, lean_object* v_a_4696_, lean_object* v_a_4697_, lean_object* v_a_4698_, lean_object* v_a_4699_, lean_object* v_a_4700_){
_start:
{
lean_object* v_res_4701_; 
v_res_4701_ = l_Lean_Meta_mkInjectiveTheorems(v_declName_4695_, v_a_4696_, v_a_4697_, v_a_4698_, v_a_4699_);
lean_dec(v_a_4699_);
lean_dec_ref(v_a_4698_);
lean_dec(v_a_4697_);
lean_dec_ref(v_a_4696_);
return v_res_4701_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6(lean_object* v_00_u03b2_4702_){
_start:
{
lean_object* v___x_4703_; 
v___x_4703_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
return v___x_4703_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3(lean_object* v_00_u03b1_4704_, lean_object* v_x_4705_, uint8_t v_isExporting_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_, lean_object* v___y_4709_, lean_object* v___y_4710_){
_start:
{
lean_object* v___x_4712_; 
v___x_4712_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(v_x_4705_, v_isExporting_4706_, v___y_4707_, v___y_4708_, v___y_4709_, v___y_4710_);
return v___x_4712_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___boxed(lean_object* v_00_u03b1_4713_, lean_object* v_x_4714_, lean_object* v_isExporting_4715_, lean_object* v___y_4716_, lean_object* v___y_4717_, lean_object* v___y_4718_, lean_object* v___y_4719_, lean_object* v___y_4720_){
_start:
{
uint8_t v_isExporting_boxed_4721_; lean_object* v_res_4722_; 
v_isExporting_boxed_4721_ = lean_unbox(v_isExporting_4715_);
v_res_4722_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3(v_00_u03b1_4713_, v_x_4714_, v_isExporting_boxed_4721_, v___y_4716_, v___y_4717_, v___y_4718_, v___y_4719_);
lean_dec(v___y_4719_);
lean_dec_ref(v___y_4718_);
lean_dec(v___y_4717_);
lean_dec_ref(v___y_4716_);
return v_res_4722_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4(uint8_t v_a_4723_, uint8_t v___x_4724_, lean_object* v_as_4725_, lean_object* v_as_x27_4726_, lean_object* v_b_4727_, lean_object* v_a_4728_, lean_object* v___y_4729_, lean_object* v___y_4730_, lean_object* v___y_4731_, lean_object* v___y_4732_){
_start:
{
lean_object* v___x_4734_; 
v___x_4734_ = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(v_a_4723_, v___x_4724_, v_as_x27_4726_, v_b_4727_, v___y_4729_, v___y_4730_, v___y_4731_, v___y_4732_);
return v___x_4734_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___boxed(lean_object* v_a_4735_, lean_object* v___x_4736_, lean_object* v_as_4737_, lean_object* v_as_x27_4738_, lean_object* v_b_4739_, lean_object* v_a_4740_, lean_object* v___y_4741_, lean_object* v___y_4742_, lean_object* v___y_4743_, lean_object* v___y_4744_, lean_object* v___y_4745_){
_start:
{
uint8_t v_a_21894__boxed_4746_; uint8_t v___x_21895__boxed_4747_; lean_object* v_res_4748_; 
v_a_21894__boxed_4746_ = lean_unbox(v_a_4735_);
v___x_21895__boxed_4747_ = lean_unbox(v___x_4736_);
v_res_4748_ = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4(v_a_21894__boxed_4746_, v___x_21895__boxed_4747_, v_as_4737_, v_as_x27_4738_, v_b_4739_, v_a_4740_, v___y_4741_, v___y_4742_, v___y_4743_, v___y_4744_);
lean_dec(v___y_4744_);
lean_dec_ref(v___y_4743_);
lean_dec(v___y_4742_);
lean_dec_ref(v___y_4741_);
lean_dec(v_as_x27_4738_);
lean_dec(v_as_4737_);
return v_res_4748_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8(lean_object* v_00_u03b2_4749_){
_start:
{
lean_object* v___x_4750_; 
v___x_4750_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
return v___x_4750_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg(){
_start:
{
lean_object* v___x_4752_; 
v___x_4752_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
return v___x_4752_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg___boxed(lean_object* v___dummy_4753_){
_start:
{
lean_object* v_res_4754_; 
v_res_4754_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg();
return v_res_4754_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5(lean_object* v_00_u03b2_4755_){
_start:
{
lean_object* v___x_4756_; 
v___x_4756_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
return v___x_4756_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4757_, lean_object* v_constName_4758_, lean_object* v___y_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_, lean_object* v___y_4762_){
_start:
{
lean_object* v___x_4764_; 
v___x_4764_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(v_constName_4758_, v___y_4759_, v___y_4760_, v___y_4761_, v___y_4762_);
return v___x_4764_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4765_, lean_object* v_constName_4766_, lean_object* v___y_4767_, lean_object* v___y_4768_, lean_object* v___y_4769_, lean_object* v___y_4770_, lean_object* v___y_4771_){
_start:
{
lean_object* v_res_4772_; 
v_res_4772_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2(v_00_u03b1_4765_, v_constName_4766_, v___y_4767_, v___y_4768_, v___y_4769_, v___y_4770_);
lean_dec(v___y_4770_);
lean_dec_ref(v___y_4769_);
lean_dec(v___y_4768_);
lean_dec_ref(v___y_4767_);
return v_res_4772_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9(lean_object* v_00_u03b1_4773_, lean_object* v_ref_4774_, lean_object* v_constName_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_){
_start:
{
lean_object* v___x_4781_; 
v___x_4781_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(v_ref_4774_, v_constName_4775_, v___y_4776_, v___y_4777_, v___y_4778_, v___y_4779_);
return v___x_4781_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___boxed(lean_object* v_00_u03b1_4782_, lean_object* v_ref_4783_, lean_object* v_constName_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_, lean_object* v___y_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_){
_start:
{
lean_object* v_res_4790_; 
v_res_4790_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9(v_00_u03b1_4782_, v_ref_4783_, v_constName_4784_, v___y_4785_, v___y_4786_, v___y_4787_, v___y_4788_);
lean_dec(v___y_4788_);
lean_dec_ref(v___y_4787_);
lean_dec(v___y_4786_);
lean_dec_ref(v___y_4785_);
lean_dec(v_ref_4783_);
return v_res_4790_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12(lean_object* v_00_u03b1_4791_, lean_object* v_ref_4792_, lean_object* v_msg_4793_, lean_object* v_declHint_4794_, lean_object* v___y_4795_, lean_object* v___y_4796_, lean_object* v___y_4797_, lean_object* v___y_4798_){
_start:
{
lean_object* v___x_4800_; 
v___x_4800_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(v_ref_4792_, v_msg_4793_, v_declHint_4794_, v___y_4795_, v___y_4796_, v___y_4797_, v___y_4798_);
return v___x_4800_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___boxed(lean_object* v_00_u03b1_4801_, lean_object* v_ref_4802_, lean_object* v_msg_4803_, lean_object* v_declHint_4804_, lean_object* v___y_4805_, lean_object* v___y_4806_, lean_object* v___y_4807_, lean_object* v___y_4808_, lean_object* v___y_4809_){
_start:
{
lean_object* v_res_4810_; 
v_res_4810_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12(v_00_u03b1_4801_, v_ref_4802_, v_msg_4803_, v_declHint_4804_, v___y_4805_, v___y_4806_, v___y_4807_, v___y_4808_);
lean_dec(v___y_4808_);
lean_dec_ref(v___y_4807_);
lean_dec(v___y_4806_);
lean_dec_ref(v___y_4805_);
lean_dec(v_ref_4802_);
return v_res_4810_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14(lean_object* v_msg_4811_, lean_object* v_declHint_4812_, lean_object* v___y_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_, lean_object* v___y_4816_){
_start:
{
lean_object* v___x_4818_; 
v___x_4818_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(v_msg_4811_, v_declHint_4812_, v___y_4816_);
return v___x_4818_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___boxed(lean_object* v_msg_4819_, lean_object* v_declHint_4820_, lean_object* v___y_4821_, lean_object* v___y_4822_, lean_object* v___y_4823_, lean_object* v___y_4824_, lean_object* v___y_4825_){
_start:
{
lean_object* v_res_4826_; 
v_res_4826_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14(v_msg_4819_, v_declHint_4820_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_);
lean_dec(v___y_4824_);
lean_dec_ref(v___y_4823_);
lean_dec(v___y_4822_);
lean_dec_ref(v___y_4821_);
return v_res_4826_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14(lean_object* v_00_u03b1_4827_, lean_object* v_ref_4828_, lean_object* v_msg_4829_, lean_object* v___y_4830_, lean_object* v___y_4831_, lean_object* v___y_4832_, lean_object* v___y_4833_){
_start:
{
lean_object* v___x_4835_; 
v___x_4835_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(v_ref_4828_, v_msg_4829_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_);
return v___x_4835_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___boxed(lean_object* v_00_u03b1_4836_, lean_object* v_ref_4837_, lean_object* v_msg_4838_, lean_object* v___y_4839_, lean_object* v___y_4840_, lean_object* v___y_4841_, lean_object* v___y_4842_, lean_object* v___y_4843_){
_start:
{
lean_object* v_res_4844_; 
v_res_4844_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14(v_00_u03b1_4836_, v_ref_4837_, v_msg_4838_, v___y_4839_, v___y_4840_, v___y_4841_, v___y_4842_);
lean_dec(v___y_4842_);
lean_dec_ref(v___y_4841_);
lean_dec(v___y_4840_);
lean_dec_ref(v___y_4839_);
lean_dec(v_ref_4837_);
return v_res_4844_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4885_; lean_object* v___x_4886_; lean_object* v___x_4887_; 
v___x_4885_ = lean_unsigned_to_nat(4172903888u);
v___x_4886_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_));
v___x_4887_ = l_Lean_Name_num___override(v___x_4886_, v___x_4885_);
return v___x_4887_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4889_; lean_object* v___x_4890_; lean_object* v___x_4891_; 
v___x_4889_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_));
v___x_4890_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
v___x_4891_ = l_Lean_Name_str___override(v___x_4890_, v___x_4889_);
return v___x_4891_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4893_; lean_object* v___x_4894_; lean_object* v___x_4895_; 
v___x_4893_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_));
v___x_4894_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
v___x_4895_ = l_Lean_Name_str___override(v___x_4894_, v___x_4893_);
return v___x_4895_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; 
v___x_4896_ = lean_unsigned_to_nat(2u);
v___x_4897_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
v___x_4898_ = l_Lean_Name_num___override(v___x_4897_, v___x_4896_);
return v___x_4898_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4900_; uint8_t v___x_4901_; lean_object* v___x_4902_; lean_object* v___x_4903_; 
v___x_4900_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_4901_ = 0;
v___x_4902_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
v___x_4903_ = l_Lean_registerTraceClass(v___x_4900_, v___x_4901_, v___x_4902_);
return v___x_4903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2____boxed(lean_object* v_a_4904_){
_start:
{
lean_object* v_res_4905_; 
v_res_4905_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_();
return v_res_4905_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(lean_object* v_a_4906_, lean_object* v_b_4907_){
_start:
{
lean_object* v_array_4908_; lean_object* v_start_4909_; lean_object* v_stop_4910_; lean_object* v___x_4912_; uint8_t v_isShared_4913_; uint8_t v_isSharedCheck_4923_; 
v_array_4908_ = lean_ctor_get(v_a_4906_, 0);
v_start_4909_ = lean_ctor_get(v_a_4906_, 1);
v_stop_4910_ = lean_ctor_get(v_a_4906_, 2);
v_isSharedCheck_4923_ = !lean_is_exclusive(v_a_4906_);
if (v_isSharedCheck_4923_ == 0)
{
v___x_4912_ = v_a_4906_;
v_isShared_4913_ = v_isSharedCheck_4923_;
goto v_resetjp_4911_;
}
else
{
lean_inc(v_stop_4910_);
lean_inc(v_start_4909_);
lean_inc(v_array_4908_);
lean_dec(v_a_4906_);
v___x_4912_ = lean_box(0);
v_isShared_4913_ = v_isSharedCheck_4923_;
goto v_resetjp_4911_;
}
v_resetjp_4911_:
{
uint8_t v___x_4914_; 
v___x_4914_ = lean_nat_dec_lt(v_start_4909_, v_stop_4910_);
if (v___x_4914_ == 0)
{
lean_del_object(v___x_4912_);
lean_dec(v_stop_4910_);
lean_dec(v_start_4909_);
lean_dec_ref(v_array_4908_);
return v_b_4907_;
}
else
{
lean_object* v___x_4915_; lean_object* v___x_4916_; lean_object* v___x_4918_; 
v___x_4915_ = lean_unsigned_to_nat(1u);
v___x_4916_ = lean_nat_add(v_start_4909_, v___x_4915_);
lean_inc_ref(v_array_4908_);
if (v_isShared_4913_ == 0)
{
lean_ctor_set(v___x_4912_, 1, v___x_4916_);
v___x_4918_ = v___x_4912_;
goto v_reusejp_4917_;
}
else
{
lean_object* v_reuseFailAlloc_4922_; 
v_reuseFailAlloc_4922_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4922_, 0, v_array_4908_);
lean_ctor_set(v_reuseFailAlloc_4922_, 1, v___x_4916_);
lean_ctor_set(v_reuseFailAlloc_4922_, 2, v_stop_4910_);
v___x_4918_ = v_reuseFailAlloc_4922_;
goto v_reusejp_4917_;
}
v_reusejp_4917_:
{
lean_object* v___x_4919_; lean_object* v___x_4920_; 
v___x_4919_ = lean_array_fget(v_array_4908_, v_start_4909_);
lean_dec(v_start_4909_);
lean_dec_ref(v_array_4908_);
v___x_4920_ = lean_array_push(v_b_4907_, v___x_4919_);
v_a_4906_ = v___x_4918_;
v_b_4907_ = v___x_4920_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getCtorAppIndices_x3f(lean_object* v_ctorApp_4926_, lean_object* v_a_4927_, lean_object* v_a_4928_, lean_object* v_a_4929_, lean_object* v_a_4930_){
_start:
{
lean_object* v___y_4933_; lean_object* v_lower_4934_; lean_object* v_upper_4935_; lean_object* v_typeFn_4942_; lean_object* v_typeArgs_4943_; lean_object* v___y_4944_; lean_object* v___y_4945_; lean_object* v___y_4946_; lean_object* v___y_4947_; lean_object* v___x_4980_; 
v___x_4980_ = lean_infer_type(v_ctorApp_4926_, v_a_4927_, v_a_4928_, v_a_4929_, v_a_4930_);
if (lean_obj_tag(v___x_4980_) == 0)
{
lean_object* v_a_4981_; lean_object* v___x_4982_; 
v_a_4981_ = lean_ctor_get(v___x_4980_, 0);
lean_inc(v_a_4981_);
lean_dec_ref_known(v___x_4980_, 1);
v___x_4982_ = l_Lean_Meta_whnfD(v_a_4981_, v_a_4927_, v_a_4928_, v_a_4929_, v_a_4930_);
if (lean_obj_tag(v___x_4982_) == 0)
{
lean_object* v_a_4983_; lean_object* v___x_4984_; uint8_t v___x_4985_; 
v_a_4983_ = lean_ctor_get(v___x_4982_, 0);
lean_inc(v_a_4983_);
lean_dec_ref_known(v___x_4982_, 1);
v___x_4984_ = l_Lean_Expr_getAppFn(v_a_4983_);
v___x_4985_ = l_Lean_Expr_isApp(v_a_4983_);
if (v___x_4985_ == 0)
{
lean_object* v___x_4986_; 
lean_dec(v_a_4983_);
v___x_4986_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v_typeFn_4942_ = v___x_4984_;
v_typeArgs_4943_ = v___x_4986_;
v___y_4944_ = v_a_4927_;
v___y_4945_ = v_a_4928_;
v___y_4946_ = v_a_4929_;
v___y_4947_ = v_a_4930_;
goto v___jp_4941_;
}
else
{
lean_object* v___x_4987_; lean_object* v___x_4988_; 
v___x_4987_ = l_Lean_Expr_getAppNumArgs(v_a_4983_);
v___x_4988_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4987_, v_a_4983_);
lean_dec(v_a_4983_);
lean_dec(v___x_4987_);
v_typeFn_4942_ = v___x_4984_;
v_typeArgs_4943_ = v___x_4988_;
v___y_4944_ = v_a_4927_;
v___y_4945_ = v_a_4928_;
v___y_4946_ = v_a_4929_;
v___y_4947_ = v_a_4930_;
goto v___jp_4941_;
}
}
else
{
lean_object* v_a_4989_; lean_object* v___x_4991_; uint8_t v_isShared_4992_; uint8_t v_isSharedCheck_4996_; 
v_a_4989_ = lean_ctor_get(v___x_4982_, 0);
v_isSharedCheck_4996_ = !lean_is_exclusive(v___x_4982_);
if (v_isSharedCheck_4996_ == 0)
{
v___x_4991_ = v___x_4982_;
v_isShared_4992_ = v_isSharedCheck_4996_;
goto v_resetjp_4990_;
}
else
{
lean_inc(v_a_4989_);
lean_dec(v___x_4982_);
v___x_4991_ = lean_box(0);
v_isShared_4992_ = v_isSharedCheck_4996_;
goto v_resetjp_4990_;
}
v_resetjp_4990_:
{
lean_object* v___x_4994_; 
if (v_isShared_4992_ == 0)
{
v___x_4994_ = v___x_4991_;
goto v_reusejp_4993_;
}
else
{
lean_object* v_reuseFailAlloc_4995_; 
v_reuseFailAlloc_4995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4995_, 0, v_a_4989_);
v___x_4994_ = v_reuseFailAlloc_4995_;
goto v_reusejp_4993_;
}
v_reusejp_4993_:
{
return v___x_4994_;
}
}
}
}
else
{
lean_object* v_a_4997_; lean_object* v___x_4999_; uint8_t v_isShared_5000_; uint8_t v_isSharedCheck_5004_; 
v_a_4997_ = lean_ctor_get(v___x_4980_, 0);
v_isSharedCheck_5004_ = !lean_is_exclusive(v___x_4980_);
if (v_isSharedCheck_5004_ == 0)
{
v___x_4999_ = v___x_4980_;
v_isShared_5000_ = v_isSharedCheck_5004_;
goto v_resetjp_4998_;
}
else
{
lean_inc(v_a_4997_);
lean_dec(v___x_4980_);
v___x_4999_ = lean_box(0);
v_isShared_5000_ = v_isSharedCheck_5004_;
goto v_resetjp_4998_;
}
v_resetjp_4998_:
{
lean_object* v___x_5002_; 
if (v_isShared_5000_ == 0)
{
v___x_5002_ = v___x_4999_;
goto v_reusejp_5001_;
}
else
{
lean_object* v_reuseFailAlloc_5003_; 
v_reuseFailAlloc_5003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5003_, 0, v_a_4997_);
v___x_5002_ = v_reuseFailAlloc_5003_;
goto v_reusejp_5001_;
}
v_reusejp_5001_:
{
return v___x_5002_;
}
}
}
v___jp_4932_:
{
lean_object* v___x_4936_; lean_object* v___x_4937_; lean_object* v___x_4938_; lean_object* v___x_4939_; lean_object* v___x_4940_; 
v___x_4936_ = l_Array_toSubarray___redArg(v___y_4933_, v_lower_4934_, v_upper_4935_);
v___x_4937_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_4938_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(v___x_4936_, v___x_4937_);
v___x_4939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4939_, 0, v___x_4938_);
v___x_4940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4940_, 0, v___x_4939_);
return v___x_4940_;
}
v___jp_4941_:
{
if (lean_obj_tag(v_typeFn_4942_) == 4)
{
lean_object* v_declName_4948_; lean_object* v___x_4949_; 
v_declName_4948_ = lean_ctor_get(v_typeFn_4942_, 0);
lean_inc(v_declName_4948_);
lean_dec_ref_known(v_typeFn_4942_, 2);
v___x_4949_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(v_declName_4948_, v___y_4944_, v___y_4945_, v___y_4946_, v___y_4947_);
if (lean_obj_tag(v___x_4949_) == 0)
{
lean_object* v_a_4950_; lean_object* v___x_4952_; uint8_t v_isShared_4953_; uint8_t v_isSharedCheck_4969_; 
v_a_4950_ = lean_ctor_get(v___x_4949_, 0);
v_isSharedCheck_4969_ = !lean_is_exclusive(v___x_4949_);
if (v_isSharedCheck_4969_ == 0)
{
v___x_4952_ = v___x_4949_;
v_isShared_4953_ = v_isSharedCheck_4969_;
goto v_resetjp_4951_;
}
else
{
lean_inc(v_a_4950_);
lean_dec(v___x_4949_);
v___x_4952_ = lean_box(0);
v_isShared_4953_ = v_isSharedCheck_4969_;
goto v_resetjp_4951_;
}
v_resetjp_4951_:
{
if (lean_obj_tag(v_a_4950_) == 5)
{
lean_object* v_val_4954_; lean_object* v_numParams_4955_; lean_object* v_numIndices_4956_; lean_object* v___x_4957_; uint8_t v___x_4958_; 
v_val_4954_ = lean_ctor_get(v_a_4950_, 0);
lean_inc_ref(v_val_4954_);
lean_dec_ref_known(v_a_4950_, 1);
v_numParams_4955_ = lean_ctor_get(v_val_4954_, 1);
lean_inc(v_numParams_4955_);
v_numIndices_4956_ = lean_ctor_get(v_val_4954_, 2);
lean_inc(v_numIndices_4956_);
lean_dec_ref(v_val_4954_);
v___x_4957_ = lean_unsigned_to_nat(0u);
v___x_4958_ = lean_nat_dec_eq(v_numIndices_4956_, v___x_4957_);
lean_dec(v_numIndices_4956_);
if (v___x_4958_ == 0)
{
lean_object* v___x_4959_; uint8_t v___x_4960_; 
lean_del_object(v___x_4952_);
v___x_4959_ = lean_array_get_size(v_typeArgs_4943_);
v___x_4960_ = lean_nat_dec_le(v_numParams_4955_, v___x_4957_);
if (v___x_4960_ == 0)
{
v___y_4933_ = v_typeArgs_4943_;
v_lower_4934_ = v_numParams_4955_;
v_upper_4935_ = v___x_4959_;
goto v___jp_4932_;
}
else
{
lean_dec(v_numParams_4955_);
v___y_4933_ = v_typeArgs_4943_;
v_lower_4934_ = v___x_4957_;
v_upper_4935_ = v___x_4959_;
goto v___jp_4932_;
}
}
else
{
lean_object* v___x_4961_; lean_object* v___x_4963_; 
lean_dec(v_numParams_4955_);
lean_dec_ref(v_typeArgs_4943_);
v___x_4961_ = ((lean_object*)(l_Lean_Meta_getCtorAppIndices_x3f___closed__0));
if (v_isShared_4953_ == 0)
{
lean_ctor_set(v___x_4952_, 0, v___x_4961_);
v___x_4963_ = v___x_4952_;
goto v_reusejp_4962_;
}
else
{
lean_object* v_reuseFailAlloc_4964_; 
v_reuseFailAlloc_4964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4964_, 0, v___x_4961_);
v___x_4963_ = v_reuseFailAlloc_4964_;
goto v_reusejp_4962_;
}
v_reusejp_4962_:
{
return v___x_4963_;
}
}
}
else
{
lean_object* v___x_4965_; lean_object* v___x_4967_; 
lean_dec(v_a_4950_);
lean_dec_ref(v_typeArgs_4943_);
v___x_4965_ = lean_box(0);
if (v_isShared_4953_ == 0)
{
lean_ctor_set(v___x_4952_, 0, v___x_4965_);
v___x_4967_ = v___x_4952_;
goto v_reusejp_4966_;
}
else
{
lean_object* v_reuseFailAlloc_4968_; 
v_reuseFailAlloc_4968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4968_, 0, v___x_4965_);
v___x_4967_ = v_reuseFailAlloc_4968_;
goto v_reusejp_4966_;
}
v_reusejp_4966_:
{
return v___x_4967_;
}
}
}
}
else
{
lean_object* v_a_4970_; lean_object* v___x_4972_; uint8_t v_isShared_4973_; uint8_t v_isSharedCheck_4977_; 
lean_dec_ref(v_typeArgs_4943_);
v_a_4970_ = lean_ctor_get(v___x_4949_, 0);
v_isSharedCheck_4977_ = !lean_is_exclusive(v___x_4949_);
if (v_isSharedCheck_4977_ == 0)
{
v___x_4972_ = v___x_4949_;
v_isShared_4973_ = v_isSharedCheck_4977_;
goto v_resetjp_4971_;
}
else
{
lean_inc(v_a_4970_);
lean_dec(v___x_4949_);
v___x_4972_ = lean_box(0);
v_isShared_4973_ = v_isSharedCheck_4977_;
goto v_resetjp_4971_;
}
v_resetjp_4971_:
{
lean_object* v___x_4975_; 
if (v_isShared_4973_ == 0)
{
v___x_4975_ = v___x_4972_;
goto v_reusejp_4974_;
}
else
{
lean_object* v_reuseFailAlloc_4976_; 
v_reuseFailAlloc_4976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4976_, 0, v_a_4970_);
v___x_4975_ = v_reuseFailAlloc_4976_;
goto v_reusejp_4974_;
}
v_reusejp_4974_:
{
return v___x_4975_;
}
}
}
}
else
{
lean_object* v___x_4978_; lean_object* v___x_4979_; 
lean_dec_ref(v_typeArgs_4943_);
lean_dec_ref(v_typeFn_4942_);
v___x_4978_ = lean_box(0);
v___x_4979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4979_, 0, v___x_4978_);
return v___x_4979_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getCtorAppIndices_x3f___boxed(lean_object* v_ctorApp_5005_, lean_object* v_a_5006_, lean_object* v_a_5007_, lean_object* v_a_5008_, lean_object* v_a_5009_, lean_object* v_a_5010_){
_start:
{
lean_object* v_res_5011_; 
v_res_5011_ = l_Lean_Meta_getCtorAppIndices_x3f(v_ctorApp_5005_, v_a_5006_, v_a_5007_, v_a_5008_, v_a_5009_);
lean_dec(v_a_5009_);
lean_dec_ref(v_a_5008_);
lean_dec(v_a_5007_);
lean_dec_ref(v_a_5006_);
return v_res_5011_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0(lean_object* v_inst_5012_, lean_object* v_R_5013_, lean_object* v_a_5014_, lean_object* v_b_5015_){
_start:
{
lean_object* v___x_5016_; 
v___x_5016_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(v_a_5014_, v_b_5015_);
return v___x_5016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0___boxed(lean_object* v_i_5017_, lean_object* v_body_5018_, lean_object* v_args2_5019_, lean_object* v_ctorVal_5020_, lean_object* v_args1_5021_, lean_object* v_k_5022_, lean_object* v_b_5023_, lean_object* v___y_5024_, lean_object* v___y_5025_, lean_object* v___y_5026_, lean_object* v___y_5027_, lean_object* v___y_5028_){
_start:
{
lean_object* v_res_5029_; 
v_res_5029_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0(v_i_5017_, v_body_5018_, v_args2_5019_, v_ctorVal_5020_, v_args1_5021_, v_k_5022_, v_b_5023_, v___y_5024_, v___y_5025_, v___y_5026_, v___y_5027_);
lean_dec(v___y_5027_);
lean_dec_ref(v___y_5026_);
lean_dec(v___y_5025_);
lean_dec_ref(v___y_5024_);
lean_dec_ref(v_body_5018_);
lean_dec(v_i_5017_);
return v_res_5029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0(lean_object* v_i_5030_, lean_object* v_body_5031_, lean_object* v_args2_5032_, lean_object* v_ctorVal_5033_, lean_object* v_args1_5034_, lean_object* v_k_5035_, lean_object* v_name_5036_, uint8_t v_bi_5037_, lean_object* v_type_5038_, uint8_t v_kind_5039_, lean_object* v___y_5040_, lean_object* v___y_5041_, lean_object* v___y_5042_, lean_object* v___y_5043_){
_start:
{
lean_object* v___f_5045_; lean_object* v___x_5046_; 
v___f_5045_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0___boxed), 12, 6);
lean_closure_set(v___f_5045_, 0, v_i_5030_);
lean_closure_set(v___f_5045_, 1, v_body_5031_);
lean_closure_set(v___f_5045_, 2, v_args2_5032_);
lean_closure_set(v___f_5045_, 3, v_ctorVal_5033_);
lean_closure_set(v___f_5045_, 4, v_args1_5034_);
lean_closure_set(v___f_5045_, 5, v_k_5035_);
v___x_5046_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_5036_, v_bi_5037_, v_type_5038_, v___f_5045_, v_kind_5039_, v___y_5040_, v___y_5041_, v___y_5042_, v___y_5043_);
if (lean_obj_tag(v___x_5046_) == 0)
{
lean_object* v_a_5047_; lean_object* v___x_5049_; uint8_t v_isShared_5050_; uint8_t v_isSharedCheck_5054_; 
v_a_5047_ = lean_ctor_get(v___x_5046_, 0);
v_isSharedCheck_5054_ = !lean_is_exclusive(v___x_5046_);
if (v_isSharedCheck_5054_ == 0)
{
v___x_5049_ = v___x_5046_;
v_isShared_5050_ = v_isSharedCheck_5054_;
goto v_resetjp_5048_;
}
else
{
lean_inc(v_a_5047_);
lean_dec(v___x_5046_);
v___x_5049_ = lean_box(0);
v_isShared_5050_ = v_isSharedCheck_5054_;
goto v_resetjp_5048_;
}
v_resetjp_5048_:
{
lean_object* v___x_5052_; 
if (v_isShared_5050_ == 0)
{
v___x_5052_ = v___x_5049_;
goto v_reusejp_5051_;
}
else
{
lean_object* v_reuseFailAlloc_5053_; 
v_reuseFailAlloc_5053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5053_, 0, v_a_5047_);
v___x_5052_ = v_reuseFailAlloc_5053_;
goto v_reusejp_5051_;
}
v_reusejp_5051_:
{
return v___x_5052_;
}
}
}
else
{
lean_object* v_a_5055_; lean_object* v___x_5057_; uint8_t v_isShared_5058_; uint8_t v_isSharedCheck_5062_; 
v_a_5055_ = lean_ctor_get(v___x_5046_, 0);
v_isSharedCheck_5062_ = !lean_is_exclusive(v___x_5046_);
if (v_isSharedCheck_5062_ == 0)
{
v___x_5057_ = v___x_5046_;
v_isShared_5058_ = v_isSharedCheck_5062_;
goto v_resetjp_5056_;
}
else
{
lean_inc(v_a_5055_);
lean_dec(v___x_5046_);
v___x_5057_ = lean_box(0);
v_isShared_5058_ = v_isSharedCheck_5062_;
goto v_resetjp_5056_;
}
v_resetjp_5056_:
{
lean_object* v___x_5060_; 
if (v_isShared_5058_ == 0)
{
v___x_5060_ = v___x_5057_;
goto v_reusejp_5059_;
}
else
{
lean_object* v_reuseFailAlloc_5061_; 
v_reuseFailAlloc_5061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5061_, 0, v_a_5055_);
v___x_5060_ = v_reuseFailAlloc_5061_;
goto v_reusejp_5059_;
}
v_reusejp_5059_:
{
return v___x_5060_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2(lean_object* v_ctorVal_5063_, lean_object* v_args1_5064_, lean_object* v_k_5065_, lean_object* v_i_5066_, lean_object* v_type_5067_, lean_object* v_args2_5068_, lean_object* v_a_5069_, lean_object* v_a_5070_, lean_object* v_a_5071_, lean_object* v_a_5072_){
_start:
{
lean_object* v___x_5074_; uint8_t v___x_5075_; 
v___x_5074_ = lean_array_get_size(v_args1_5064_);
v___x_5075_ = lean_nat_dec_lt(v_i_5066_, v___x_5074_);
if (v___x_5075_ == 0)
{
lean_object* v___x_5076_; 
lean_dec_ref(v_type_5067_);
lean_dec(v_i_5066_);
lean_dec_ref(v_args1_5064_);
lean_dec_ref(v_ctorVal_5063_);
lean_inc(v_a_5072_);
lean_inc_ref(v_a_5071_);
lean_inc(v_a_5070_);
lean_inc_ref(v_a_5069_);
v___x_5076_ = lean_apply_6(v_k_5065_, v_args2_5068_, v_a_5069_, v_a_5070_, v_a_5071_, v_a_5072_, lean_box(0));
return v___x_5076_;
}
else
{
lean_object* v___x_5077_; 
v___x_5077_ = lean_whnf(v_type_5067_, v_a_5069_, v_a_5070_, v_a_5071_, v_a_5072_);
if (lean_obj_tag(v___x_5077_) == 0)
{
lean_object* v_a_5078_; 
v_a_5078_ = lean_ctor_get(v___x_5077_, 0);
lean_inc(v_a_5078_);
lean_dec_ref_known(v___x_5077_, 1);
if (lean_obj_tag(v_a_5078_) == 7)
{
lean_object* v_binderName_5079_; lean_object* v_binderType_5080_; lean_object* v_body_5081_; uint8_t v___x_5082_; uint8_t v___x_5083_; lean_object* v___x_5084_; 
v_binderName_5079_ = lean_ctor_get(v_a_5078_, 0);
lean_inc(v_binderName_5079_);
v_binderType_5080_ = lean_ctor_get(v_a_5078_, 1);
lean_inc_ref(v_binderType_5080_);
v_body_5081_ = lean_ctor_get(v_a_5078_, 2);
lean_inc_ref(v_body_5081_);
lean_dec_ref_known(v_a_5078_, 3);
v___x_5082_ = 1;
v___x_5083_ = 0;
v___x_5084_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0(v_i_5066_, v_body_5081_, v_args2_5068_, v_ctorVal_5063_, v_args1_5064_, v_k_5065_, v_binderName_5079_, v___x_5082_, v_binderType_5080_, v___x_5083_, v_a_5069_, v_a_5070_, v_a_5071_, v_a_5072_);
return v___x_5084_;
}
else
{
lean_object* v_toConstantVal_5085_; lean_object* v_name_5086_; lean_object* v___x_5087_; lean_object* v___x_5088_; lean_object* v___x_5089_; lean_object* v___x_5090_; lean_object* v___x_5091_; lean_object* v___x_5092_; 
lean_dec(v_a_5078_);
lean_dec_ref(v_args2_5068_);
lean_dec(v_i_5066_);
lean_dec_ref(v_k_5065_);
lean_dec_ref(v_args1_5064_);
v_toConstantVal_5085_ = lean_ctor_get(v_ctorVal_5063_, 0);
lean_inc_ref(v_toConstantVal_5085_);
lean_dec_ref(v_ctorVal_5063_);
v_name_5086_ = lean_ctor_get(v_toConstantVal_5085_, 0);
lean_inc(v_name_5086_);
lean_dec_ref(v_toConstantVal_5085_);
v___x_5087_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1);
v___x_5088_ = l_Lean_MessageData_ofName(v_name_5086_);
v___x_5089_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5089_, 0, v___x_5087_);
lean_ctor_set(v___x_5089_, 1, v___x_5088_);
v___x_5090_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_5091_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5091_, 0, v___x_5089_);
lean_ctor_set(v___x_5091_, 1, v___x_5090_);
v___x_5092_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_5091_, v_a_5069_, v_a_5070_, v_a_5071_, v_a_5072_);
return v___x_5092_;
}
}
else
{
lean_object* v_a_5093_; lean_object* v___x_5095_; uint8_t v_isShared_5096_; uint8_t v_isSharedCheck_5100_; 
lean_dec_ref(v_args2_5068_);
lean_dec(v_i_5066_);
lean_dec_ref(v_k_5065_);
lean_dec_ref(v_args1_5064_);
lean_dec_ref(v_ctorVal_5063_);
v_a_5093_ = lean_ctor_get(v___x_5077_, 0);
v_isSharedCheck_5100_ = !lean_is_exclusive(v___x_5077_);
if (v_isSharedCheck_5100_ == 0)
{
v___x_5095_ = v___x_5077_;
v_isShared_5096_ = v_isSharedCheck_5100_;
goto v_resetjp_5094_;
}
else
{
lean_inc(v_a_5093_);
lean_dec(v___x_5077_);
v___x_5095_ = lean_box(0);
v_isShared_5096_ = v_isSharedCheck_5100_;
goto v_resetjp_5094_;
}
v_resetjp_5094_:
{
lean_object* v___x_5098_; 
if (v_isShared_5096_ == 0)
{
v___x_5098_ = v___x_5095_;
goto v_reusejp_5097_;
}
else
{
lean_object* v_reuseFailAlloc_5099_; 
v_reuseFailAlloc_5099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5099_, 0, v_a_5093_);
v___x_5098_ = v_reuseFailAlloc_5099_;
goto v_reusejp_5097_;
}
v_reusejp_5097_:
{
return v___x_5098_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0(lean_object* v_i_5101_, lean_object* v_body_5102_, lean_object* v_args2_5103_, lean_object* v_ctorVal_5104_, lean_object* v_args1_5105_, lean_object* v_k_5106_, lean_object* v_b_5107_, lean_object* v___y_5108_, lean_object* v___y_5109_, lean_object* v___y_5110_, lean_object* v___y_5111_){
_start:
{
lean_object* v___x_5113_; lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; lean_object* v___x_5117_; 
v___x_5113_ = lean_unsigned_to_nat(1u);
v___x_5114_ = lean_nat_add(v_i_5101_, v___x_5113_);
v___x_5115_ = lean_expr_instantiate1(v_body_5102_, v_b_5107_);
v___x_5116_ = lean_array_push(v_args2_5103_, v_b_5107_);
v___x_5117_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2(v_ctorVal_5104_, v_args1_5105_, v_k_5106_, v___x_5114_, v___x_5115_, v___x_5116_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
return v___x_5117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___boxed(lean_object* v_i_5118_, lean_object* v_body_5119_, lean_object* v_args2_5120_, lean_object* v_ctorVal_5121_, lean_object* v_args1_5122_, lean_object* v_k_5123_, lean_object* v_name_5124_, lean_object* v_bi_5125_, lean_object* v_type_5126_, lean_object* v_kind_5127_, lean_object* v___y_5128_, lean_object* v___y_5129_, lean_object* v___y_5130_, lean_object* v___y_5131_, lean_object* v___y_5132_){
_start:
{
uint8_t v_bi_boxed_5133_; uint8_t v_kind_boxed_5134_; lean_object* v_res_5135_; 
v_bi_boxed_5133_ = lean_unbox(v_bi_5125_);
v_kind_boxed_5134_ = lean_unbox(v_kind_5127_);
v_res_5135_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0(v_i_5118_, v_body_5119_, v_args2_5120_, v_ctorVal_5121_, v_args1_5122_, v_k_5123_, v_name_5124_, v_bi_boxed_5133_, v_type_5126_, v_kind_boxed_5134_, v___y_5128_, v___y_5129_, v___y_5130_, v___y_5131_);
lean_dec(v___y_5131_);
lean_dec_ref(v___y_5130_);
lean_dec(v___y_5129_);
lean_dec_ref(v___y_5128_);
return v_res_5135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2___boxed(lean_object* v_ctorVal_5136_, lean_object* v_args1_5137_, lean_object* v_k_5138_, lean_object* v_i_5139_, lean_object* v_type_5140_, lean_object* v_args2_5141_, lean_object* v_a_5142_, lean_object* v_a_5143_, lean_object* v_a_5144_, lean_object* v_a_5145_, lean_object* v_a_5146_){
_start:
{
lean_object* v_res_5147_; 
v_res_5147_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2(v_ctorVal_5136_, v_args1_5137_, v_k_5138_, v_i_5139_, v_type_5140_, v_args2_5141_, v_a_5142_, v_a_5143_, v_a_5144_, v_a_5145_);
lean_dec(v_a_5145_);
lean_dec_ref(v_a_5144_);
lean_dec(v_a_5143_);
lean_dec_ref(v_a_5142_);
return v_res_5147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0(lean_object* v___x_5148_, lean_object* v_numParams_5149_, lean_object* v_name_5150_, lean_object* v_us_5151_, lean_object* v_args1_5152_, lean_object* v___x_5153_, lean_object* v_args2_5154_, lean_object* v___y_5155_, lean_object* v___y_5156_, lean_object* v___y_5157_, lean_object* v___y_5158_){
_start:
{
lean_object* v___x_5160_; lean_object* v___x_5161_; lean_object* v___x_5162_; lean_object* v___x_5163_; lean_object* v___x_5164_; 
lean_inc_ref(v_args2_5154_);
v___x_5160_ = l_Array_toSubarray___redArg(v_args2_5154_, v___x_5148_, v_numParams_5149_);
lean_inc(v_us_5151_);
v___x_5161_ = l_Lean_mkConst(v_name_5150_, v_us_5151_);
lean_inc_ref(v___x_5161_);
v___x_5162_ = l_Lean_mkAppN(v___x_5161_, v_args1_5152_);
v___x_5163_ = l_Lean_mkAppN(v___x_5161_, v_args2_5154_);
lean_inc_ref(v___x_5163_);
lean_inc_ref(v___x_5162_);
v___x_5164_ = l_Lean_Meta_mkEqHEq(v___x_5162_, v___x_5163_, v___y_5155_, v___y_5156_, v___y_5157_, v___y_5158_);
if (lean_obj_tag(v___x_5164_) == 0)
{
lean_object* v_a_5165_; uint8_t v___x_5166_; lean_object* v___x_5167_; 
v_a_5165_ = lean_ctor_get(v___x_5164_, 0);
lean_inc(v_a_5165_);
lean_dec_ref_known(v___x_5164_, 1);
v___x_5166_ = 1;
lean_inc_ref(v_args2_5154_);
v___x_5167_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v_args1_5152_, v_args2_5154_, v___x_5166_, v___y_5155_, v___y_5156_, v___y_5157_, v___y_5158_);
if (lean_obj_tag(v___x_5167_) == 0)
{
lean_object* v_a_5168_; lean_object* v___x_5170_; uint8_t v_isShared_5171_; uint8_t v_isSharedCheck_5288_; 
v_a_5168_ = lean_ctor_get(v___x_5167_, 0);
v_isSharedCheck_5288_ = !lean_is_exclusive(v___x_5167_);
if (v_isSharedCheck_5288_ == 0)
{
v___x_5170_ = v___x_5167_;
v_isShared_5171_ = v_isSharedCheck_5288_;
goto v_resetjp_5169_;
}
else
{
lean_inc(v_a_5168_);
lean_dec(v___x_5167_);
v___x_5170_ = lean_box(0);
v_isShared_5171_ = v_isSharedCheck_5288_;
goto v_resetjp_5169_;
}
v_resetjp_5169_:
{
lean_object* v___x_5172_; 
v___x_5172_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f(v_a_5168_);
if (lean_obj_tag(v___x_5172_) == 1)
{
lean_object* v_val_5173_; lean_object* v___x_5174_; 
lean_del_object(v___x_5170_);
v_val_5173_ = lean_ctor_get(v___x_5172_, 0);
lean_inc(v_val_5173_);
lean_dec_ref_known(v___x_5172_, 1);
v___x_5174_ = l_Lean_mkArrow(v_a_5165_, v_val_5173_, v___y_5157_, v___y_5158_);
if (lean_obj_tag(v___x_5174_) == 0)
{
lean_object* v_a_5175_; lean_object* v___x_5176_; 
v_a_5175_ = lean_ctor_get(v___x_5174_, 0);
lean_inc(v_a_5175_);
lean_dec_ref_known(v___x_5174_, 1);
v___x_5176_ = l_Lean_Meta_getCtorAppIndices_x3f(v___x_5162_, v___y_5155_, v___y_5156_, v___y_5157_, v___y_5158_);
if (lean_obj_tag(v___x_5176_) == 0)
{
lean_object* v_a_5177_; lean_object* v___x_5179_; uint8_t v_isShared_5180_; uint8_t v_isSharedCheck_5267_; 
v_a_5177_ = lean_ctor_get(v___x_5176_, 0);
v_isSharedCheck_5267_ = !lean_is_exclusive(v___x_5176_);
if (v_isSharedCheck_5267_ == 0)
{
v___x_5179_ = v___x_5176_;
v_isShared_5180_ = v_isSharedCheck_5267_;
goto v_resetjp_5178_;
}
else
{
lean_inc(v_a_5177_);
lean_dec(v___x_5176_);
v___x_5179_ = lean_box(0);
v_isShared_5180_ = v_isSharedCheck_5267_;
goto v_resetjp_5178_;
}
v_resetjp_5178_:
{
if (lean_obj_tag(v_a_5177_) == 1)
{
lean_object* v_val_5181_; lean_object* v___x_5182_; 
lean_del_object(v___x_5179_);
v_val_5181_ = lean_ctor_get(v_a_5177_, 0);
lean_inc(v_val_5181_);
lean_dec_ref_known(v_a_5177_, 1);
v___x_5182_ = l_Lean_Meta_getCtorAppIndices_x3f(v___x_5163_, v___y_5155_, v___y_5156_, v___y_5157_, v___y_5158_);
if (lean_obj_tag(v___x_5182_) == 0)
{
lean_object* v_a_5183_; lean_object* v___x_5185_; uint8_t v_isShared_5186_; uint8_t v_isSharedCheck_5254_; 
v_a_5183_ = lean_ctor_get(v___x_5182_, 0);
v_isSharedCheck_5254_ = !lean_is_exclusive(v___x_5182_);
if (v_isSharedCheck_5254_ == 0)
{
v___x_5185_ = v___x_5182_;
v_isShared_5186_ = v_isSharedCheck_5254_;
goto v_resetjp_5184_;
}
else
{
lean_inc(v_a_5183_);
lean_dec(v___x_5182_);
v___x_5185_ = lean_box(0);
v_isShared_5186_ = v_isSharedCheck_5254_;
goto v_resetjp_5184_;
}
v_resetjp_5184_:
{
if (lean_obj_tag(v_a_5183_) == 1)
{
lean_object* v_val_5187_; lean_object* v___x_5189_; uint8_t v_isShared_5190_; uint8_t v_isSharedCheck_5249_; 
lean_del_object(v___x_5185_);
v_val_5187_ = lean_ctor_get(v_a_5183_, 0);
v_isSharedCheck_5249_ = !lean_is_exclusive(v_a_5183_);
if (v_isSharedCheck_5249_ == 0)
{
v___x_5189_ = v_a_5183_;
v_isShared_5190_ = v_isSharedCheck_5249_;
goto v_resetjp_5188_;
}
else
{
lean_inc(v_val_5187_);
lean_dec(v_a_5183_);
v___x_5189_ = lean_box(0);
v_isShared_5190_ = v_isSharedCheck_5249_;
goto v_resetjp_5188_;
}
v_resetjp_5188_:
{
lean_object* v___x_5191_; lean_object* v___x_5192_; lean_object* v___x_5193_; lean_object* v___x_5194_; uint8_t v___x_5195_; lean_object* v___x_5196_; 
v___x_5191_ = l_Subarray_copy___redArg(v___x_5153_);
v___x_5192_ = l_Array_append___redArg(v___x_5191_, v_val_5181_);
v___x_5193_ = l_Subarray_copy___redArg(v___x_5160_);
v___x_5194_ = l_Array_append___redArg(v___x_5193_, v_val_5187_);
lean_dec(v_val_5187_);
v___x_5195_ = 0;
v___x_5196_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v___x_5192_, v___x_5194_, v___x_5195_, v___y_5155_, v___y_5156_, v___y_5157_, v___y_5158_);
lean_dec_ref(v___x_5192_);
if (lean_obj_tag(v___x_5196_) == 0)
{
lean_object* v_a_5197_; lean_object* v___x_5198_; 
v_a_5197_ = lean_ctor_get(v___x_5196_, 0);
lean_inc(v_a_5197_);
lean_dec_ref_known(v___x_5196_, 1);
v___x_5198_ = l_Lean_mkArrowN(v_a_5197_, v_a_5175_, v___y_5157_, v___y_5158_);
lean_dec(v_a_5197_);
if (lean_obj_tag(v___x_5198_) == 0)
{
lean_object* v_a_5199_; uint8_t v___x_5200_; lean_object* v___x_5201_; 
v_a_5199_ = lean_ctor_get(v___x_5198_, 0);
lean_inc(v_a_5199_);
lean_dec_ref_known(v___x_5198_, 1);
v___x_5200_ = 1;
v___x_5201_ = l_Lean_Meta_mkForallFVars(v_args2_5154_, v_a_5199_, v___x_5195_, v___x_5166_, v___x_5166_, v___x_5200_, v___y_5155_, v___y_5156_, v___y_5157_, v___y_5158_);
lean_dec_ref(v_args2_5154_);
if (lean_obj_tag(v___x_5201_) == 0)
{
lean_object* v_a_5202_; lean_object* v___x_5203_; 
v_a_5202_ = lean_ctor_get(v___x_5201_, 0);
lean_inc(v_a_5202_);
lean_dec_ref_known(v___x_5201_, 1);
v___x_5203_ = l_Lean_Meta_mkForallFVars(v_args1_5152_, v_a_5202_, v___x_5195_, v___x_5166_, v___x_5166_, v___x_5200_, v___y_5155_, v___y_5156_, v___y_5157_, v___y_5158_);
if (lean_obj_tag(v___x_5203_) == 0)
{
lean_object* v_a_5204_; lean_object* v___x_5206_; uint8_t v_isShared_5207_; uint8_t v_isSharedCheck_5216_; 
v_a_5204_ = lean_ctor_get(v___x_5203_, 0);
v_isSharedCheck_5216_ = !lean_is_exclusive(v___x_5203_);
if (v_isSharedCheck_5216_ == 0)
{
v___x_5206_ = v___x_5203_;
v_isShared_5207_ = v_isSharedCheck_5216_;
goto v_resetjp_5205_;
}
else
{
lean_inc(v_a_5204_);
lean_dec(v___x_5203_);
v___x_5206_ = lean_box(0);
v_isShared_5207_ = v_isSharedCheck_5216_;
goto v_resetjp_5205_;
}
v_resetjp_5205_:
{
lean_object* v___x_5208_; lean_object* v___x_5209_; lean_object* v___x_5211_; 
v___x_5208_ = lean_array_get_size(v_val_5181_);
lean_dec(v_val_5181_);
v___x_5209_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5209_, 0, v_a_5204_);
lean_ctor_set(v___x_5209_, 1, v_us_5151_);
lean_ctor_set(v___x_5209_, 2, v___x_5208_);
if (v_isShared_5190_ == 0)
{
lean_ctor_set(v___x_5189_, 0, v___x_5209_);
v___x_5211_ = v___x_5189_;
goto v_reusejp_5210_;
}
else
{
lean_object* v_reuseFailAlloc_5215_; 
v_reuseFailAlloc_5215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5215_, 0, v___x_5209_);
v___x_5211_ = v_reuseFailAlloc_5215_;
goto v_reusejp_5210_;
}
v_reusejp_5210_:
{
lean_object* v___x_5213_; 
if (v_isShared_5207_ == 0)
{
lean_ctor_set(v___x_5206_, 0, v___x_5211_);
v___x_5213_ = v___x_5206_;
goto v_reusejp_5212_;
}
else
{
lean_object* v_reuseFailAlloc_5214_; 
v_reuseFailAlloc_5214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5214_, 0, v___x_5211_);
v___x_5213_ = v_reuseFailAlloc_5214_;
goto v_reusejp_5212_;
}
v_reusejp_5212_:
{
return v___x_5213_;
}
}
}
}
else
{
lean_object* v_a_5217_; lean_object* v___x_5219_; uint8_t v_isShared_5220_; uint8_t v_isSharedCheck_5224_; 
lean_del_object(v___x_5189_);
lean_dec(v_val_5181_);
lean_dec(v_us_5151_);
v_a_5217_ = lean_ctor_get(v___x_5203_, 0);
v_isSharedCheck_5224_ = !lean_is_exclusive(v___x_5203_);
if (v_isSharedCheck_5224_ == 0)
{
v___x_5219_ = v___x_5203_;
v_isShared_5220_ = v_isSharedCheck_5224_;
goto v_resetjp_5218_;
}
else
{
lean_inc(v_a_5217_);
lean_dec(v___x_5203_);
v___x_5219_ = lean_box(0);
v_isShared_5220_ = v_isSharedCheck_5224_;
goto v_resetjp_5218_;
}
v_resetjp_5218_:
{
lean_object* v___x_5222_; 
if (v_isShared_5220_ == 0)
{
v___x_5222_ = v___x_5219_;
goto v_reusejp_5221_;
}
else
{
lean_object* v_reuseFailAlloc_5223_; 
v_reuseFailAlloc_5223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5223_, 0, v_a_5217_);
v___x_5222_ = v_reuseFailAlloc_5223_;
goto v_reusejp_5221_;
}
v_reusejp_5221_:
{
return v___x_5222_;
}
}
}
}
else
{
lean_object* v_a_5225_; lean_object* v___x_5227_; uint8_t v_isShared_5228_; uint8_t v_isSharedCheck_5232_; 
lean_del_object(v___x_5189_);
lean_dec(v_val_5181_);
lean_dec(v_us_5151_);
v_a_5225_ = lean_ctor_get(v___x_5201_, 0);
v_isSharedCheck_5232_ = !lean_is_exclusive(v___x_5201_);
if (v_isSharedCheck_5232_ == 0)
{
v___x_5227_ = v___x_5201_;
v_isShared_5228_ = v_isSharedCheck_5232_;
goto v_resetjp_5226_;
}
else
{
lean_inc(v_a_5225_);
lean_dec(v___x_5201_);
v___x_5227_ = lean_box(0);
v_isShared_5228_ = v_isSharedCheck_5232_;
goto v_resetjp_5226_;
}
v_resetjp_5226_:
{
lean_object* v___x_5230_; 
if (v_isShared_5228_ == 0)
{
v___x_5230_ = v___x_5227_;
goto v_reusejp_5229_;
}
else
{
lean_object* v_reuseFailAlloc_5231_; 
v_reuseFailAlloc_5231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5231_, 0, v_a_5225_);
v___x_5230_ = v_reuseFailAlloc_5231_;
goto v_reusejp_5229_;
}
v_reusejp_5229_:
{
return v___x_5230_;
}
}
}
}
else
{
lean_object* v_a_5233_; lean_object* v___x_5235_; uint8_t v_isShared_5236_; uint8_t v_isSharedCheck_5240_; 
lean_del_object(v___x_5189_);
lean_dec(v_val_5181_);
lean_dec_ref(v_args2_5154_);
lean_dec(v_us_5151_);
v_a_5233_ = lean_ctor_get(v___x_5198_, 0);
v_isSharedCheck_5240_ = !lean_is_exclusive(v___x_5198_);
if (v_isSharedCheck_5240_ == 0)
{
v___x_5235_ = v___x_5198_;
v_isShared_5236_ = v_isSharedCheck_5240_;
goto v_resetjp_5234_;
}
else
{
lean_inc(v_a_5233_);
lean_dec(v___x_5198_);
v___x_5235_ = lean_box(0);
v_isShared_5236_ = v_isSharedCheck_5240_;
goto v_resetjp_5234_;
}
v_resetjp_5234_:
{
lean_object* v___x_5238_; 
if (v_isShared_5236_ == 0)
{
v___x_5238_ = v___x_5235_;
goto v_reusejp_5237_;
}
else
{
lean_object* v_reuseFailAlloc_5239_; 
v_reuseFailAlloc_5239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5239_, 0, v_a_5233_);
v___x_5238_ = v_reuseFailAlloc_5239_;
goto v_reusejp_5237_;
}
v_reusejp_5237_:
{
return v___x_5238_;
}
}
}
}
else
{
lean_object* v_a_5241_; lean_object* v___x_5243_; uint8_t v_isShared_5244_; uint8_t v_isSharedCheck_5248_; 
lean_del_object(v___x_5189_);
lean_dec(v_val_5181_);
lean_dec(v_a_5175_);
lean_dec_ref(v_args2_5154_);
lean_dec(v_us_5151_);
v_a_5241_ = lean_ctor_get(v___x_5196_, 0);
v_isSharedCheck_5248_ = !lean_is_exclusive(v___x_5196_);
if (v_isSharedCheck_5248_ == 0)
{
v___x_5243_ = v___x_5196_;
v_isShared_5244_ = v_isSharedCheck_5248_;
goto v_resetjp_5242_;
}
else
{
lean_inc(v_a_5241_);
lean_dec(v___x_5196_);
v___x_5243_ = lean_box(0);
v_isShared_5244_ = v_isSharedCheck_5248_;
goto v_resetjp_5242_;
}
v_resetjp_5242_:
{
lean_object* v___x_5246_; 
if (v_isShared_5244_ == 0)
{
v___x_5246_ = v___x_5243_;
goto v_reusejp_5245_;
}
else
{
lean_object* v_reuseFailAlloc_5247_; 
v_reuseFailAlloc_5247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5247_, 0, v_a_5241_);
v___x_5246_ = v_reuseFailAlloc_5247_;
goto v_reusejp_5245_;
}
v_reusejp_5245_:
{
return v___x_5246_;
}
}
}
}
}
else
{
lean_object* v___x_5250_; lean_object* v___x_5252_; 
lean_dec(v_a_5183_);
lean_dec(v_val_5181_);
lean_dec(v_a_5175_);
lean_dec_ref(v___x_5160_);
lean_dec_ref(v_args2_5154_);
lean_dec_ref(v___x_5153_);
lean_dec(v_us_5151_);
v___x_5250_ = lean_box(0);
if (v_isShared_5186_ == 0)
{
lean_ctor_set(v___x_5185_, 0, v___x_5250_);
v___x_5252_ = v___x_5185_;
goto v_reusejp_5251_;
}
else
{
lean_object* v_reuseFailAlloc_5253_; 
v_reuseFailAlloc_5253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5253_, 0, v___x_5250_);
v___x_5252_ = v_reuseFailAlloc_5253_;
goto v_reusejp_5251_;
}
v_reusejp_5251_:
{
return v___x_5252_;
}
}
}
}
else
{
lean_object* v_a_5255_; lean_object* v___x_5257_; uint8_t v_isShared_5258_; uint8_t v_isSharedCheck_5262_; 
lean_dec(v_val_5181_);
lean_dec(v_a_5175_);
lean_dec_ref(v___x_5160_);
lean_dec_ref(v_args2_5154_);
lean_dec_ref(v___x_5153_);
lean_dec(v_us_5151_);
v_a_5255_ = lean_ctor_get(v___x_5182_, 0);
v_isSharedCheck_5262_ = !lean_is_exclusive(v___x_5182_);
if (v_isSharedCheck_5262_ == 0)
{
v___x_5257_ = v___x_5182_;
v_isShared_5258_ = v_isSharedCheck_5262_;
goto v_resetjp_5256_;
}
else
{
lean_inc(v_a_5255_);
lean_dec(v___x_5182_);
v___x_5257_ = lean_box(0);
v_isShared_5258_ = v_isSharedCheck_5262_;
goto v_resetjp_5256_;
}
v_resetjp_5256_:
{
lean_object* v___x_5260_; 
if (v_isShared_5258_ == 0)
{
v___x_5260_ = v___x_5257_;
goto v_reusejp_5259_;
}
else
{
lean_object* v_reuseFailAlloc_5261_; 
v_reuseFailAlloc_5261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5261_, 0, v_a_5255_);
v___x_5260_ = v_reuseFailAlloc_5261_;
goto v_reusejp_5259_;
}
v_reusejp_5259_:
{
return v___x_5260_;
}
}
}
}
else
{
lean_object* v___x_5263_; lean_object* v___x_5265_; 
lean_dec(v_a_5177_);
lean_dec(v_a_5175_);
lean_dec_ref(v___x_5163_);
lean_dec_ref(v___x_5160_);
lean_dec_ref(v_args2_5154_);
lean_dec_ref(v___x_5153_);
lean_dec(v_us_5151_);
v___x_5263_ = lean_box(0);
if (v_isShared_5180_ == 0)
{
lean_ctor_set(v___x_5179_, 0, v___x_5263_);
v___x_5265_ = v___x_5179_;
goto v_reusejp_5264_;
}
else
{
lean_object* v_reuseFailAlloc_5266_; 
v_reuseFailAlloc_5266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5266_, 0, v___x_5263_);
v___x_5265_ = v_reuseFailAlloc_5266_;
goto v_reusejp_5264_;
}
v_reusejp_5264_:
{
return v___x_5265_;
}
}
}
}
else
{
lean_object* v_a_5268_; lean_object* v___x_5270_; uint8_t v_isShared_5271_; uint8_t v_isSharedCheck_5275_; 
lean_dec(v_a_5175_);
lean_dec_ref(v___x_5163_);
lean_dec_ref(v___x_5160_);
lean_dec_ref(v_args2_5154_);
lean_dec_ref(v___x_5153_);
lean_dec(v_us_5151_);
v_a_5268_ = lean_ctor_get(v___x_5176_, 0);
v_isSharedCheck_5275_ = !lean_is_exclusive(v___x_5176_);
if (v_isSharedCheck_5275_ == 0)
{
v___x_5270_ = v___x_5176_;
v_isShared_5271_ = v_isSharedCheck_5275_;
goto v_resetjp_5269_;
}
else
{
lean_inc(v_a_5268_);
lean_dec(v___x_5176_);
v___x_5270_ = lean_box(0);
v_isShared_5271_ = v_isSharedCheck_5275_;
goto v_resetjp_5269_;
}
v_resetjp_5269_:
{
lean_object* v___x_5273_; 
if (v_isShared_5271_ == 0)
{
v___x_5273_ = v___x_5270_;
goto v_reusejp_5272_;
}
else
{
lean_object* v_reuseFailAlloc_5274_; 
v_reuseFailAlloc_5274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5274_, 0, v_a_5268_);
v___x_5273_ = v_reuseFailAlloc_5274_;
goto v_reusejp_5272_;
}
v_reusejp_5272_:
{
return v___x_5273_;
}
}
}
}
else
{
lean_object* v_a_5276_; lean_object* v___x_5278_; uint8_t v_isShared_5279_; uint8_t v_isSharedCheck_5283_; 
lean_dec_ref(v___x_5163_);
lean_dec_ref(v___x_5162_);
lean_dec_ref(v___x_5160_);
lean_dec_ref(v_args2_5154_);
lean_dec_ref(v___x_5153_);
lean_dec(v_us_5151_);
v_a_5276_ = lean_ctor_get(v___x_5174_, 0);
v_isSharedCheck_5283_ = !lean_is_exclusive(v___x_5174_);
if (v_isSharedCheck_5283_ == 0)
{
v___x_5278_ = v___x_5174_;
v_isShared_5279_ = v_isSharedCheck_5283_;
goto v_resetjp_5277_;
}
else
{
lean_inc(v_a_5276_);
lean_dec(v___x_5174_);
v___x_5278_ = lean_box(0);
v_isShared_5279_ = v_isSharedCheck_5283_;
goto v_resetjp_5277_;
}
v_resetjp_5277_:
{
lean_object* v___x_5281_; 
if (v_isShared_5279_ == 0)
{
v___x_5281_ = v___x_5278_;
goto v_reusejp_5280_;
}
else
{
lean_object* v_reuseFailAlloc_5282_; 
v_reuseFailAlloc_5282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5282_, 0, v_a_5276_);
v___x_5281_ = v_reuseFailAlloc_5282_;
goto v_reusejp_5280_;
}
v_reusejp_5280_:
{
return v___x_5281_;
}
}
}
}
else
{
lean_object* v___x_5284_; lean_object* v___x_5286_; 
lean_dec(v___x_5172_);
lean_dec(v_a_5165_);
lean_dec_ref(v___x_5163_);
lean_dec_ref(v___x_5162_);
lean_dec_ref(v___x_5160_);
lean_dec_ref(v_args2_5154_);
lean_dec_ref(v___x_5153_);
lean_dec(v_us_5151_);
v___x_5284_ = lean_box(0);
if (v_isShared_5171_ == 0)
{
lean_ctor_set(v___x_5170_, 0, v___x_5284_);
v___x_5286_ = v___x_5170_;
goto v_reusejp_5285_;
}
else
{
lean_object* v_reuseFailAlloc_5287_; 
v_reuseFailAlloc_5287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5287_, 0, v___x_5284_);
v___x_5286_ = v_reuseFailAlloc_5287_;
goto v_reusejp_5285_;
}
v_reusejp_5285_:
{
return v___x_5286_;
}
}
}
}
else
{
lean_object* v_a_5289_; lean_object* v___x_5291_; uint8_t v_isShared_5292_; uint8_t v_isSharedCheck_5296_; 
lean_dec(v_a_5165_);
lean_dec_ref(v___x_5163_);
lean_dec_ref(v___x_5162_);
lean_dec_ref(v___x_5160_);
lean_dec_ref(v_args2_5154_);
lean_dec_ref(v___x_5153_);
lean_dec(v_us_5151_);
v_a_5289_ = lean_ctor_get(v___x_5167_, 0);
v_isSharedCheck_5296_ = !lean_is_exclusive(v___x_5167_);
if (v_isSharedCheck_5296_ == 0)
{
v___x_5291_ = v___x_5167_;
v_isShared_5292_ = v_isSharedCheck_5296_;
goto v_resetjp_5290_;
}
else
{
lean_inc(v_a_5289_);
lean_dec(v___x_5167_);
v___x_5291_ = lean_box(0);
v_isShared_5292_ = v_isSharedCheck_5296_;
goto v_resetjp_5290_;
}
v_resetjp_5290_:
{
lean_object* v___x_5294_; 
if (v_isShared_5292_ == 0)
{
v___x_5294_ = v___x_5291_;
goto v_reusejp_5293_;
}
else
{
lean_object* v_reuseFailAlloc_5295_; 
v_reuseFailAlloc_5295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5295_, 0, v_a_5289_);
v___x_5294_ = v_reuseFailAlloc_5295_;
goto v_reusejp_5293_;
}
v_reusejp_5293_:
{
return v___x_5294_;
}
}
}
}
else
{
lean_object* v_a_5297_; lean_object* v___x_5299_; uint8_t v_isShared_5300_; uint8_t v_isSharedCheck_5304_; 
lean_dec_ref(v___x_5163_);
lean_dec_ref(v___x_5162_);
lean_dec_ref(v___x_5160_);
lean_dec_ref(v_args2_5154_);
lean_dec_ref(v___x_5153_);
lean_dec(v_us_5151_);
v_a_5297_ = lean_ctor_get(v___x_5164_, 0);
v_isSharedCheck_5304_ = !lean_is_exclusive(v___x_5164_);
if (v_isSharedCheck_5304_ == 0)
{
v___x_5299_ = v___x_5164_;
v_isShared_5300_ = v_isSharedCheck_5304_;
goto v_resetjp_5298_;
}
else
{
lean_inc(v_a_5297_);
lean_dec(v___x_5164_);
v___x_5299_ = lean_box(0);
v_isShared_5300_ = v_isSharedCheck_5304_;
goto v_resetjp_5298_;
}
v_resetjp_5298_:
{
lean_object* v___x_5302_; 
if (v_isShared_5300_ == 0)
{
v___x_5302_ = v___x_5299_;
goto v_reusejp_5301_;
}
else
{
lean_object* v_reuseFailAlloc_5303_; 
v_reuseFailAlloc_5303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5303_, 0, v_a_5297_);
v___x_5302_ = v_reuseFailAlloc_5303_;
goto v_reusejp_5301_;
}
v_reusejp_5301_:
{
return v___x_5302_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0___boxed(lean_object* v___x_5305_, lean_object* v_numParams_5306_, lean_object* v_name_5307_, lean_object* v_us_5308_, lean_object* v_args1_5309_, lean_object* v___x_5310_, lean_object* v_args2_5311_, lean_object* v___y_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_, lean_object* v___y_5315_, lean_object* v___y_5316_){
_start:
{
lean_object* v_res_5317_; 
v_res_5317_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0(v___x_5305_, v_numParams_5306_, v_name_5307_, v_us_5308_, v_args1_5309_, v___x_5310_, v_args2_5311_, v___y_5312_, v___y_5313_, v___y_5314_, v___y_5315_);
lean_dec(v___y_5315_);
lean_dec_ref(v___y_5314_);
lean_dec(v___y_5313_);
lean_dec_ref(v___y_5312_);
lean_dec_ref(v_args1_5309_);
return v_res_5317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1(lean_object* v_numParams_5318_, lean_object* v_name_5319_, lean_object* v_us_5320_, lean_object* v_ctorVal_5321_, lean_object* v_a_5322_, lean_object* v_args1_5323_, lean_object* v_x_5324_, lean_object* v___y_5325_, lean_object* v___y_5326_, lean_object* v___y_5327_, lean_object* v___y_5328_){
_start:
{
lean_object* v___x_5330_; lean_object* v___x_5331_; lean_object* v___f_5332_; lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v___x_5335_; 
v___x_5330_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_5318_);
lean_inc_ref_n(v_args1_5323_, 3);
v___x_5331_ = l_Array_toSubarray___redArg(v_args1_5323_, v___x_5330_, v_numParams_5318_);
v___f_5332_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0___boxed), 12, 6);
lean_closure_set(v___f_5332_, 0, v___x_5330_);
lean_closure_set(v___f_5332_, 1, v_numParams_5318_);
lean_closure_set(v___f_5332_, 2, v_name_5319_);
lean_closure_set(v___f_5332_, 3, v_us_5320_);
lean_closure_set(v___f_5332_, 4, v_args1_5323_);
lean_closure_set(v___f_5332_, 5, v___x_5331_);
v___x_5333_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_5334_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2___boxed), 11, 6);
lean_closure_set(v___x_5334_, 0, v_ctorVal_5321_);
lean_closure_set(v___x_5334_, 1, v_args1_5323_);
lean_closure_set(v___x_5334_, 2, v___f_5332_);
lean_closure_set(v___x_5334_, 3, v___x_5330_);
lean_closure_set(v___x_5334_, 4, v_a_5322_);
lean_closure_set(v___x_5334_, 5, v___x_5333_);
v___x_5335_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_args1_5323_, v___x_5334_, v___y_5325_, v___y_5326_, v___y_5327_, v___y_5328_);
return v___x_5335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1___boxed(lean_object* v_numParams_5336_, lean_object* v_name_5337_, lean_object* v_us_5338_, lean_object* v_ctorVal_5339_, lean_object* v_a_5340_, lean_object* v_args1_5341_, lean_object* v_x_5342_, lean_object* v___y_5343_, lean_object* v___y_5344_, lean_object* v___y_5345_, lean_object* v___y_5346_, lean_object* v___y_5347_){
_start:
{
lean_object* v_res_5348_; 
v_res_5348_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1(v_numParams_5336_, v_name_5337_, v_us_5338_, v_ctorVal_5339_, v_a_5340_, v_args1_5341_, v_x_5342_, v___y_5343_, v___y_5344_, v___y_5345_, v___y_5346_);
lean_dec(v___y_5346_);
lean_dec_ref(v___y_5345_);
lean_dec(v___y_5344_);
lean_dec_ref(v___y_5343_);
lean_dec_ref(v_x_5342_);
return v_res_5348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f(lean_object* v_ctorVal_5349_, lean_object* v_a_5350_, lean_object* v_a_5351_, lean_object* v_a_5352_, lean_object* v_a_5353_){
_start:
{
lean_object* v_toConstantVal_5355_; lean_object* v_numParams_5356_; lean_object* v_name_5357_; lean_object* v_levelParams_5358_; lean_object* v_type_5359_; lean_object* v___x_5360_; lean_object* v_us_5361_; lean_object* v___x_5362_; 
v_toConstantVal_5355_ = lean_ctor_get(v_ctorVal_5349_, 0);
v_numParams_5356_ = lean_ctor_get(v_ctorVal_5349_, 3);
lean_inc(v_numParams_5356_);
v_name_5357_ = lean_ctor_get(v_toConstantVal_5355_, 0);
lean_inc(v_name_5357_);
v_levelParams_5358_ = lean_ctor_get(v_toConstantVal_5355_, 1);
v_type_5359_ = lean_ctor_get(v_toConstantVal_5355_, 2);
v___x_5360_ = lean_box(0);
lean_inc(v_levelParams_5358_);
v_us_5361_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_5358_, v___x_5360_);
lean_inc_ref(v_type_5359_);
v___x_5362_ = l_Lean_Meta_elimOptParam(v_type_5359_, v_a_5352_, v_a_5353_);
if (lean_obj_tag(v___x_5362_) == 0)
{
lean_object* v_a_5363_; lean_object* v___f_5364_; uint8_t v___x_5365_; lean_object* v___x_5366_; 
v_a_5363_ = lean_ctor_get(v___x_5362_, 0);
lean_inc_n(v_a_5363_, 2);
lean_dec_ref_known(v___x_5362_, 1);
v___f_5364_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1___boxed), 12, 5);
lean_closure_set(v___f_5364_, 0, v_numParams_5356_);
lean_closure_set(v___f_5364_, 1, v_name_5357_);
lean_closure_set(v___f_5364_, 2, v_us_5361_);
lean_closure_set(v___f_5364_, 3, v_ctorVal_5349_);
lean_closure_set(v___f_5364_, 4, v_a_5363_);
v___x_5365_ = 0;
v___x_5366_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v_a_5363_, v___f_5364_, v___x_5365_, v_a_5350_, v_a_5351_, v_a_5352_, v_a_5353_);
return v___x_5366_;
}
else
{
lean_object* v_a_5367_; lean_object* v___x_5369_; uint8_t v_isShared_5370_; uint8_t v_isSharedCheck_5374_; 
lean_dec(v_us_5361_);
lean_dec(v_name_5357_);
lean_dec(v_numParams_5356_);
lean_dec_ref(v_ctorVal_5349_);
v_a_5367_ = lean_ctor_get(v___x_5362_, 0);
v_isSharedCheck_5374_ = !lean_is_exclusive(v___x_5362_);
if (v_isSharedCheck_5374_ == 0)
{
v___x_5369_ = v___x_5362_;
v_isShared_5370_ = v_isSharedCheck_5374_;
goto v_resetjp_5368_;
}
else
{
lean_inc(v_a_5367_);
lean_dec(v___x_5362_);
v___x_5369_ = lean_box(0);
v_isShared_5370_ = v_isSharedCheck_5374_;
goto v_resetjp_5368_;
}
v_resetjp_5368_:
{
lean_object* v___x_5372_; 
if (v_isShared_5370_ == 0)
{
v___x_5372_ = v___x_5369_;
goto v_reusejp_5371_;
}
else
{
lean_object* v_reuseFailAlloc_5373_; 
v_reuseFailAlloc_5373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5373_, 0, v_a_5367_);
v___x_5372_ = v_reuseFailAlloc_5373_;
goto v_reusejp_5371_;
}
v_reusejp_5371_:
{
return v___x_5372_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___boxed(lean_object* v_ctorVal_5375_, lean_object* v_a_5376_, lean_object* v_a_5377_, lean_object* v_a_5378_, lean_object* v_a_5379_, lean_object* v_a_5380_){
_start:
{
lean_object* v_res_5381_; 
v_res_5381_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f(v_ctorVal_5375_, v_a_5376_, v_a_5377_, v_a_5378_, v_a_5379_);
lean_dec(v_a_5379_);
lean_dec_ref(v_a_5378_);
lean_dec(v_a_5377_);
lean_dec_ref(v_a_5376_);
return v_res_5381_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1(void){
_start:
{
lean_object* v___x_5383_; lean_object* v___x_5384_; 
v___x_5383_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__0));
v___x_5384_ = l_Lean_stringToMessageData(v___x_5383_);
return v___x_5384_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(lean_object* v_ctorVal_5385_, lean_object* v_a_5386_, lean_object* v_a_5387_, lean_object* v_a_5388_, lean_object* v_a_5389_){
_start:
{
lean_object* v_toConstantVal_5391_; lean_object* v_name_5392_; lean_object* v___x_5393_; lean_object* v___x_5394_; lean_object* v___x_5395_; lean_object* v___x_5396_; lean_object* v___x_5397_; lean_object* v___x_5398_; 
v_toConstantVal_5391_ = lean_ctor_get(v_ctorVal_5385_, 0);
lean_inc_ref(v_toConstantVal_5391_);
lean_dec_ref(v_ctorVal_5385_);
v_name_5392_ = lean_ctor_get(v_toConstantVal_5391_, 0);
lean_inc(v_name_5392_);
lean_dec_ref(v_toConstantVal_5391_);
v___x_5393_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1);
v___x_5394_ = l_Lean_MessageData_ofName(v_name_5392_);
v___x_5395_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5395_, 0, v___x_5393_);
lean_ctor_set(v___x_5395_, 1, v___x_5394_);
v___x_5396_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_5397_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5397_, 0, v___x_5395_);
lean_ctor_set(v___x_5397_, 1, v___x_5396_);
v___x_5398_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_5397_, v_a_5386_, v_a_5387_, v_a_5388_, v_a_5389_);
return v___x_5398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___boxed(lean_object* v_ctorVal_5399_, lean_object* v_a_5400_, lean_object* v_a_5401_, lean_object* v_a_5402_, lean_object* v_a_5403_, lean_object* v_a_5404_){
_start:
{
lean_object* v_res_5405_; 
v_res_5405_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5399_, v_a_5400_, v_a_5401_, v_a_5402_, v_a_5403_);
lean_dec(v_a_5403_);
lean_dec_ref(v_a_5402_);
lean_dec(v_a_5401_);
lean_dec_ref(v_a_5400_);
return v_res_5405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj(lean_object* v_00_u03b1_5406_, lean_object* v_ctorVal_5407_, lean_object* v_a_5408_, lean_object* v_a_5409_, lean_object* v_a_5410_, lean_object* v_a_5411_){
_start:
{
lean_object* v___x_5413_; 
v___x_5413_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5407_, v_a_5408_, v_a_5409_, v_a_5410_, v_a_5411_);
return v___x_5413_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___boxed(lean_object* v_00_u03b1_5414_, lean_object* v_ctorVal_5415_, lean_object* v_a_5416_, lean_object* v_a_5417_, lean_object* v_a_5418_, lean_object* v_a_5419_, lean_object* v_a_5420_){
_start:
{
lean_object* v_res_5421_; 
v_res_5421_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj(v_00_u03b1_5414_, v_ctorVal_5415_, v_a_5416_, v_a_5417_, v_a_5418_, v_a_5419_);
lean_dec(v_a_5419_);
lean_dec_ref(v_a_5418_);
lean_dec(v_a_5417_);
lean_dec_ref(v_a_5416_);
return v_res_5421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(lean_object* v_type_5422_, lean_object* v_k_5423_, uint8_t v_cleanupAnnotations_5424_, uint8_t v_whnfType_5425_, lean_object* v___y_5426_, lean_object* v___y_5427_, lean_object* v___y_5428_, lean_object* v___y_5429_){
_start:
{
lean_object* v___f_5431_; lean_object* v___x_5432_; 
v___f_5431_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_5431_, 0, v_k_5423_);
v___x_5432_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_5422_, v___f_5431_, v_cleanupAnnotations_5424_, v_whnfType_5425_, v___y_5426_, v___y_5427_, v___y_5428_, v___y_5429_);
if (lean_obj_tag(v___x_5432_) == 0)
{
lean_object* v_a_5433_; lean_object* v___x_5435_; uint8_t v_isShared_5436_; uint8_t v_isSharedCheck_5440_; 
v_a_5433_ = lean_ctor_get(v___x_5432_, 0);
v_isSharedCheck_5440_ = !lean_is_exclusive(v___x_5432_);
if (v_isSharedCheck_5440_ == 0)
{
v___x_5435_ = v___x_5432_;
v_isShared_5436_ = v_isSharedCheck_5440_;
goto v_resetjp_5434_;
}
else
{
lean_inc(v_a_5433_);
lean_dec(v___x_5432_);
v___x_5435_ = lean_box(0);
v_isShared_5436_ = v_isSharedCheck_5440_;
goto v_resetjp_5434_;
}
v_resetjp_5434_:
{
lean_object* v___x_5438_; 
if (v_isShared_5436_ == 0)
{
v___x_5438_ = v___x_5435_;
goto v_reusejp_5437_;
}
else
{
lean_object* v_reuseFailAlloc_5439_; 
v_reuseFailAlloc_5439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5439_, 0, v_a_5433_);
v___x_5438_ = v_reuseFailAlloc_5439_;
goto v_reusejp_5437_;
}
v_reusejp_5437_:
{
return v___x_5438_;
}
}
}
else
{
lean_object* v_a_5441_; lean_object* v___x_5443_; uint8_t v_isShared_5444_; uint8_t v_isSharedCheck_5448_; 
v_a_5441_ = lean_ctor_get(v___x_5432_, 0);
v_isSharedCheck_5448_ = !lean_is_exclusive(v___x_5432_);
if (v_isSharedCheck_5448_ == 0)
{
v___x_5443_ = v___x_5432_;
v_isShared_5444_ = v_isSharedCheck_5448_;
goto v_resetjp_5442_;
}
else
{
lean_inc(v_a_5441_);
lean_dec(v___x_5432_);
v___x_5443_ = lean_box(0);
v_isShared_5444_ = v_isSharedCheck_5448_;
goto v_resetjp_5442_;
}
v_resetjp_5442_:
{
lean_object* v___x_5446_; 
if (v_isShared_5444_ == 0)
{
v___x_5446_ = v___x_5443_;
goto v_reusejp_5445_;
}
else
{
lean_object* v_reuseFailAlloc_5447_; 
v_reuseFailAlloc_5447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5447_, 0, v_a_5441_);
v___x_5446_ = v_reuseFailAlloc_5447_;
goto v_reusejp_5445_;
}
v_reusejp_5445_:
{
return v___x_5446_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg___boxed(lean_object* v_type_5449_, lean_object* v_k_5450_, lean_object* v_cleanupAnnotations_5451_, lean_object* v_whnfType_5452_, lean_object* v___y_5453_, lean_object* v___y_5454_, lean_object* v___y_5455_, lean_object* v___y_5456_, lean_object* v___y_5457_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_5458_; uint8_t v_whnfType_boxed_5459_; lean_object* v_res_5460_; 
v_cleanupAnnotations_boxed_5458_ = lean_unbox(v_cleanupAnnotations_5451_);
v_whnfType_boxed_5459_ = lean_unbox(v_whnfType_5452_);
v_res_5460_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(v_type_5449_, v_k_5450_, v_cleanupAnnotations_boxed_5458_, v_whnfType_boxed_5459_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_);
lean_dec(v___y_5456_);
lean_dec_ref(v___y_5455_);
lean_dec(v___y_5454_);
lean_dec_ref(v___y_5453_);
return v_res_5460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1(lean_object* v_00_u03b1_5461_, lean_object* v_type_5462_, lean_object* v_k_5463_, uint8_t v_cleanupAnnotations_5464_, uint8_t v_whnfType_5465_, lean_object* v___y_5466_, lean_object* v___y_5467_, lean_object* v___y_5468_, lean_object* v___y_5469_){
_start:
{
lean_object* v___x_5471_; 
v___x_5471_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(v_type_5462_, v_k_5463_, v_cleanupAnnotations_5464_, v_whnfType_5465_, v___y_5466_, v___y_5467_, v___y_5468_, v___y_5469_);
return v___x_5471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___boxed(lean_object* v_00_u03b1_5472_, lean_object* v_type_5473_, lean_object* v_k_5474_, lean_object* v_cleanupAnnotations_5475_, lean_object* v_whnfType_5476_, lean_object* v___y_5477_, lean_object* v___y_5478_, lean_object* v___y_5479_, lean_object* v___y_5480_, lean_object* v___y_5481_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_5482_; uint8_t v_whnfType_boxed_5483_; lean_object* v_res_5484_; 
v_cleanupAnnotations_boxed_5482_ = lean_unbox(v_cleanupAnnotations_5475_);
v_whnfType_boxed_5483_ = lean_unbox(v_whnfType_5476_);
v_res_5484_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1(v_00_u03b1_5472_, v_type_5473_, v_k_5474_, v_cleanupAnnotations_boxed_5482_, v_whnfType_boxed_5483_, v___y_5477_, v___y_5478_, v___y_5479_, v___y_5480_);
lean_dec(v___y_5480_);
lean_dec_ref(v___y_5479_);
lean_dec(v___y_5478_);
lean_dec_ref(v___y_5477_);
return v_res_5484_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0(lean_object* v_ctorVal_5485_, size_t v_sz_5486_, size_t v_i_5487_, lean_object* v_bs_5488_, lean_object* v___y_5489_, lean_object* v___y_5490_, lean_object* v___y_5491_, lean_object* v___y_5492_){
_start:
{
uint8_t v___x_5494_; 
v___x_5494_ = lean_usize_dec_lt(v_i_5487_, v_sz_5486_);
if (v___x_5494_ == 0)
{
lean_object* v___x_5495_; 
lean_dec_ref(v_ctorVal_5485_);
v___x_5495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5495_, 0, v_bs_5488_);
return v___x_5495_;
}
else
{
lean_object* v_v_5496_; lean_object* v___x_5497_; lean_object* v_bs_x27_5498_; lean_object* v_a_5500_; lean_object* v___y_5506_; lean_object* v_lhs_5517_; lean_object* v_rhs_5518_; lean_object* v___x_5520_; 
v_v_5496_ = lean_array_uget(v_bs_5488_, v_i_5487_);
v___x_5497_ = lean_unsigned_to_nat(0u);
v_bs_x27_5498_ = lean_array_uset(v_bs_5488_, v_i_5487_, v___x_5497_);
v___x_5520_ = lean_infer_type(v_v_5496_, v___y_5489_, v___y_5490_, v___y_5491_, v___y_5492_);
if (lean_obj_tag(v___x_5520_) == 0)
{
lean_object* v_a_5521_; lean_object* v___x_5522_; 
v_a_5521_ = lean_ctor_get(v___x_5520_, 0);
lean_inc(v_a_5521_);
lean_dec_ref_known(v___x_5520_, 1);
v___x_5522_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_a_5521_, v___y_5490_);
if (lean_obj_tag(v___x_5522_) == 0)
{
lean_object* v_a_5523_; lean_object* v___x_5524_; uint8_t v___x_5525_; 
v_a_5523_ = lean_ctor_get(v___x_5522_, 0);
lean_inc(v_a_5523_);
lean_dec_ref_known(v___x_5522_, 1);
v___x_5524_ = l_Lean_Expr_cleanupAnnotations(v_a_5523_);
lean_dec(v_a_5523_);
v___x_5525_ = l_Lean_Expr_isApp(v___x_5524_);
if (v___x_5525_ == 0)
{
lean_object* v___x_5526_; 
lean_dec_ref(v___x_5524_);
lean_inc_ref(v_ctorVal_5485_);
v___x_5526_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5485_, v___y_5489_, v___y_5490_, v___y_5491_, v___y_5492_);
v___y_5506_ = v___x_5526_;
goto v___jp_5505_;
}
else
{
lean_object* v___x_5527_; uint8_t v___x_5528_; 
v___x_5527_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5524_);
v___x_5528_ = l_Lean_Expr_isApp(v___x_5527_);
if (v___x_5528_ == 0)
{
lean_object* v___x_5529_; 
lean_dec_ref(v___x_5527_);
lean_dec_ref(v___x_5524_);
lean_inc_ref(v_ctorVal_5485_);
v___x_5529_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5485_, v___y_5489_, v___y_5490_, v___y_5491_, v___y_5492_);
v___y_5506_ = v___x_5529_;
goto v___jp_5505_;
}
else
{
lean_object* v___x_5530_; uint8_t v___x_5531_; 
v___x_5530_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5527_);
v___x_5531_ = l_Lean_Expr_isApp(v___x_5530_);
if (v___x_5531_ == 0)
{
lean_object* v___x_5532_; 
lean_dec_ref(v___x_5530_);
lean_dec_ref(v___x_5527_);
lean_dec_ref(v___x_5524_);
lean_inc_ref(v_ctorVal_5485_);
v___x_5532_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5485_, v___y_5489_, v___y_5490_, v___y_5491_, v___y_5492_);
v___y_5506_ = v___x_5532_;
goto v___jp_5505_;
}
else
{
lean_object* v_arg_5533_; lean_object* v___x_5534_; lean_object* v___x_5535_; uint8_t v___x_5536_; 
v_arg_5533_ = lean_ctor_get(v___x_5524_, 1);
lean_inc_ref(v_arg_5533_);
lean_dec_ref(v___x_5524_);
v___x_5534_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5530_);
v___x_5535_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__1));
v___x_5536_ = l_Lean_Expr_isConstOf(v___x_5534_, v___x_5535_);
if (v___x_5536_ == 0)
{
uint8_t v___x_5537_; 
lean_dec_ref(v___x_5527_);
v___x_5537_ = l_Lean_Expr_isApp(v___x_5534_);
if (v___x_5537_ == 0)
{
lean_object* v___x_5538_; 
lean_dec_ref(v___x_5534_);
lean_dec_ref(v_arg_5533_);
lean_dec_ref(v___x_5530_);
lean_inc_ref(v_ctorVal_5485_);
v___x_5538_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5485_, v___y_5489_, v___y_5490_, v___y_5491_, v___y_5492_);
v___y_5506_ = v___x_5538_;
goto v___jp_5505_;
}
else
{
lean_object* v___x_5539_; lean_object* v___x_5540_; uint8_t v___x_5541_; 
v___x_5539_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5534_);
lean_dec_ref(v___x_5534_);
v___x_5540_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__3));
v___x_5541_ = l_Lean_Expr_isConstOf(v___x_5539_, v___x_5540_);
lean_dec_ref(v___x_5539_);
if (v___x_5541_ == 0)
{
lean_object* v___x_5542_; 
lean_dec_ref(v_arg_5533_);
lean_dec_ref(v___x_5530_);
lean_inc_ref(v_ctorVal_5485_);
v___x_5542_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5485_, v___y_5489_, v___y_5490_, v___y_5491_, v___y_5492_);
v___y_5506_ = v___x_5542_;
goto v___jp_5505_;
}
else
{
lean_object* v_arg_5543_; 
v_arg_5543_ = lean_ctor_get(v___x_5530_, 1);
lean_inc_ref(v_arg_5543_);
lean_dec_ref(v___x_5530_);
v_lhs_5517_ = v_arg_5543_;
v_rhs_5518_ = v_arg_5533_;
goto v___jp_5516_;
}
}
}
else
{
lean_object* v_arg_5544_; 
lean_dec_ref(v___x_5534_);
lean_dec_ref(v___x_5530_);
v_arg_5544_ = lean_ctor_get(v___x_5527_, 1);
lean_inc_ref(v_arg_5544_);
lean_dec_ref(v___x_5527_);
v_lhs_5517_ = v_arg_5544_;
v_rhs_5518_ = v_arg_5533_;
goto v___jp_5516_;
}
}
}
}
}
else
{
lean_object* v_a_5545_; lean_object* v___x_5547_; uint8_t v_isShared_5548_; uint8_t v_isSharedCheck_5552_; 
lean_dec_ref(v_bs_x27_5498_);
lean_dec_ref(v_ctorVal_5485_);
v_a_5545_ = lean_ctor_get(v___x_5522_, 0);
v_isSharedCheck_5552_ = !lean_is_exclusive(v___x_5522_);
if (v_isSharedCheck_5552_ == 0)
{
v___x_5547_ = v___x_5522_;
v_isShared_5548_ = v_isSharedCheck_5552_;
goto v_resetjp_5546_;
}
else
{
lean_inc(v_a_5545_);
lean_dec(v___x_5522_);
v___x_5547_ = lean_box(0);
v_isShared_5548_ = v_isSharedCheck_5552_;
goto v_resetjp_5546_;
}
v_resetjp_5546_:
{
lean_object* v___x_5550_; 
if (v_isShared_5548_ == 0)
{
v___x_5550_ = v___x_5547_;
goto v_reusejp_5549_;
}
else
{
lean_object* v_reuseFailAlloc_5551_; 
v_reuseFailAlloc_5551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5551_, 0, v_a_5545_);
v___x_5550_ = v_reuseFailAlloc_5551_;
goto v_reusejp_5549_;
}
v_reusejp_5549_:
{
return v___x_5550_;
}
}
}
}
else
{
lean_object* v_a_5553_; lean_object* v___x_5555_; uint8_t v_isShared_5556_; uint8_t v_isSharedCheck_5560_; 
lean_dec_ref(v_bs_x27_5498_);
lean_dec_ref(v_ctorVal_5485_);
v_a_5553_ = lean_ctor_get(v___x_5520_, 0);
v_isSharedCheck_5560_ = !lean_is_exclusive(v___x_5520_);
if (v_isSharedCheck_5560_ == 0)
{
v___x_5555_ = v___x_5520_;
v_isShared_5556_ = v_isSharedCheck_5560_;
goto v_resetjp_5554_;
}
else
{
lean_inc(v_a_5553_);
lean_dec(v___x_5520_);
v___x_5555_ = lean_box(0);
v_isShared_5556_ = v_isSharedCheck_5560_;
goto v_resetjp_5554_;
}
v_resetjp_5554_:
{
lean_object* v___x_5558_; 
if (v_isShared_5556_ == 0)
{
v___x_5558_ = v___x_5555_;
goto v_reusejp_5557_;
}
else
{
lean_object* v_reuseFailAlloc_5559_; 
v_reuseFailAlloc_5559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5559_, 0, v_a_5553_);
v___x_5558_ = v_reuseFailAlloc_5559_;
goto v_reusejp_5557_;
}
v_reusejp_5557_:
{
return v___x_5558_;
}
}
}
v___jp_5499_:
{
size_t v___x_5501_; size_t v___x_5502_; lean_object* v___x_5503_; 
v___x_5501_ = ((size_t)1ULL);
v___x_5502_ = lean_usize_add(v_i_5487_, v___x_5501_);
v___x_5503_ = lean_array_uset(v_bs_x27_5498_, v_i_5487_, v_a_5500_);
v_i_5487_ = v___x_5502_;
v_bs_5488_ = v___x_5503_;
goto _start;
}
v___jp_5505_:
{
if (lean_obj_tag(v___y_5506_) == 0)
{
lean_object* v_a_5507_; 
v_a_5507_ = lean_ctor_get(v___y_5506_, 0);
lean_inc(v_a_5507_);
lean_dec_ref_known(v___y_5506_, 1);
v_a_5500_ = v_a_5507_;
goto v___jp_5499_;
}
else
{
lean_object* v_a_5508_; lean_object* v___x_5510_; uint8_t v_isShared_5511_; uint8_t v_isSharedCheck_5515_; 
lean_dec_ref(v_bs_x27_5498_);
lean_dec_ref(v_ctorVal_5485_);
v_a_5508_ = lean_ctor_get(v___y_5506_, 0);
v_isSharedCheck_5515_ = !lean_is_exclusive(v___y_5506_);
if (v_isSharedCheck_5515_ == 0)
{
v___x_5510_ = v___y_5506_;
v_isShared_5511_ = v_isSharedCheck_5515_;
goto v_resetjp_5509_;
}
else
{
lean_inc(v_a_5508_);
lean_dec(v___y_5506_);
v___x_5510_ = lean_box(0);
v_isShared_5511_ = v_isSharedCheck_5515_;
goto v_resetjp_5509_;
}
v_resetjp_5509_:
{
lean_object* v___x_5513_; 
if (v_isShared_5511_ == 0)
{
v___x_5513_ = v___x_5510_;
goto v_reusejp_5512_;
}
else
{
lean_object* v_reuseFailAlloc_5514_; 
v_reuseFailAlloc_5514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5514_, 0, v_a_5508_);
v___x_5513_ = v_reuseFailAlloc_5514_;
goto v_reusejp_5512_;
}
v_reusejp_5512_:
{
return v___x_5513_;
}
}
}
}
v___jp_5516_:
{
lean_object* v___x_5519_; 
v___x_5519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5519_, 0, v_lhs_5517_);
lean_ctor_set(v___x_5519_, 1, v_rhs_5518_);
v_a_5500_ = v___x_5519_;
goto v___jp_5499_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0___boxed(lean_object* v_ctorVal_5561_, lean_object* v_sz_5562_, lean_object* v_i_5563_, lean_object* v_bs_5564_, lean_object* v___y_5565_, lean_object* v___y_5566_, lean_object* v___y_5567_, lean_object* v___y_5568_, lean_object* v___y_5569_){
_start:
{
size_t v_sz_boxed_5570_; size_t v_i_boxed_5571_; lean_object* v_res_5572_; 
v_sz_boxed_5570_ = lean_unbox_usize(v_sz_5562_);
lean_dec(v_sz_5562_);
v_i_boxed_5571_ = lean_unbox_usize(v_i_5563_);
lean_dec(v_i_5563_);
v_res_5572_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0(v_ctorVal_5561_, v_sz_boxed_5570_, v_i_boxed_5571_, v_bs_5564_, v___y_5565_, v___y_5566_, v___y_5567_, v___y_5568_);
lean_dec(v___y_5568_);
lean_dec_ref(v___y_5567_);
lean_dec(v___y_5566_);
lean_dec_ref(v___y_5565_);
return v_res_5572_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1(void){
_start:
{
lean_object* v___x_5574_; lean_object* v___x_5575_; 
v___x_5574_ = lean_unsigned_to_nat(0u);
v___x_5575_ = l_Lean_Level_ofNat(v___x_5574_);
return v___x_5575_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0(lean_object* v_ctorVal_5576_, lean_object* v_us_5577_, lean_object* v_numIndices_5578_, lean_object* v_xs_5579_, lean_object* v_type_5580_, lean_object* v___y_5581_, lean_object* v___y_5582_, lean_object* v___y_5583_, lean_object* v___y_5584_){
_start:
{
lean_object* v_toConstantVal_5586_; lean_object* v_induct_5587_; lean_object* v_numParams_5588_; lean_object* v___x_5589_; lean_object* v_noConfusionName_5590_; lean_object* v___x_5591_; lean_object* v___x_5592_; lean_object* v___x_5593_; lean_object* v_noConfusion_5594_; lean_object* v_noConfusion_5595_; lean_object* v_lower_5597_; lean_object* v_upper_5598_; lean_object* v___x_5705_; lean_object* v___x_5706_; lean_object* v___x_5707_; lean_object* v___x_5708_; lean_object* v_n_5709_; uint8_t v___x_5710_; 
v_toConstantVal_5586_ = lean_ctor_get(v_ctorVal_5576_, 0);
v_induct_5587_ = lean_ctor_get(v_ctorVal_5576_, 1);
v_numParams_5588_ = lean_ctor_get(v_ctorVal_5576_, 3);
v___x_5589_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__0));
lean_inc(v_induct_5587_);
v_noConfusionName_5590_ = l_Lean_Name_str___override(v_induct_5587_, v___x_5589_);
v___x_5591_ = lean_unsigned_to_nat(0u);
v___x_5592_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1);
v___x_5593_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5593_, 0, v___x_5592_);
lean_ctor_set(v___x_5593_, 1, v_us_5577_);
v_noConfusion_5594_ = l_Lean_mkConst(v_noConfusionName_5590_, v___x_5593_);
v_noConfusion_5595_ = l_Lean_Expr_app___override(v_noConfusion_5594_, v_type_5580_);
v___x_5705_ = lean_array_get_size(v_xs_5579_);
v___x_5706_ = lean_nat_sub(v___x_5705_, v_numParams_5588_);
v___x_5707_ = lean_nat_sub(v___x_5706_, v_numIndices_5578_);
lean_dec(v___x_5706_);
v___x_5708_ = lean_unsigned_to_nat(1u);
v_n_5709_ = lean_nat_sub(v___x_5707_, v___x_5708_);
lean_dec(v___x_5707_);
v___x_5710_ = lean_nat_dec_le(v_n_5709_, v___x_5591_);
if (v___x_5710_ == 0)
{
v_lower_5597_ = v_n_5709_;
v_upper_5598_ = v___x_5705_;
goto v___jp_5596_;
}
else
{
lean_dec(v_n_5709_);
v_lower_5597_ = v___x_5591_;
v_upper_5598_ = v___x_5705_;
goto v___jp_5596_;
}
v___jp_5596_:
{
lean_object* v___x_5599_; lean_object* v___x_5600_; lean_object* v_eqs_5601_; size_t v_sz_5602_; size_t v___x_5603_; lean_object* v___x_5604_; 
lean_inc_ref(v_xs_5579_);
v___x_5599_ = l_Array_toSubarray___redArg(v_xs_5579_, v_lower_5597_, v_upper_5598_);
v___x_5600_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v_eqs_5601_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(v___x_5599_, v___x_5600_);
v_sz_5602_ = lean_array_size(v_eqs_5601_);
v___x_5603_ = ((size_t)0ULL);
lean_inc_ref(v_eqs_5601_);
lean_inc_ref(v_ctorVal_5576_);
v___x_5604_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0(v_ctorVal_5576_, v_sz_5602_, v___x_5603_, v_eqs_5601_, v___y_5581_, v___y_5582_, v___y_5583_, v___y_5584_);
if (lean_obj_tag(v___x_5604_) == 0)
{
lean_object* v_a_5605_; lean_object* v___x_5606_; lean_object* v_fst_5607_; lean_object* v_snd_5608_; lean_object* v___x_5609_; lean_object* v___x_5610_; lean_object* v___x_5611_; lean_object* v___x_5612_; 
v_a_5605_ = lean_ctor_get(v___x_5604_, 0);
lean_inc(v_a_5605_);
lean_dec_ref_known(v___x_5604_, 1);
v___x_5606_ = l_Array_unzip___redArg(v_a_5605_);
lean_dec(v_a_5605_);
v_fst_5607_ = lean_ctor_get(v___x_5606_, 0);
lean_inc(v_fst_5607_);
v_snd_5608_ = lean_ctor_get(v___x_5606_, 1);
lean_inc(v_snd_5608_);
lean_dec_ref(v___x_5606_);
v___x_5609_ = l_Lean_mkAppN(v_noConfusion_5595_, v_fst_5607_);
lean_dec(v_fst_5607_);
v___x_5610_ = l_Lean_mkAppN(v___x_5609_, v_snd_5608_);
lean_dec(v_snd_5608_);
v___x_5611_ = l_Lean_mkAppN(v___x_5610_, v_eqs_5601_);
lean_dec_ref(v_eqs_5601_);
lean_inc_ref(v___x_5611_);
v___x_5612_ = lean_infer_type(v___x_5611_, v___y_5581_, v___y_5582_, v___y_5583_, v___y_5584_);
if (lean_obj_tag(v___x_5612_) == 0)
{
lean_object* v_a_5613_; lean_object* v___x_5614_; 
v_a_5613_ = lean_ctor_get(v___x_5612_, 0);
lean_inc(v_a_5613_);
lean_dec_ref_known(v___x_5612_, 1);
v___x_5614_ = lean_whnf(v_a_5613_, v___y_5581_, v___y_5582_, v___y_5583_, v___y_5584_);
if (lean_obj_tag(v___x_5614_) == 0)
{
lean_object* v_a_5615_; 
v_a_5615_ = lean_ctor_get(v___x_5614_, 0);
lean_inc(v_a_5615_);
lean_dec_ref_known(v___x_5614_, 1);
if (lean_obj_tag(v_a_5615_) == 7)
{
lean_object* v_binderType_5616_; lean_object* v___x_5617_; lean_object* v___x_5618_; 
lean_inc_ref(v_toConstantVal_5586_);
lean_dec_ref(v_ctorVal_5576_);
v_binderType_5616_ = lean_ctor_get(v_a_5615_, 1);
lean_inc_ref(v_binderType_5616_);
lean_dec_ref_known(v_a_5615_, 3);
v___x_5617_ = lean_box(0);
v___x_5618_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_binderType_5616_, v___x_5617_, v___y_5581_, v___y_5582_, v___y_5583_, v___y_5584_);
if (lean_obj_tag(v___x_5618_) == 0)
{
lean_object* v_a_5619_; lean_object* v___x_5620_; lean_object* v___x_5621_; lean_object* v___x_5622_; 
v_a_5619_ = lean_ctor_get(v___x_5618_, 0);
lean_inc_n(v_a_5619_, 2);
lean_dec_ref_known(v___x_5618_, 1);
v___x_5620_ = l_Lean_Expr_app___override(v___x_5611_, v_a_5619_);
v___x_5621_ = l_Lean_Expr_mvarId_x21(v_a_5619_);
lean_dec(v_a_5619_);
v___x_5622_ = l_Lean_MVarId_intros(v___x_5621_, v___y_5581_, v___y_5582_, v___y_5583_, v___y_5584_);
if (lean_obj_tag(v___x_5622_) == 0)
{
lean_object* v_a_5623_; lean_object* v_snd_5624_; lean_object* v_name_5625_; lean_object* v___x_5626_; 
v_a_5623_ = lean_ctor_get(v___x_5622_, 0);
lean_inc(v_a_5623_);
lean_dec_ref_known(v___x_5622_, 1);
v_snd_5624_ = lean_ctor_get(v_a_5623_, 1);
lean_inc(v_snd_5624_);
lean_dec(v_a_5623_);
v_name_5625_ = lean_ctor_get(v_toConstantVal_5586_, 0);
lean_inc(v_name_5625_);
lean_dec_ref(v_toConstantVal_5586_);
v___x_5626_ = l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption(v_snd_5624_, v_name_5625_, v___y_5581_, v___y_5582_, v___y_5583_, v___y_5584_);
if (lean_obj_tag(v___x_5626_) == 0)
{
lean_object* v___x_5627_; lean_object* v_a_5628_; lean_object* v___x_5630_; uint8_t v_isShared_5631_; uint8_t v_isSharedCheck_5655_; 
lean_dec_ref_known(v___x_5626_, 1);
v___x_5627_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v___x_5620_, v___y_5582_);
v_a_5628_ = lean_ctor_get(v___x_5627_, 0);
v_isSharedCheck_5655_ = !lean_is_exclusive(v___x_5627_);
if (v_isSharedCheck_5655_ == 0)
{
v___x_5630_ = v___x_5627_;
v_isShared_5631_ = v_isSharedCheck_5655_;
goto v_resetjp_5629_;
}
else
{
lean_inc(v_a_5628_);
lean_dec(v___x_5627_);
v___x_5630_ = lean_box(0);
v_isShared_5631_ = v_isSharedCheck_5655_;
goto v_resetjp_5629_;
}
v_resetjp_5629_:
{
uint8_t v___x_5632_; uint8_t v___x_5633_; uint8_t v___x_5634_; lean_object* v___x_5635_; 
v___x_5632_ = 0;
v___x_5633_ = 1;
v___x_5634_ = 1;
v___x_5635_ = l_Lean_Meta_mkLambdaFVars(v_xs_5579_, v_a_5628_, v___x_5632_, v___x_5633_, v___x_5632_, v___x_5633_, v___x_5634_, v___y_5581_, v___y_5582_, v___y_5583_, v___y_5584_);
lean_dec_ref(v_xs_5579_);
if (lean_obj_tag(v___x_5635_) == 0)
{
lean_object* v_a_5636_; lean_object* v___x_5638_; uint8_t v_isShared_5639_; uint8_t v_isSharedCheck_5646_; 
v_a_5636_ = lean_ctor_get(v___x_5635_, 0);
v_isSharedCheck_5646_ = !lean_is_exclusive(v___x_5635_);
if (v_isSharedCheck_5646_ == 0)
{
v___x_5638_ = v___x_5635_;
v_isShared_5639_ = v_isSharedCheck_5646_;
goto v_resetjp_5637_;
}
else
{
lean_inc(v_a_5636_);
lean_dec(v___x_5635_);
v___x_5638_ = lean_box(0);
v_isShared_5639_ = v_isSharedCheck_5646_;
goto v_resetjp_5637_;
}
v_resetjp_5637_:
{
lean_object* v___x_5641_; 
if (v_isShared_5631_ == 0)
{
lean_ctor_set_tag(v___x_5630_, 1);
lean_ctor_set(v___x_5630_, 0, v_a_5636_);
v___x_5641_ = v___x_5630_;
goto v_reusejp_5640_;
}
else
{
lean_object* v_reuseFailAlloc_5645_; 
v_reuseFailAlloc_5645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5645_, 0, v_a_5636_);
v___x_5641_ = v_reuseFailAlloc_5645_;
goto v_reusejp_5640_;
}
v_reusejp_5640_:
{
lean_object* v___x_5643_; 
if (v_isShared_5639_ == 0)
{
lean_ctor_set(v___x_5638_, 0, v___x_5641_);
v___x_5643_ = v___x_5638_;
goto v_reusejp_5642_;
}
else
{
lean_object* v_reuseFailAlloc_5644_; 
v_reuseFailAlloc_5644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5644_, 0, v___x_5641_);
v___x_5643_ = v_reuseFailAlloc_5644_;
goto v_reusejp_5642_;
}
v_reusejp_5642_:
{
return v___x_5643_;
}
}
}
}
else
{
lean_object* v_a_5647_; lean_object* v___x_5649_; uint8_t v_isShared_5650_; uint8_t v_isSharedCheck_5654_; 
lean_del_object(v___x_5630_);
v_a_5647_ = lean_ctor_get(v___x_5635_, 0);
v_isSharedCheck_5654_ = !lean_is_exclusive(v___x_5635_);
if (v_isSharedCheck_5654_ == 0)
{
v___x_5649_ = v___x_5635_;
v_isShared_5650_ = v_isSharedCheck_5654_;
goto v_resetjp_5648_;
}
else
{
lean_inc(v_a_5647_);
lean_dec(v___x_5635_);
v___x_5649_ = lean_box(0);
v_isShared_5650_ = v_isSharedCheck_5654_;
goto v_resetjp_5648_;
}
v_resetjp_5648_:
{
lean_object* v___x_5652_; 
if (v_isShared_5650_ == 0)
{
v___x_5652_ = v___x_5649_;
goto v_reusejp_5651_;
}
else
{
lean_object* v_reuseFailAlloc_5653_; 
v_reuseFailAlloc_5653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5653_, 0, v_a_5647_);
v___x_5652_ = v_reuseFailAlloc_5653_;
goto v_reusejp_5651_;
}
v_reusejp_5651_:
{
return v___x_5652_;
}
}
}
}
}
else
{
lean_object* v_a_5656_; lean_object* v___x_5658_; uint8_t v_isShared_5659_; uint8_t v_isSharedCheck_5663_; 
lean_dec_ref(v___x_5620_);
lean_dec_ref(v_xs_5579_);
v_a_5656_ = lean_ctor_get(v___x_5626_, 0);
v_isSharedCheck_5663_ = !lean_is_exclusive(v___x_5626_);
if (v_isSharedCheck_5663_ == 0)
{
v___x_5658_ = v___x_5626_;
v_isShared_5659_ = v_isSharedCheck_5663_;
goto v_resetjp_5657_;
}
else
{
lean_inc(v_a_5656_);
lean_dec(v___x_5626_);
v___x_5658_ = lean_box(0);
v_isShared_5659_ = v_isSharedCheck_5663_;
goto v_resetjp_5657_;
}
v_resetjp_5657_:
{
lean_object* v___x_5661_; 
if (v_isShared_5659_ == 0)
{
v___x_5661_ = v___x_5658_;
goto v_reusejp_5660_;
}
else
{
lean_object* v_reuseFailAlloc_5662_; 
v_reuseFailAlloc_5662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5662_, 0, v_a_5656_);
v___x_5661_ = v_reuseFailAlloc_5662_;
goto v_reusejp_5660_;
}
v_reusejp_5660_:
{
return v___x_5661_;
}
}
}
}
else
{
lean_object* v_a_5664_; lean_object* v___x_5666_; uint8_t v_isShared_5667_; uint8_t v_isSharedCheck_5671_; 
lean_dec_ref(v___x_5620_);
lean_dec_ref(v_toConstantVal_5586_);
lean_dec_ref(v_xs_5579_);
v_a_5664_ = lean_ctor_get(v___x_5622_, 0);
v_isSharedCheck_5671_ = !lean_is_exclusive(v___x_5622_);
if (v_isSharedCheck_5671_ == 0)
{
v___x_5666_ = v___x_5622_;
v_isShared_5667_ = v_isSharedCheck_5671_;
goto v_resetjp_5665_;
}
else
{
lean_inc(v_a_5664_);
lean_dec(v___x_5622_);
v___x_5666_ = lean_box(0);
v_isShared_5667_ = v_isSharedCheck_5671_;
goto v_resetjp_5665_;
}
v_resetjp_5665_:
{
lean_object* v___x_5669_; 
if (v_isShared_5667_ == 0)
{
v___x_5669_ = v___x_5666_;
goto v_reusejp_5668_;
}
else
{
lean_object* v_reuseFailAlloc_5670_; 
v_reuseFailAlloc_5670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5670_, 0, v_a_5664_);
v___x_5669_ = v_reuseFailAlloc_5670_;
goto v_reusejp_5668_;
}
v_reusejp_5668_:
{
return v___x_5669_;
}
}
}
}
else
{
lean_object* v_a_5672_; lean_object* v___x_5674_; uint8_t v_isShared_5675_; uint8_t v_isSharedCheck_5679_; 
lean_dec_ref(v___x_5611_);
lean_dec_ref(v_toConstantVal_5586_);
lean_dec_ref(v_xs_5579_);
v_a_5672_ = lean_ctor_get(v___x_5618_, 0);
v_isSharedCheck_5679_ = !lean_is_exclusive(v___x_5618_);
if (v_isSharedCheck_5679_ == 0)
{
v___x_5674_ = v___x_5618_;
v_isShared_5675_ = v_isSharedCheck_5679_;
goto v_resetjp_5673_;
}
else
{
lean_inc(v_a_5672_);
lean_dec(v___x_5618_);
v___x_5674_ = lean_box(0);
v_isShared_5675_ = v_isSharedCheck_5679_;
goto v_resetjp_5673_;
}
v_resetjp_5673_:
{
lean_object* v___x_5677_; 
if (v_isShared_5675_ == 0)
{
v___x_5677_ = v___x_5674_;
goto v_reusejp_5676_;
}
else
{
lean_object* v_reuseFailAlloc_5678_; 
v_reuseFailAlloc_5678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5678_, 0, v_a_5672_);
v___x_5677_ = v_reuseFailAlloc_5678_;
goto v_reusejp_5676_;
}
v_reusejp_5676_:
{
return v___x_5677_;
}
}
}
}
else
{
lean_object* v___x_5680_; 
lean_dec(v_a_5615_);
lean_dec_ref(v___x_5611_);
lean_dec_ref(v_xs_5579_);
v___x_5680_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5576_, v___y_5581_, v___y_5582_, v___y_5583_, v___y_5584_);
return v___x_5680_;
}
}
else
{
lean_object* v_a_5681_; lean_object* v___x_5683_; uint8_t v_isShared_5684_; uint8_t v_isSharedCheck_5688_; 
lean_dec_ref(v___x_5611_);
lean_dec_ref(v_xs_5579_);
lean_dec_ref(v_ctorVal_5576_);
v_a_5681_ = lean_ctor_get(v___x_5614_, 0);
v_isSharedCheck_5688_ = !lean_is_exclusive(v___x_5614_);
if (v_isSharedCheck_5688_ == 0)
{
v___x_5683_ = v___x_5614_;
v_isShared_5684_ = v_isSharedCheck_5688_;
goto v_resetjp_5682_;
}
else
{
lean_inc(v_a_5681_);
lean_dec(v___x_5614_);
v___x_5683_ = lean_box(0);
v_isShared_5684_ = v_isSharedCheck_5688_;
goto v_resetjp_5682_;
}
v_resetjp_5682_:
{
lean_object* v___x_5686_; 
if (v_isShared_5684_ == 0)
{
v___x_5686_ = v___x_5683_;
goto v_reusejp_5685_;
}
else
{
lean_object* v_reuseFailAlloc_5687_; 
v_reuseFailAlloc_5687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5687_, 0, v_a_5681_);
v___x_5686_ = v_reuseFailAlloc_5687_;
goto v_reusejp_5685_;
}
v_reusejp_5685_:
{
return v___x_5686_;
}
}
}
}
else
{
lean_object* v_a_5689_; lean_object* v___x_5691_; uint8_t v_isShared_5692_; uint8_t v_isSharedCheck_5696_; 
lean_dec_ref(v___x_5611_);
lean_dec_ref(v_xs_5579_);
lean_dec_ref(v_ctorVal_5576_);
v_a_5689_ = lean_ctor_get(v___x_5612_, 0);
v_isSharedCheck_5696_ = !lean_is_exclusive(v___x_5612_);
if (v_isSharedCheck_5696_ == 0)
{
v___x_5691_ = v___x_5612_;
v_isShared_5692_ = v_isSharedCheck_5696_;
goto v_resetjp_5690_;
}
else
{
lean_inc(v_a_5689_);
lean_dec(v___x_5612_);
v___x_5691_ = lean_box(0);
v_isShared_5692_ = v_isSharedCheck_5696_;
goto v_resetjp_5690_;
}
v_resetjp_5690_:
{
lean_object* v___x_5694_; 
if (v_isShared_5692_ == 0)
{
v___x_5694_ = v___x_5691_;
goto v_reusejp_5693_;
}
else
{
lean_object* v_reuseFailAlloc_5695_; 
v_reuseFailAlloc_5695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5695_, 0, v_a_5689_);
v___x_5694_ = v_reuseFailAlloc_5695_;
goto v_reusejp_5693_;
}
v_reusejp_5693_:
{
return v___x_5694_;
}
}
}
}
else
{
lean_object* v_a_5697_; lean_object* v___x_5699_; uint8_t v_isShared_5700_; uint8_t v_isSharedCheck_5704_; 
lean_dec_ref(v_eqs_5601_);
lean_dec_ref(v_noConfusion_5595_);
lean_dec_ref(v_xs_5579_);
lean_dec_ref(v_ctorVal_5576_);
v_a_5697_ = lean_ctor_get(v___x_5604_, 0);
v_isSharedCheck_5704_ = !lean_is_exclusive(v___x_5604_);
if (v_isSharedCheck_5704_ == 0)
{
v___x_5699_ = v___x_5604_;
v_isShared_5700_ = v_isSharedCheck_5704_;
goto v_resetjp_5698_;
}
else
{
lean_inc(v_a_5697_);
lean_dec(v___x_5604_);
v___x_5699_ = lean_box(0);
v_isShared_5700_ = v_isSharedCheck_5704_;
goto v_resetjp_5698_;
}
v_resetjp_5698_:
{
lean_object* v___x_5702_; 
if (v_isShared_5700_ == 0)
{
v___x_5702_ = v___x_5699_;
goto v_reusejp_5701_;
}
else
{
lean_object* v_reuseFailAlloc_5703_; 
v_reuseFailAlloc_5703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5703_, 0, v_a_5697_);
v___x_5702_ = v_reuseFailAlloc_5703_;
goto v_reusejp_5701_;
}
v_reusejp_5701_:
{
return v___x_5702_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___boxed(lean_object* v_ctorVal_5711_, lean_object* v_us_5712_, lean_object* v_numIndices_5713_, lean_object* v_xs_5714_, lean_object* v_type_5715_, lean_object* v___y_5716_, lean_object* v___y_5717_, lean_object* v___y_5718_, lean_object* v___y_5719_, lean_object* v___y_5720_){
_start:
{
lean_object* v_res_5721_; 
v_res_5721_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0(v_ctorVal_5711_, v_us_5712_, v_numIndices_5713_, v_xs_5714_, v_type_5715_, v___y_5716_, v___y_5717_, v___y_5718_, v___y_5719_);
lean_dec(v___y_5719_);
lean_dec_ref(v___y_5718_);
lean_dec(v___y_5717_);
lean_dec_ref(v___y_5716_);
lean_dec(v_numIndices_5713_);
return v_res_5721_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f(lean_object* v_ctorVal_5722_, lean_object* v_typeInfo_5723_, lean_object* v_a_5724_, lean_object* v_a_5725_, lean_object* v_a_5726_, lean_object* v_a_5727_){
_start:
{
lean_object* v_thmType_5729_; lean_object* v_us_5730_; lean_object* v_numIndices_5731_; lean_object* v___f_5732_; uint8_t v___x_5733_; lean_object* v___x_5734_; 
v_thmType_5729_ = lean_ctor_get(v_typeInfo_5723_, 0);
lean_inc_ref(v_thmType_5729_);
v_us_5730_ = lean_ctor_get(v_typeInfo_5723_, 1);
lean_inc(v_us_5730_);
v_numIndices_5731_ = lean_ctor_get(v_typeInfo_5723_, 2);
lean_inc(v_numIndices_5731_);
lean_dec_ref(v_typeInfo_5723_);
v___f_5732_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___boxed), 10, 3);
lean_closure_set(v___f_5732_, 0, v_ctorVal_5722_);
lean_closure_set(v___f_5732_, 1, v_us_5730_);
lean_closure_set(v___f_5732_, 2, v_numIndices_5731_);
v___x_5733_ = 0;
v___x_5734_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(v_thmType_5729_, v___f_5732_, v___x_5733_, v___x_5733_, v_a_5724_, v_a_5725_, v_a_5726_, v_a_5727_);
return v___x_5734_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___boxed(lean_object* v_ctorVal_5735_, lean_object* v_typeInfo_5736_, lean_object* v_a_5737_, lean_object* v_a_5738_, lean_object* v_a_5739_, lean_object* v_a_5740_, lean_object* v_a_5741_){
_start:
{
lean_object* v_res_5742_; 
v_res_5742_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f(v_ctorVal_5735_, v_typeInfo_5736_, v_a_5737_, v_a_5738_, v_a_5739_, v_a_5740_);
lean_dec(v_a_5740_);
lean_dec_ref(v_a_5739_);
lean_dec(v_a_5738_);
lean_dec_ref(v_a_5737_);
return v_res_5742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHInjectiveTheoremNameFor(lean_object* v_ctorName_5745_){
_start:
{
lean_object* v___x_5746_; lean_object* v___x_5747_; 
v___x_5746_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_5747_ = l_Lean_Name_str___override(v_ctorName_5745_, v___x_5746_);
return v___x_5747_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f(lean_object* v_thmName_5748_, lean_object* v_ctorVal_5749_, lean_object* v_a_5750_, lean_object* v_a_5751_, lean_object* v_a_5752_, lean_object* v_a_5753_){
_start:
{
lean_object* v___x_5755_; 
lean_inc_ref(v_ctorVal_5749_);
v___x_5755_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f(v_ctorVal_5749_, v_a_5750_, v_a_5751_, v_a_5752_, v_a_5753_);
if (lean_obj_tag(v___x_5755_) == 0)
{
lean_object* v_a_5756_; lean_object* v___x_5758_; uint8_t v_isShared_5759_; uint8_t v_isSharedCheck_5817_; 
v_a_5756_ = lean_ctor_get(v___x_5755_, 0);
v_isSharedCheck_5817_ = !lean_is_exclusive(v___x_5755_);
if (v_isSharedCheck_5817_ == 0)
{
v___x_5758_ = v___x_5755_;
v_isShared_5759_ = v_isSharedCheck_5817_;
goto v_resetjp_5757_;
}
else
{
lean_inc(v_a_5756_);
lean_dec(v___x_5755_);
v___x_5758_ = lean_box(0);
v_isShared_5759_ = v_isSharedCheck_5817_;
goto v_resetjp_5757_;
}
v_resetjp_5757_:
{
if (lean_obj_tag(v_a_5756_) == 1)
{
lean_object* v_val_5760_; lean_object* v___x_5761_; 
lean_del_object(v___x_5758_);
v_val_5760_ = lean_ctor_get(v_a_5756_, 0);
lean_inc_n(v_val_5760_, 2);
lean_dec_ref_known(v_a_5756_, 1);
lean_inc_ref(v_ctorVal_5749_);
v___x_5761_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f(v_ctorVal_5749_, v_val_5760_, v_a_5750_, v_a_5751_, v_a_5752_, v_a_5753_);
if (lean_obj_tag(v___x_5761_) == 0)
{
lean_object* v_a_5762_; lean_object* v___x_5764_; uint8_t v_isShared_5765_; uint8_t v_isSharedCheck_5804_; 
v_a_5762_ = lean_ctor_get(v___x_5761_, 0);
v_isSharedCheck_5804_ = !lean_is_exclusive(v___x_5761_);
if (v_isSharedCheck_5804_ == 0)
{
v___x_5764_ = v___x_5761_;
v_isShared_5765_ = v_isSharedCheck_5804_;
goto v_resetjp_5763_;
}
else
{
lean_inc(v_a_5762_);
lean_dec(v___x_5761_);
v___x_5764_ = lean_box(0);
v_isShared_5765_ = v_isSharedCheck_5804_;
goto v_resetjp_5763_;
}
v_resetjp_5763_:
{
if (lean_obj_tag(v_a_5762_) == 1)
{
lean_object* v_toConstantVal_5766_; lean_object* v_val_5767_; lean_object* v___x_5769_; uint8_t v_isShared_5770_; uint8_t v_isSharedCheck_5799_; 
v_toConstantVal_5766_ = lean_ctor_get(v_ctorVal_5749_, 0);
lean_inc_ref(v_toConstantVal_5766_);
lean_dec_ref(v_ctorVal_5749_);
v_val_5767_ = lean_ctor_get(v_a_5762_, 0);
v_isSharedCheck_5799_ = !lean_is_exclusive(v_a_5762_);
if (v_isSharedCheck_5799_ == 0)
{
v___x_5769_ = v_a_5762_;
v_isShared_5770_ = v_isSharedCheck_5799_;
goto v_resetjp_5768_;
}
else
{
lean_inc(v_val_5767_);
lean_dec(v_a_5762_);
v___x_5769_ = lean_box(0);
v_isShared_5770_ = v_isSharedCheck_5799_;
goto v_resetjp_5768_;
}
v_resetjp_5768_:
{
lean_object* v_levelParams_5771_; lean_object* v___x_5773_; uint8_t v_isShared_5774_; uint8_t v_isSharedCheck_5796_; 
v_levelParams_5771_ = lean_ctor_get(v_toConstantVal_5766_, 1);
v_isSharedCheck_5796_ = !lean_is_exclusive(v_toConstantVal_5766_);
if (v_isSharedCheck_5796_ == 0)
{
lean_object* v_unused_5797_; lean_object* v_unused_5798_; 
v_unused_5797_ = lean_ctor_get(v_toConstantVal_5766_, 2);
lean_dec(v_unused_5797_);
v_unused_5798_ = lean_ctor_get(v_toConstantVal_5766_, 0);
lean_dec(v_unused_5798_);
v___x_5773_ = v_toConstantVal_5766_;
v_isShared_5774_ = v_isSharedCheck_5796_;
goto v_resetjp_5772_;
}
else
{
lean_inc(v_levelParams_5771_);
lean_dec(v_toConstantVal_5766_);
v___x_5773_ = lean_box(0);
v_isShared_5774_ = v_isSharedCheck_5796_;
goto v_resetjp_5772_;
}
v_resetjp_5772_:
{
lean_object* v_thmType_5775_; lean_object* v___x_5777_; uint8_t v_isShared_5778_; uint8_t v_isSharedCheck_5793_; 
v_thmType_5775_ = lean_ctor_get(v_val_5760_, 0);
v_isSharedCheck_5793_ = !lean_is_exclusive(v_val_5760_);
if (v_isSharedCheck_5793_ == 0)
{
lean_object* v_unused_5794_; lean_object* v_unused_5795_; 
v_unused_5794_ = lean_ctor_get(v_val_5760_, 2);
lean_dec(v_unused_5794_);
v_unused_5795_ = lean_ctor_get(v_val_5760_, 1);
lean_dec(v_unused_5795_);
v___x_5777_ = v_val_5760_;
v_isShared_5778_ = v_isSharedCheck_5793_;
goto v_resetjp_5776_;
}
else
{
lean_inc(v_thmType_5775_);
lean_dec(v_val_5760_);
v___x_5777_ = lean_box(0);
v_isShared_5778_ = v_isSharedCheck_5793_;
goto v_resetjp_5776_;
}
v_resetjp_5776_:
{
lean_object* v___x_5780_; 
lean_inc(v_thmName_5748_);
if (v_isShared_5774_ == 0)
{
lean_ctor_set(v___x_5773_, 2, v_thmType_5775_);
lean_ctor_set(v___x_5773_, 0, v_thmName_5748_);
v___x_5780_ = v___x_5773_;
goto v_reusejp_5779_;
}
else
{
lean_object* v_reuseFailAlloc_5792_; 
v_reuseFailAlloc_5792_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5792_, 0, v_thmName_5748_);
lean_ctor_set(v_reuseFailAlloc_5792_, 1, v_levelParams_5771_);
lean_ctor_set(v_reuseFailAlloc_5792_, 2, v_thmType_5775_);
v___x_5780_ = v_reuseFailAlloc_5792_;
goto v_reusejp_5779_;
}
v_reusejp_5779_:
{
lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v___x_5784_; 
v___x_5781_ = lean_box(0);
v___x_5782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5782_, 0, v_thmName_5748_);
lean_ctor_set(v___x_5782_, 1, v___x_5781_);
if (v_isShared_5778_ == 0)
{
lean_ctor_set(v___x_5777_, 2, v___x_5782_);
lean_ctor_set(v___x_5777_, 1, v_val_5767_);
lean_ctor_set(v___x_5777_, 0, v___x_5780_);
v___x_5784_ = v___x_5777_;
goto v_reusejp_5783_;
}
else
{
lean_object* v_reuseFailAlloc_5791_; 
v_reuseFailAlloc_5791_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5791_, 0, v___x_5780_);
lean_ctor_set(v_reuseFailAlloc_5791_, 1, v_val_5767_);
lean_ctor_set(v_reuseFailAlloc_5791_, 2, v___x_5782_);
v___x_5784_ = v_reuseFailAlloc_5791_;
goto v_reusejp_5783_;
}
v_reusejp_5783_:
{
lean_object* v___x_5786_; 
if (v_isShared_5770_ == 0)
{
lean_ctor_set(v___x_5769_, 0, v___x_5784_);
v___x_5786_ = v___x_5769_;
goto v_reusejp_5785_;
}
else
{
lean_object* v_reuseFailAlloc_5790_; 
v_reuseFailAlloc_5790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5790_, 0, v___x_5784_);
v___x_5786_ = v_reuseFailAlloc_5790_;
goto v_reusejp_5785_;
}
v_reusejp_5785_:
{
lean_object* v___x_5788_; 
if (v_isShared_5765_ == 0)
{
lean_ctor_set(v___x_5764_, 0, v___x_5786_);
v___x_5788_ = v___x_5764_;
goto v_reusejp_5787_;
}
else
{
lean_object* v_reuseFailAlloc_5789_; 
v_reuseFailAlloc_5789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5789_, 0, v___x_5786_);
v___x_5788_ = v_reuseFailAlloc_5789_;
goto v_reusejp_5787_;
}
v_reusejp_5787_:
{
return v___x_5788_;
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
lean_object* v___x_5800_; lean_object* v___x_5802_; 
lean_dec(v_a_5762_);
lean_dec(v_val_5760_);
lean_dec_ref(v_ctorVal_5749_);
lean_dec(v_thmName_5748_);
v___x_5800_ = lean_box(0);
if (v_isShared_5765_ == 0)
{
lean_ctor_set(v___x_5764_, 0, v___x_5800_);
v___x_5802_ = v___x_5764_;
goto v_reusejp_5801_;
}
else
{
lean_object* v_reuseFailAlloc_5803_; 
v_reuseFailAlloc_5803_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5803_, 0, v___x_5800_);
v___x_5802_ = v_reuseFailAlloc_5803_;
goto v_reusejp_5801_;
}
v_reusejp_5801_:
{
return v___x_5802_;
}
}
}
}
else
{
lean_object* v_a_5805_; lean_object* v___x_5807_; uint8_t v_isShared_5808_; uint8_t v_isSharedCheck_5812_; 
lean_dec(v_val_5760_);
lean_dec_ref(v_ctorVal_5749_);
lean_dec(v_thmName_5748_);
v_a_5805_ = lean_ctor_get(v___x_5761_, 0);
v_isSharedCheck_5812_ = !lean_is_exclusive(v___x_5761_);
if (v_isSharedCheck_5812_ == 0)
{
v___x_5807_ = v___x_5761_;
v_isShared_5808_ = v_isSharedCheck_5812_;
goto v_resetjp_5806_;
}
else
{
lean_inc(v_a_5805_);
lean_dec(v___x_5761_);
v___x_5807_ = lean_box(0);
v_isShared_5808_ = v_isSharedCheck_5812_;
goto v_resetjp_5806_;
}
v_resetjp_5806_:
{
lean_object* v___x_5810_; 
if (v_isShared_5808_ == 0)
{
v___x_5810_ = v___x_5807_;
goto v_reusejp_5809_;
}
else
{
lean_object* v_reuseFailAlloc_5811_; 
v_reuseFailAlloc_5811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5811_, 0, v_a_5805_);
v___x_5810_ = v_reuseFailAlloc_5811_;
goto v_reusejp_5809_;
}
v_reusejp_5809_:
{
return v___x_5810_;
}
}
}
}
else
{
lean_object* v___x_5813_; lean_object* v___x_5815_; 
lean_dec(v_a_5756_);
lean_dec_ref(v_ctorVal_5749_);
lean_dec(v_thmName_5748_);
v___x_5813_ = lean_box(0);
if (v_isShared_5759_ == 0)
{
lean_ctor_set(v___x_5758_, 0, v___x_5813_);
v___x_5815_ = v___x_5758_;
goto v_reusejp_5814_;
}
else
{
lean_object* v_reuseFailAlloc_5816_; 
v_reuseFailAlloc_5816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5816_, 0, v___x_5813_);
v___x_5815_ = v_reuseFailAlloc_5816_;
goto v_reusejp_5814_;
}
v_reusejp_5814_:
{
return v___x_5815_;
}
}
}
}
else
{
lean_object* v_a_5818_; lean_object* v___x_5820_; uint8_t v_isShared_5821_; uint8_t v_isSharedCheck_5825_; 
lean_dec_ref(v_ctorVal_5749_);
lean_dec(v_thmName_5748_);
v_a_5818_ = lean_ctor_get(v___x_5755_, 0);
v_isSharedCheck_5825_ = !lean_is_exclusive(v___x_5755_);
if (v_isSharedCheck_5825_ == 0)
{
v___x_5820_ = v___x_5755_;
v_isShared_5821_ = v_isSharedCheck_5825_;
goto v_resetjp_5819_;
}
else
{
lean_inc(v_a_5818_);
lean_dec(v___x_5755_);
v___x_5820_ = lean_box(0);
v_isShared_5821_ = v_isSharedCheck_5825_;
goto v_resetjp_5819_;
}
v_resetjp_5819_:
{
lean_object* v___x_5823_; 
if (v_isShared_5821_ == 0)
{
v___x_5823_ = v___x_5820_;
goto v_reusejp_5822_;
}
else
{
lean_object* v_reuseFailAlloc_5824_; 
v_reuseFailAlloc_5824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5824_, 0, v_a_5818_);
v___x_5823_ = v_reuseFailAlloc_5824_;
goto v_reusejp_5822_;
}
v_reusejp_5822_:
{
return v___x_5823_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f___boxed(lean_object* v_thmName_5826_, lean_object* v_ctorVal_5827_, lean_object* v_a_5828_, lean_object* v_a_5829_, lean_object* v_a_5830_, lean_object* v_a_5831_, lean_object* v_a_5832_){
_start:
{
lean_object* v_res_5833_; 
v_res_5833_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f(v_thmName_5826_, v_ctorVal_5827_, v_a_5828_, v_a_5829_, v_a_5830_, v_a_5831_);
lean_dec(v_a_5831_);
lean_dec_ref(v_a_5830_);
lean_dec(v_a_5829_);
lean_dec_ref(v_a_5828_);
return v_res_5833_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(lean_object* v_x_5834_){
_start:
{
lean_object* v___x_5835_; uint8_t v___x_5836_; 
v___x_5835_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_5836_ = lean_string_dec_eq(v_x_5834_, v___x_5835_);
return v___x_5836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object* v_x_5837_){
_start:
{
uint8_t v_res_5838_; lean_object* v_r_5839_; 
v_res_5838_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(v_x_5837_);
lean_dec_ref(v_x_5837_);
v_r_5839_ = lean_box(v_res_5838_);
return v_r_5839_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(lean_object* v_env_5840_, lean_object* v_n_5841_){
_start:
{
if (lean_obj_tag(v_n_5841_) == 1)
{
lean_object* v_pre_5842_; lean_object* v_str_5843_; lean_object* v___x_5844_; uint8_t v___x_5845_; 
v_pre_5842_ = lean_ctor_get(v_n_5841_, 0);
v_str_5843_ = lean_ctor_get(v_n_5841_, 1);
v___x_5844_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_5845_ = lean_string_dec_eq(v_str_5843_, v___x_5844_);
if (v___x_5845_ == 0)
{
return v___x_5845_;
}
else
{
uint8_t v___x_5846_; lean_object* v___x_5847_; 
v___x_5846_ = 0;
v___x_5847_ = l_Lean_Environment_find_x3f(v_env_5840_, v_pre_5842_, v___x_5846_);
if (lean_obj_tag(v___x_5847_) == 1)
{
lean_object* v_val_5848_; 
v_val_5848_ = lean_ctor_get(v___x_5847_, 0);
lean_inc(v_val_5848_);
lean_dec_ref_known(v___x_5847_, 1);
if (lean_obj_tag(v_val_5848_) == 6)
{
lean_object* v_val_5849_; lean_object* v_induct_5850_; lean_object* v___x_5851_; 
v_val_5849_ = lean_ctor_get(v_val_5848_, 0);
lean_inc_ref(v_val_5849_);
lean_dec_ref_known(v_val_5848_, 1);
v_induct_5850_ = lean_ctor_get(v_val_5849_, 1);
lean_inc(v_induct_5850_);
lean_dec_ref(v_val_5849_);
v___x_5851_ = l_Lean_Environment_find_x3f(v_env_5840_, v_induct_5850_, v___x_5846_);
lean_dec(v_induct_5850_);
if (lean_obj_tag(v___x_5851_) == 1)
{
lean_object* v_val_5852_; 
v_val_5852_ = lean_ctor_get(v___x_5851_, 0);
lean_inc(v_val_5852_);
lean_dec_ref_known(v___x_5851_, 1);
if (lean_obj_tag(v_val_5852_) == 5)
{
lean_object* v_val_5853_; uint8_t v_hasLargeElim_5854_; 
v_val_5853_ = lean_ctor_get(v_val_5852_, 0);
lean_inc_ref(v_val_5853_);
lean_dec_ref_known(v_val_5852_, 1);
v_hasLargeElim_5854_ = lean_ctor_get_uint8(v_val_5853_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_5853_);
if (v_hasLargeElim_5854_ == 1)
{
return v_hasLargeElim_5854_;
}
else
{
return v___x_5846_;
}
}
else
{
lean_dec(v_val_5852_);
return v___x_5846_;
}
}
else
{
lean_dec(v___x_5851_);
return v___x_5846_;
}
}
else
{
lean_dec(v_val_5848_);
return v___x_5846_;
}
}
else
{
lean_dec(v___x_5847_);
return v___x_5846_;
}
}
}
else
{
uint8_t v___x_5855_; 
v___x_5855_ = 0;
return v___x_5855_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object* v_env_5856_, lean_object* v_n_5857_){
_start:
{
uint8_t v_res_5858_; lean_object* v_r_5859_; 
v_res_5858_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(v_env_5856_, v_n_5857_);
lean_dec(v_n_5857_);
lean_dec_ref(v_env_5856_);
v_r_5859_ = lean_box(v_res_5858_);
return v_r_5859_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_5863_; lean_object* v___f_5864_; lean_object* v___x_5865_; 
v___f_5863_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_));
v___f_5864_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_));
v___x_5865_ = l_Lean_registerReservedNamePredicate(v___f_5863_, v___f_5864_);
return v___x_5865_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object* v_a_5866_){
_start:
{
lean_object* v_res_5867_; 
v_res_5867_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_();
return v_res_5867_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(lean_object* v_thm_5868_, lean_object* v___y_5869_){
_start:
{
lean_object* v___x_5871_; lean_object* v_env_5872_; lean_object* v_toConstantVal_5873_; lean_object* v_value_5874_; lean_object* v_all_5875_; lean_object* v_type_5882_; uint8_t v___x_5883_; 
v___x_5871_ = lean_st_ref_get(v___y_5869_);
v_env_5872_ = lean_ctor_get(v___x_5871_, 0);
lean_inc_ref_n(v_env_5872_, 2);
lean_dec(v___x_5871_);
v_toConstantVal_5873_ = lean_ctor_get(v_thm_5868_, 0);
v_value_5874_ = lean_ctor_get(v_thm_5868_, 1);
v_all_5875_ = lean_ctor_get(v_thm_5868_, 2);
v_type_5882_ = lean_ctor_get(v_toConstantVal_5873_, 2);
v___x_5883_ = l_Lean_Environment_hasUnsafe(v_env_5872_, v_type_5882_);
if (v___x_5883_ == 0)
{
uint8_t v___x_5884_; 
v___x_5884_ = l_Lean_Environment_hasUnsafe(v_env_5872_, v_value_5874_);
if (v___x_5884_ == 0)
{
lean_object* v___x_5885_; lean_object* v___x_5886_; 
v___x_5885_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5885_, 0, v_thm_5868_);
v___x_5886_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5886_, 0, v___x_5885_);
return v___x_5886_;
}
else
{
lean_inc(v_all_5875_);
lean_inc_ref(v_value_5874_);
lean_inc_ref(v_toConstantVal_5873_);
lean_dec_ref(v_thm_5868_);
goto v___jp_5876_;
}
}
else
{
lean_inc(v_all_5875_);
lean_inc_ref(v_value_5874_);
lean_inc_ref(v_toConstantVal_5873_);
lean_dec_ref(v_env_5872_);
lean_dec_ref(v_thm_5868_);
goto v___jp_5876_;
}
v___jp_5876_:
{
lean_object* v___x_5877_; uint8_t v___x_5878_; lean_object* v___x_5879_; lean_object* v___x_5880_; lean_object* v___x_5881_; 
v___x_5877_ = lean_box(0);
v___x_5878_ = 0;
v___x_5879_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_5879_, 0, v_toConstantVal_5873_);
lean_ctor_set(v___x_5879_, 1, v_value_5874_);
lean_ctor_set(v___x_5879_, 2, v___x_5877_);
lean_ctor_set(v___x_5879_, 3, v_all_5875_);
lean_ctor_set_uint8(v___x_5879_, sizeof(void*)*4, v___x_5878_);
v___x_5880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5880_, 0, v___x_5879_);
v___x_5881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5881_, 0, v___x_5880_);
return v___x_5881_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v_thm_5887_, lean_object* v___y_5888_, lean_object* v___y_5889_){
_start:
{
lean_object* v_res_5890_; 
v_res_5890_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(v_thm_5887_, v___y_5888_);
lean_dec(v___y_5888_);
return v_res_5890_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1(lean_object* v_thm_5891_, lean_object* v___y_5892_, lean_object* v___y_5893_, lean_object* v___y_5894_, lean_object* v___y_5895_){
_start:
{
lean_object* v___x_5897_; 
v___x_5897_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(v_thm_5891_, v___y_5895_);
return v___x_5897_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___boxed(lean_object* v_thm_5898_, lean_object* v___y_5899_, lean_object* v___y_5900_, lean_object* v___y_5901_, lean_object* v___y_5902_, lean_object* v___y_5903_){
_start:
{
lean_object* v_res_5904_; 
v_res_5904_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1(v_thm_5898_, v___y_5899_, v___y_5900_, v___y_5901_, v___y_5902_);
lean_dec(v___y_5902_);
lean_dec_ref(v___y_5901_);
lean_dec(v___y_5900_);
lean_dec_ref(v___y_5899_);
return v_res_5904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(lean_object* v_val_5905_, uint8_t v___x_5906_, lean_object* v___y_5907_, lean_object* v___y_5908_, lean_object* v___y_5909_, lean_object* v___y_5910_){
_start:
{
lean_object* v___x_5912_; lean_object* v_a_5913_; lean_object* v___x_5914_; 
v___x_5912_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(v_val_5905_, v___y_5910_);
v_a_5913_ = lean_ctor_get(v___x_5912_, 0);
lean_inc(v_a_5913_);
lean_dec_ref(v___x_5912_);
v___x_5914_ = l_Lean_addDecl(v_a_5913_, v___x_5906_, v___y_5909_, v___y_5910_);
return v___x_5914_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object* v_val_5915_, lean_object* v___x_5916_, lean_object* v___y_5917_, lean_object* v___y_5918_, lean_object* v___y_5919_, lean_object* v___y_5920_, lean_object* v___y_5921_){
_start:
{
uint8_t v___x_5141__boxed_5922_; lean_object* v_res_5923_; 
v___x_5141__boxed_5922_ = lean_unbox(v___x_5916_);
v_res_5923_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(v_val_5915_, v___x_5141__boxed_5922_, v___y_5917_, v___y_5918_, v___y_5919_, v___y_5920_);
lean_dec(v___y_5920_);
lean_dec_ref(v___y_5919_);
lean_dec(v___y_5918_);
lean_dec_ref(v___y_5917_);
return v_res_5923_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(lean_object* v_msg_5924_, lean_object* v_declHint_5925_, lean_object* v___y_5926_){
_start:
{
lean_object* v___x_5928_; lean_object* v___x_5929_; lean_object* v_env_5930_; uint8_t v___x_5931_; 
v___x_5928_ = lean_box(0);
v___x_5929_ = lean_st_ref_get(v___y_5926_);
v_env_5930_ = lean_ctor_get(v___x_5929_, 0);
lean_inc_ref(v_env_5930_);
lean_dec(v___x_5929_);
v___x_5931_ = l_Lean_Name_isAnonymous(v_declHint_5925_);
if (v___x_5931_ == 0)
{
uint8_t v_isExporting_5932_; 
v_isExporting_5932_ = lean_ctor_get_uint8(v_env_5930_, sizeof(void*)*13);
if (v_isExporting_5932_ == 0)
{
lean_object* v___x_5933_; 
lean_dec_ref(v_env_5930_);
lean_dec(v_declHint_5925_);
v___x_5933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5933_, 0, v_msg_5924_);
return v___x_5933_;
}
else
{
lean_object* v___x_5934_; uint8_t v___x_5935_; 
lean_inc_ref(v_env_5930_);
v___x_5934_ = l_Lean_Environment_setExporting(v_env_5930_, v___x_5931_);
v___x_5935_ = l_Lean_Environment_contains(v___x_5934_, v_declHint_5925_, v_isExporting_5932_);
if (v___x_5935_ == 0)
{
lean_object* v___x_5936_; 
lean_dec_ref(v___x_5934_);
lean_dec_ref(v_env_5930_);
lean_dec(v_declHint_5925_);
v___x_5936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5936_, 0, v_msg_5924_);
return v___x_5936_;
}
else
{
lean_object* v___x_5937_; lean_object* v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; lean_object* v___x_5942_; lean_object* v___x_5943_; lean_object* v_c_5944_; lean_object* v___x_5945_; 
v___x_5937_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1);
v___x_5938_ = lean_unsigned_to_nat(32u);
v___x_5939_ = lean_mk_empty_array_with_capacity(v___x_5938_);
lean_dec_ref(v___x_5939_);
v___x_5940_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4);
v___x_5941_ = l_Lean_Options_empty;
lean_inc_ref(v___x_5934_);
v___x_5942_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5942_, 0, v___x_5934_);
lean_ctor_set(v___x_5942_, 1, v___x_5937_);
lean_ctor_set(v___x_5942_, 2, v___x_5940_);
lean_ctor_set(v___x_5942_, 3, v___x_5941_);
lean_inc(v_declHint_5925_);
v___x_5943_ = l_Lean_MessageData_ofConstName(v_declHint_5925_, v___x_5931_);
v_c_5944_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_5944_, 0, v___x_5942_);
lean_ctor_set(v_c_5944_, 1, v___x_5943_);
v___x_5945_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_5934_, v_declHint_5925_);
lean_dec_ref(v___x_5934_);
if (lean_obj_tag(v___x_5945_) == 0)
{
lean_object* v___x_5946_; lean_object* v___x_5947_; lean_object* v___x_5948_; lean_object* v___x_5949_; lean_object* v___x_5950_; lean_object* v___x_5951_; lean_object* v___x_5952_; 
lean_dec_ref(v_env_5930_);
lean_dec(v_declHint_5925_);
v___x_5946_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_5947_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5947_, 0, v___x_5946_);
lean_ctor_set(v___x_5947_, 1, v_c_5944_);
v___x_5948_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8);
v___x_5949_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5949_, 0, v___x_5947_);
lean_ctor_set(v___x_5949_, 1, v___x_5948_);
v___x_5950_ = l_Lean_MessageData_note(v___x_5949_);
v___x_5951_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5951_, 0, v_msg_5924_);
lean_ctor_set(v___x_5951_, 1, v___x_5950_);
v___x_5952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5952_, 0, v___x_5951_);
return v___x_5952_;
}
else
{
lean_object* v_val_5953_; lean_object* v___x_5955_; uint8_t v_isShared_5956_; uint8_t v_isSharedCheck_6006_; 
v_val_5953_ = lean_ctor_get(v___x_5945_, 0);
v_isSharedCheck_6006_ = !lean_is_exclusive(v___x_5945_);
if (v_isSharedCheck_6006_ == 0)
{
v___x_5955_ = v___x_5945_;
v_isShared_5956_ = v_isSharedCheck_6006_;
goto v_resetjp_5954_;
}
else
{
lean_inc(v_val_5953_);
lean_dec(v___x_5945_);
v___x_5955_ = lean_box(0);
v_isShared_5956_ = v_isSharedCheck_6006_;
goto v_resetjp_5954_;
}
v_resetjp_5954_:
{
lean_object* v___x_5957_; lean_object* v_modules_5958_; lean_object* v_moduleNames_5959_; lean_object* v_mod_5960_; uint8_t v___x_5975_; 
v___x_5957_ = l_Lean_Environment_header(v_env_5930_);
lean_dec_ref(v_env_5930_);
v_modules_5958_ = lean_ctor_get(v___x_5957_, 3);
lean_inc_ref(v_modules_5958_);
v_moduleNames_5959_ = lean_ctor_get(v___x_5957_, 4);
lean_inc_ref(v_moduleNames_5959_);
lean_dec_ref(v___x_5957_);
v_mod_5960_ = lean_array_get(v___x_5928_, v_moduleNames_5959_, v_val_5953_);
lean_dec_ref(v_moduleNames_5959_);
v___x_5975_ = l_Lean_isPrivateName(v_declHint_5925_);
lean_dec(v_declHint_5925_);
if (v___x_5975_ == 0)
{
lean_object* v___x_5976_; uint8_t v___x_5977_; 
v___x_5976_ = lean_array_get_size(v_modules_5958_);
v___x_5977_ = lean_nat_dec_lt(v_val_5953_, v___x_5976_);
if (v___x_5977_ == 0)
{
lean_dec_ref(v_modules_5958_);
lean_dec(v_val_5953_);
goto v___jp_5961_;
}
else
{
lean_object* v___x_5978_; lean_object* v_toImport_5979_; uint8_t v_isExported_5980_; 
v___x_5978_ = lean_array_fget(v_modules_5958_, v_val_5953_);
lean_dec(v_val_5953_);
lean_dec_ref(v_modules_5958_);
v_toImport_5979_ = lean_ctor_get(v___x_5978_, 0);
lean_inc_ref(v_toImport_5979_);
lean_dec(v___x_5978_);
v_isExported_5980_ = lean_ctor_get_uint8(v_toImport_5979_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_5979_);
if (v_isExported_5980_ == 0)
{
goto v___jp_5961_;
}
else
{
lean_object* v___x_5981_; lean_object* v___x_5982_; lean_object* v___x_5983_; lean_object* v___x_5984_; lean_object* v___x_5985_; lean_object* v___x_5986_; lean_object* v___x_5987_; lean_object* v___x_5988_; lean_object* v___x_5989_; lean_object* v___x_5990_; lean_object* v___x_5991_; lean_object* v___x_5992_; lean_object* v___x_5993_; lean_object* v___x_5994_; 
lean_del_object(v___x_5955_);
v___x_5981_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16);
v___x_5982_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5982_, 0, v___x_5981_);
lean_ctor_set(v___x_5982_, 1, v_c_5944_);
v___x_5983_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18);
v___x_5984_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5984_, 0, v___x_5982_);
lean_ctor_set(v___x_5984_, 1, v___x_5983_);
v___x_5985_ = l_Lean_MessageData_ofName(v_mod_5960_);
lean_inc_ref(v___x_5985_);
v___x_5986_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5986_, 0, v___x_5984_);
lean_ctor_set(v___x_5986_, 1, v___x_5985_);
v___x_5987_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20);
v___x_5988_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5988_, 0, v___x_5986_);
lean_ctor_set(v___x_5988_, 1, v___x_5987_);
v___x_5989_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5989_, 0, v___x_5988_);
lean_ctor_set(v___x_5989_, 1, v___x_5985_);
v___x_5990_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22);
v___x_5991_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5991_, 0, v___x_5989_);
lean_ctor_set(v___x_5991_, 1, v___x_5990_);
v___x_5992_ = l_Lean_MessageData_note(v___x_5991_);
v___x_5993_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5993_, 0, v_msg_5924_);
lean_ctor_set(v___x_5993_, 1, v___x_5992_);
v___x_5994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5994_, 0, v___x_5993_);
return v___x_5994_;
}
}
}
else
{
lean_object* v___x_5995_; lean_object* v___x_5996_; lean_object* v___x_5997_; lean_object* v___x_5998_; lean_object* v___x_5999_; lean_object* v___x_6000_; lean_object* v___x_6001_; lean_object* v___x_6002_; lean_object* v___x_6003_; lean_object* v___x_6004_; lean_object* v___x_6005_; 
lean_dec_ref(v_modules_5958_);
lean_del_object(v___x_5955_);
lean_dec(v_val_5953_);
v___x_5995_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_5996_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5996_, 0, v___x_5995_);
lean_ctor_set(v___x_5996_, 1, v_c_5944_);
v___x_5997_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24);
v___x_5998_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5998_, 0, v___x_5996_);
lean_ctor_set(v___x_5998_, 1, v___x_5997_);
v___x_5999_ = l_Lean_MessageData_ofName(v_mod_5960_);
v___x_6000_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6000_, 0, v___x_5998_);
lean_ctor_set(v___x_6000_, 1, v___x_5999_);
v___x_6001_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26);
v___x_6002_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6002_, 0, v___x_6000_);
lean_ctor_set(v___x_6002_, 1, v___x_6001_);
v___x_6003_ = l_Lean_MessageData_note(v___x_6002_);
v___x_6004_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6004_, 0, v_msg_5924_);
lean_ctor_set(v___x_6004_, 1, v___x_6003_);
v___x_6005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6005_, 0, v___x_6004_);
return v___x_6005_;
}
v___jp_5961_:
{
lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; lean_object* v___x_5966_; lean_object* v___x_5967_; lean_object* v___x_5968_; lean_object* v___x_5969_; lean_object* v___x_5970_; lean_object* v___x_5971_; lean_object* v___x_5973_; 
v___x_5962_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10);
v___x_5963_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5963_, 0, v___x_5962_);
lean_ctor_set(v___x_5963_, 1, v_c_5944_);
v___x_5964_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12);
v___x_5965_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5965_, 0, v___x_5963_);
lean_ctor_set(v___x_5965_, 1, v___x_5964_);
v___x_5966_ = l_Lean_MessageData_ofName(v_mod_5960_);
v___x_5967_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5967_, 0, v___x_5965_);
lean_ctor_set(v___x_5967_, 1, v___x_5966_);
v___x_5968_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14);
v___x_5969_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5969_, 0, v___x_5967_);
lean_ctor_set(v___x_5969_, 1, v___x_5968_);
v___x_5970_ = l_Lean_MessageData_note(v___x_5969_);
v___x_5971_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5971_, 0, v_msg_5924_);
lean_ctor_set(v___x_5971_, 1, v___x_5970_);
if (v_isShared_5956_ == 0)
{
lean_ctor_set_tag(v___x_5955_, 0);
lean_ctor_set(v___x_5955_, 0, v___x_5971_);
v___x_5973_ = v___x_5955_;
goto v_reusejp_5972_;
}
else
{
lean_object* v_reuseFailAlloc_5974_; 
v_reuseFailAlloc_5974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5974_, 0, v___x_5971_);
v___x_5973_ = v_reuseFailAlloc_5974_;
goto v_reusejp_5972_;
}
v_reusejp_5972_:
{
return v___x_5973_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_6007_; 
lean_dec_ref(v_env_5930_);
lean_dec(v_declHint_5925_);
v___x_6007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6007_, 0, v_msg_5924_);
return v___x_6007_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_msg_6008_, lean_object* v_declHint_6009_, lean_object* v___y_6010_, lean_object* v___y_6011_){
_start:
{
lean_object* v_res_6012_; 
v_res_6012_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(v_msg_6008_, v_declHint_6009_, v___y_6010_);
lean_dec(v___y_6010_);
return v_res_6012_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object* v_msg_6013_, lean_object* v_declHint_6014_, lean_object* v___y_6015_, lean_object* v___y_6016_){
_start:
{
lean_object* v___x_6018_; lean_object* v_a_6019_; lean_object* v___x_6021_; uint8_t v_isShared_6022_; uint8_t v_isSharedCheck_6028_; 
v___x_6018_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(v_msg_6013_, v_declHint_6014_, v___y_6016_);
v_a_6019_ = lean_ctor_get(v___x_6018_, 0);
v_isSharedCheck_6028_ = !lean_is_exclusive(v___x_6018_);
if (v_isSharedCheck_6028_ == 0)
{
v___x_6021_ = v___x_6018_;
v_isShared_6022_ = v_isSharedCheck_6028_;
goto v_resetjp_6020_;
}
else
{
lean_inc(v_a_6019_);
lean_dec(v___x_6018_);
v___x_6021_ = lean_box(0);
v_isShared_6022_ = v_isSharedCheck_6028_;
goto v_resetjp_6020_;
}
v_resetjp_6020_:
{
lean_object* v___x_6023_; lean_object* v___x_6024_; lean_object* v___x_6026_; 
v___x_6023_ = l_Lean_unknownIdentifierMessageTag;
v___x_6024_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6024_, 0, v___x_6023_);
lean_ctor_set(v___x_6024_, 1, v_a_6019_);
if (v_isShared_6022_ == 0)
{
lean_ctor_set(v___x_6021_, 0, v___x_6024_);
v___x_6026_ = v___x_6021_;
goto v_reusejp_6025_;
}
else
{
lean_object* v_reuseFailAlloc_6027_; 
v_reuseFailAlloc_6027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6027_, 0, v___x_6024_);
v___x_6026_ = v_reuseFailAlloc_6027_;
goto v_reusejp_6025_;
}
v_reusejp_6025_:
{
return v___x_6026_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_6029_, lean_object* v_declHint_6030_, lean_object* v___y_6031_, lean_object* v___y_6032_, lean_object* v___y_6033_){
_start:
{
lean_object* v_res_6034_; 
v_res_6034_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_6029_, v_declHint_6030_, v___y_6031_, v___y_6032_);
lean_dec(v___y_6032_);
lean_dec_ref(v___y_6031_);
return v_res_6034_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9(lean_object* v_msgData_6035_, lean_object* v___y_6036_, lean_object* v___y_6037_){
_start:
{
lean_object* v___x_6039_; lean_object* v_toCold_6040_; lean_object* v_env_6041_; lean_object* v_options_6042_; uint8_t v___x_6043_; lean_object* v_env_6044_; lean_object* v___x_6045_; lean_object* v___x_6046_; lean_object* v___x_6047_; lean_object* v___x_6048_; lean_object* v___x_6049_; lean_object* v___x_6050_; lean_object* v___x_6051_; 
v___x_6039_ = lean_st_ref_get(v___y_6037_);
v_toCold_6040_ = lean_ctor_get(v___y_6036_, 0);
v_env_6041_ = lean_ctor_get(v___x_6039_, 0);
lean_inc_ref(v_env_6041_);
lean_dec(v___x_6039_);
v_options_6042_ = lean_ctor_get(v_toCold_6040_, 2);
v___x_6043_ = 0;
v_env_6044_ = l_Lean_Environment_setRecordingDeps(v_env_6041_, v___x_6043_);
v___x_6045_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1);
v___x_6046_ = lean_unsigned_to_nat(32u);
v___x_6047_ = lean_mk_empty_array_with_capacity(v___x_6046_);
lean_dec_ref(v___x_6047_);
v___x_6048_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4);
lean_inc_ref(v_options_6042_);
v___x_6049_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6049_, 0, v_env_6044_);
lean_ctor_set(v___x_6049_, 1, v___x_6045_);
lean_ctor_set(v___x_6049_, 2, v___x_6048_);
lean_ctor_set(v___x_6049_, 3, v_options_6042_);
v___x_6050_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_6050_, 0, v___x_6049_);
lean_ctor_set(v___x_6050_, 1, v_msgData_6035_);
v___x_6051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6051_, 0, v___x_6050_);
return v___x_6051_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9___boxed(lean_object* v_msgData_6052_, lean_object* v___y_6053_, lean_object* v___y_6054_, lean_object* v___y_6055_){
_start:
{
lean_object* v_res_6056_; 
v_res_6056_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9(v_msgData_6052_, v___y_6053_, v___y_6054_);
lean_dec(v___y_6054_);
lean_dec_ref(v___y_6053_);
return v_res_6056_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(lean_object* v_msg_6057_, lean_object* v___y_6058_, lean_object* v___y_6059_){
_start:
{
lean_object* v_ref_6061_; lean_object* v___x_6062_; lean_object* v_a_6063_; lean_object* v___x_6065_; uint8_t v_isShared_6066_; uint8_t v_isSharedCheck_6071_; 
v_ref_6061_ = lean_ctor_get(v___y_6058_, 2);
v___x_6062_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9(v_msg_6057_, v___y_6058_, v___y_6059_);
v_a_6063_ = lean_ctor_get(v___x_6062_, 0);
v_isSharedCheck_6071_ = !lean_is_exclusive(v___x_6062_);
if (v_isSharedCheck_6071_ == 0)
{
v___x_6065_ = v___x_6062_;
v_isShared_6066_ = v_isSharedCheck_6071_;
goto v_resetjp_6064_;
}
else
{
lean_inc(v_a_6063_);
lean_dec(v___x_6062_);
v___x_6065_ = lean_box(0);
v_isShared_6066_ = v_isSharedCheck_6071_;
goto v_resetjp_6064_;
}
v_resetjp_6064_:
{
lean_object* v___x_6067_; lean_object* v___x_6069_; 
lean_inc(v_ref_6061_);
v___x_6067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6067_, 0, v_ref_6061_);
lean_ctor_set(v___x_6067_, 1, v_a_6063_);
if (v_isShared_6066_ == 0)
{
lean_ctor_set_tag(v___x_6065_, 1);
lean_ctor_set(v___x_6065_, 0, v___x_6067_);
v___x_6069_ = v___x_6065_;
goto v_reusejp_6068_;
}
else
{
lean_object* v_reuseFailAlloc_6070_; 
v_reuseFailAlloc_6070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6070_, 0, v___x_6067_);
v___x_6069_ = v_reuseFailAlloc_6070_;
goto v_reusejp_6068_;
}
v_reusejp_6068_:
{
return v___x_6069_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg___boxed(lean_object* v_msg_6072_, lean_object* v___y_6073_, lean_object* v___y_6074_, lean_object* v___y_6075_){
_start:
{
lean_object* v_res_6076_; 
v_res_6076_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(v_msg_6072_, v___y_6073_, v___y_6074_);
lean_dec(v___y_6074_);
lean_dec_ref(v___y_6073_);
return v_res_6076_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(lean_object* v_ref_6077_, lean_object* v_msg_6078_, lean_object* v___y_6079_, lean_object* v___y_6080_){
_start:
{
lean_object* v_toCold_6082_; lean_object* v_currRecDepth_6083_; lean_object* v_ref_6084_; uint16_t v_optionFlags_6085_; uint8_t v_suppressElabErrors_6086_; uint8_t v_checkDeprecated_6087_; uint8_t v_isRecordingDeps_6088_; lean_object* v_ref_6089_; lean_object* v___x_6090_; lean_object* v___x_6091_; 
v_toCold_6082_ = lean_ctor_get(v___y_6079_, 0);
v_currRecDepth_6083_ = lean_ctor_get(v___y_6079_, 1);
v_ref_6084_ = lean_ctor_get(v___y_6079_, 2);
v_optionFlags_6085_ = lean_ctor_get_uint16(v___y_6079_, sizeof(void*)*3);
v_suppressElabErrors_6086_ = lean_ctor_get_uint8(v___y_6079_, sizeof(void*)*3 + 2);
v_checkDeprecated_6087_ = lean_ctor_get_uint8(v___y_6079_, sizeof(void*)*3 + 3);
v_isRecordingDeps_6088_ = lean_ctor_get_uint8(v___y_6079_, sizeof(void*)*3 + 4);
v_ref_6089_ = l_Lean_replaceRef(v_ref_6077_, v_ref_6084_);
lean_inc(v_currRecDepth_6083_);
lean_inc_ref(v_toCold_6082_);
v___x_6090_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_6090_, 0, v_toCold_6082_);
lean_ctor_set(v___x_6090_, 1, v_currRecDepth_6083_);
lean_ctor_set(v___x_6090_, 2, v_ref_6089_);
lean_ctor_set_uint16(v___x_6090_, sizeof(void*)*3, v_optionFlags_6085_);
lean_ctor_set_uint8(v___x_6090_, sizeof(void*)*3 + 2, v_suppressElabErrors_6086_);
lean_ctor_set_uint8(v___x_6090_, sizeof(void*)*3 + 3, v_checkDeprecated_6087_);
lean_ctor_set_uint8(v___x_6090_, sizeof(void*)*3 + 4, v_isRecordingDeps_6088_);
v___x_6091_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(v_msg_6078_, v___x_6090_, v___y_6080_);
lean_dec_ref_known(v___x_6090_, 3);
return v___x_6091_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg___boxed(lean_object* v_ref_6092_, lean_object* v_msg_6093_, lean_object* v___y_6094_, lean_object* v___y_6095_, lean_object* v___y_6096_){
_start:
{
lean_object* v_res_6097_; 
v_res_6097_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(v_ref_6092_, v_msg_6093_, v___y_6094_, v___y_6095_);
lean_dec(v___y_6095_);
lean_dec_ref(v___y_6094_);
lean_dec(v_ref_6092_);
return v_res_6097_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_ref_6098_, lean_object* v_msg_6099_, lean_object* v_declHint_6100_, lean_object* v___y_6101_, lean_object* v___y_6102_){
_start:
{
lean_object* v___x_6104_; lean_object* v_a_6105_; lean_object* v___x_6106_; 
v___x_6104_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_6099_, v_declHint_6100_, v___y_6101_, v___y_6102_);
v_a_6105_ = lean_ctor_get(v___x_6104_, 0);
lean_inc(v_a_6105_);
lean_dec_ref(v___x_6104_);
v___x_6106_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(v_ref_6098_, v_a_6105_, v___y_6101_, v___y_6102_);
return v___x_6106_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_ref_6107_, lean_object* v_msg_6108_, lean_object* v_declHint_6109_, lean_object* v___y_6110_, lean_object* v___y_6111_, lean_object* v___y_6112_){
_start:
{
lean_object* v_res_6113_; 
v_res_6113_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_ref_6107_, v_msg_6108_, v_declHint_6109_, v___y_6110_, v___y_6111_);
lean_dec(v___y_6111_);
lean_dec_ref(v___y_6110_);
lean_dec(v_ref_6107_);
return v_res_6113_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_ref_6114_, lean_object* v_constName_6115_, lean_object* v___y_6116_, lean_object* v___y_6117_){
_start:
{
lean_object* v___x_6119_; uint8_t v___x_6120_; lean_object* v___x_6121_; lean_object* v___x_6122_; lean_object* v___x_6123_; lean_object* v___x_6124_; lean_object* v___x_6125_; 
v___x_6119_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1);
v___x_6120_ = 0;
lean_inc(v_constName_6115_);
v___x_6121_ = l_Lean_MessageData_ofConstName(v_constName_6115_, v___x_6120_);
v___x_6122_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6122_, 0, v___x_6119_);
lean_ctor_set(v___x_6122_, 1, v___x_6121_);
v___x_6123_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_6124_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6124_, 0, v___x_6122_);
lean_ctor_set(v___x_6124_, 1, v___x_6123_);
v___x_6125_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_ref_6114_, v___x_6124_, v_constName_6115_, v___y_6116_, v___y_6117_);
return v___x_6125_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object* v_ref_6126_, lean_object* v_constName_6127_, lean_object* v___y_6128_, lean_object* v___y_6129_, lean_object* v___y_6130_){
_start:
{
lean_object* v_res_6131_; 
v_res_6131_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(v_ref_6126_, v_constName_6127_, v___y_6128_, v___y_6129_);
lean_dec(v___y_6129_);
lean_dec_ref(v___y_6128_);
lean_dec(v_ref_6126_);
return v_res_6131_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(lean_object* v_constName_6132_, lean_object* v___y_6133_, lean_object* v___y_6134_){
_start:
{
lean_object* v_ref_6136_; lean_object* v___x_6137_; 
v_ref_6136_ = lean_ctor_get(v___y_6133_, 2);
v___x_6137_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(v_ref_6136_, v_constName_6132_, v___y_6133_, v___y_6134_);
return v___x_6137_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_constName_6138_, lean_object* v___y_6139_, lean_object* v___y_6140_, lean_object* v___y_6141_){
_start:
{
lean_object* v_res_6142_; 
v_res_6142_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_constName_6138_, v___y_6139_, v___y_6140_);
lean_dec(v___y_6140_);
lean_dec_ref(v___y_6139_);
return v_res_6142_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_constName_6143_, lean_object* v___y_6144_, lean_object* v___y_6145_){
_start:
{
lean_object* v___x_6147_; lean_object* v_env_6148_; uint8_t v___x_6149_; lean_object* v___x_6150_; 
v___x_6147_ = lean_st_ref_get(v___y_6145_);
v_env_6148_ = lean_ctor_get(v___x_6147_, 0);
lean_inc_ref(v_env_6148_);
lean_dec(v___x_6147_);
v___x_6149_ = 0;
v___x_6150_ = l_Lean_Environment_find_x3f(v_env_6148_, v_constName_6143_, v___x_6149_);
lean_dec_ref(v_env_6148_);
if (lean_obj_tag(v___x_6150_) == 0)
{
lean_object* v___x_6151_; 
v___x_6151_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_constName_6143_, v___y_6144_, v___y_6145_);
return v___x_6151_;
}
else
{
lean_object* v_val_6152_; lean_object* v___x_6154_; uint8_t v_isShared_6155_; uint8_t v_isSharedCheck_6159_; 
lean_dec(v_constName_6143_);
v_val_6152_ = lean_ctor_get(v___x_6150_, 0);
v_isSharedCheck_6159_ = !lean_is_exclusive(v___x_6150_);
if (v_isSharedCheck_6159_ == 0)
{
v___x_6154_ = v___x_6150_;
v_isShared_6155_ = v_isSharedCheck_6159_;
goto v_resetjp_6153_;
}
else
{
lean_inc(v_val_6152_);
lean_dec(v___x_6150_);
v___x_6154_ = lean_box(0);
v_isShared_6155_ = v_isSharedCheck_6159_;
goto v_resetjp_6153_;
}
v_resetjp_6153_:
{
lean_object* v___x_6157_; 
if (v_isShared_6155_ == 0)
{
lean_ctor_set_tag(v___x_6154_, 0);
v___x_6157_ = v___x_6154_;
goto v_reusejp_6156_;
}
else
{
lean_object* v_reuseFailAlloc_6158_; 
v_reuseFailAlloc_6158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6158_, 0, v_val_6152_);
v___x_6157_ = v_reuseFailAlloc_6158_;
goto v_reusejp_6156_;
}
v_reusejp_6156_:
{
return v___x_6157_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_constName_6160_, lean_object* v___y_6161_, lean_object* v___y_6162_, lean_object* v___y_6163_){
_start:
{
lean_object* v_res_6164_; 
v_res_6164_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0(v_constName_6160_, v___y_6161_, v___y_6162_);
lean_dec(v___y_6162_);
lean_dec_ref(v___y_6161_);
return v_res_6164_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0(lean_object* v_declName_6165_, lean_object* v___y_6166_, lean_object* v___y_6167_){
_start:
{
lean_object* v___x_6169_; 
v___x_6169_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0(v_declName_6165_, v___y_6166_, v___y_6167_);
if (lean_obj_tag(v___x_6169_) == 0)
{
lean_object* v_a_6170_; lean_object* v___x_6172_; uint8_t v_isShared_6173_; uint8_t v_isSharedCheck_6185_; 
v_a_6170_ = lean_ctor_get(v___x_6169_, 0);
v_isSharedCheck_6185_ = !lean_is_exclusive(v___x_6169_);
if (v_isSharedCheck_6185_ == 0)
{
v___x_6172_ = v___x_6169_;
v_isShared_6173_ = v_isSharedCheck_6185_;
goto v_resetjp_6171_;
}
else
{
lean_inc(v_a_6170_);
lean_dec(v___x_6169_);
v___x_6172_ = lean_box(0);
v_isShared_6173_ = v_isSharedCheck_6185_;
goto v_resetjp_6171_;
}
v_resetjp_6171_:
{
if (lean_obj_tag(v_a_6170_) == 5)
{
lean_object* v_val_6174_; uint8_t v_hasLargeElim_6175_; lean_object* v___x_6176_; lean_object* v___x_6178_; 
v_val_6174_ = lean_ctor_get(v_a_6170_, 0);
lean_inc_ref(v_val_6174_);
lean_dec_ref_known(v_a_6170_, 1);
v_hasLargeElim_6175_ = lean_ctor_get_uint8(v_val_6174_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_6174_);
v___x_6176_ = lean_box(v_hasLargeElim_6175_);
if (v_isShared_6173_ == 0)
{
lean_ctor_set(v___x_6172_, 0, v___x_6176_);
v___x_6178_ = v___x_6172_;
goto v_reusejp_6177_;
}
else
{
lean_object* v_reuseFailAlloc_6179_; 
v_reuseFailAlloc_6179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6179_, 0, v___x_6176_);
v___x_6178_ = v_reuseFailAlloc_6179_;
goto v_reusejp_6177_;
}
v_reusejp_6177_:
{
return v___x_6178_;
}
}
else
{
uint8_t v___x_6180_; lean_object* v___x_6181_; lean_object* v___x_6183_; 
lean_dec(v_a_6170_);
v___x_6180_ = 0;
v___x_6181_ = lean_box(v___x_6180_);
if (v_isShared_6173_ == 0)
{
lean_ctor_set(v___x_6172_, 0, v___x_6181_);
v___x_6183_ = v___x_6172_;
goto v_reusejp_6182_;
}
else
{
lean_object* v_reuseFailAlloc_6184_; 
v_reuseFailAlloc_6184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6184_, 0, v___x_6181_);
v___x_6183_ = v_reuseFailAlloc_6184_;
goto v_reusejp_6182_;
}
v_reusejp_6182_:
{
return v___x_6183_;
}
}
}
}
else
{
lean_object* v_a_6186_; lean_object* v___x_6188_; uint8_t v_isShared_6189_; uint8_t v_isSharedCheck_6193_; 
v_a_6186_ = lean_ctor_get(v___x_6169_, 0);
v_isSharedCheck_6193_ = !lean_is_exclusive(v___x_6169_);
if (v_isSharedCheck_6193_ == 0)
{
v___x_6188_ = v___x_6169_;
v_isShared_6189_ = v_isSharedCheck_6193_;
goto v_resetjp_6187_;
}
else
{
lean_inc(v_a_6186_);
lean_dec(v___x_6169_);
v___x_6188_ = lean_box(0);
v_isShared_6189_ = v_isSharedCheck_6193_;
goto v_resetjp_6187_;
}
v_resetjp_6187_:
{
lean_object* v___x_6191_; 
if (v_isShared_6189_ == 0)
{
v___x_6191_ = v___x_6188_;
goto v_reusejp_6190_;
}
else
{
lean_object* v_reuseFailAlloc_6192_; 
v_reuseFailAlloc_6192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6192_, 0, v_a_6186_);
v___x_6191_ = v_reuseFailAlloc_6192_;
goto v_reusejp_6190_;
}
v_reusejp_6190_:
{
return v___x_6191_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0___boxed(lean_object* v_declName_6194_, lean_object* v___y_6195_, lean_object* v___y_6196_, lean_object* v___y_6197_){
_start:
{
lean_object* v_res_6198_; 
v_res_6198_ = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0(v_declName_6194_, v___y_6195_, v___y_6196_);
lean_dec(v___y_6196_);
lean_dec_ref(v___y_6195_);
return v_res_6198_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6201_; lean_object* v___x_6202_; lean_object* v___x_6203_; 
v___x_6201_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_6202_ = lean_unsigned_to_nat(0u);
v___x_6203_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_6203_, 0, v___x_6202_);
lean_ctor_set(v___x_6203_, 1, v___x_6202_);
lean_ctor_set(v___x_6203_, 2, v___x_6202_);
lean_ctor_set(v___x_6203_, 3, v___x_6202_);
lean_ctor_set(v___x_6203_, 4, v___x_6201_);
lean_ctor_set(v___x_6203_, 5, v___x_6201_);
lean_ctor_set(v___x_6203_, 6, v___x_6201_);
lean_ctor_set(v___x_6203_, 7, v___x_6201_);
lean_ctor_set(v___x_6203_, 8, v___x_6201_);
lean_ctor_set(v___x_6203_, 9, v___x_6201_);
lean_ctor_set(v___x_6203_, 10, v___x_6201_);
return v___x_6203_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6204_; lean_object* v___x_6205_; 
v___x_6204_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_6205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6205_, 0, v___x_6204_);
lean_ctor_set(v___x_6205_, 1, v___x_6204_);
return v___x_6205_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6206_; lean_object* v___x_6207_; lean_object* v___x_6208_; 
v___x_6206_ = lean_unsigned_to_nat(0u);
v___x_6207_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_6208_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6208_, 0, v___x_6207_);
lean_ctor_set(v___x_6208_, 1, v___x_6207_);
lean_ctor_set(v___x_6208_, 2, v___x_6206_);
return v___x_6208_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6209_; lean_object* v___x_6210_; lean_object* v___x_6211_; lean_object* v___x_6212_; lean_object* v___x_6213_; lean_object* v___x_6214_; lean_object* v___x_6215_; 
v___x_6209_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
v___x_6210_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6);
v___x_6211_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_6212_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_6213_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_6214_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
v___x_6215_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_6215_, 0, v___x_6214_);
lean_ctor_set(v___x_6215_, 1, v___x_6213_);
lean_ctor_set(v___x_6215_, 2, v___x_6212_);
lean_ctor_set(v___x_6215_, 3, v___x_6213_);
lean_ctor_set(v___x_6215_, 4, v___x_6213_);
lean_ctor_set(v___x_6215_, 5, v___x_6213_);
lean_ctor_set(v___x_6215_, 6, v___x_6211_);
lean_ctor_set(v___x_6215_, 7, v___x_6210_);
lean_ctor_set(v___x_6215_, 8, v___x_6209_);
return v___x_6215_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6216_; lean_object* v___x_6217_; 
v___x_6216_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_6217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_6217_, 0, v___x_6216_);
lean_ctor_set(v___x_6217_, 1, v___x_6216_);
lean_ctor_set(v___x_6217_, 2, v___x_6216_);
lean_ctor_set(v___x_6217_, 3, v___x_6216_);
lean_ctor_set(v___x_6217_, 4, v___x_6216_);
return v___x_6217_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(lean_object* v___x_6218_, lean_object* v_name_6219_, lean_object* v___y_6220_, lean_object* v___y_6221_){
_start:
{
if (lean_obj_tag(v_name_6219_) == 1)
{
lean_object* v_pre_6231_; lean_object* v_str_6232_; lean_object* v___x_6233_; uint8_t v___x_6234_; 
v_pre_6231_ = lean_ctor_get(v_name_6219_, 0);
lean_inc(v_pre_6231_);
v_str_6232_ = lean_ctor_get(v_name_6219_, 1);
v___x_6233_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_6234_ = lean_string_dec_eq(v_str_6232_, v___x_6233_);
if (v___x_6234_ == 0)
{
lean_dec(v_pre_6231_);
lean_dec_ref_known(v_name_6219_, 2);
lean_dec(v___x_6218_);
goto v___jp_6227_;
}
else
{
lean_object* v___x_6235_; lean_object* v_env_6236_; uint8_t v___x_6237_; lean_object* v___x_6238_; 
v___x_6235_ = lean_st_ref_get(v___y_6221_);
v_env_6236_ = lean_ctor_get(v___x_6235_, 0);
lean_inc_ref(v_env_6236_);
lean_dec(v___x_6235_);
v___x_6237_ = 0;
v___x_6238_ = l_Lean_Environment_find_x3f(v_env_6236_, v_pre_6231_, v___x_6237_);
lean_dec_ref(v_env_6236_);
if (lean_obj_tag(v___x_6238_) == 1)
{
lean_object* v_val_6239_; 
v_val_6239_ = lean_ctor_get(v___x_6238_, 0);
lean_inc(v_val_6239_);
lean_dec_ref_known(v___x_6238_, 1);
if (lean_obj_tag(v_val_6239_) == 6)
{
lean_object* v_val_6240_; lean_object* v_induct_6241_; lean_object* v___x_6242_; 
v_val_6240_ = lean_ctor_get(v_val_6239_, 0);
lean_inc_ref(v_val_6240_);
lean_dec_ref_known(v_val_6239_, 1);
v_induct_6241_ = lean_ctor_get(v_val_6240_, 1);
lean_inc(v_induct_6241_);
v___x_6242_ = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0(v_induct_6241_, v___y_6220_, v___y_6221_);
if (lean_obj_tag(v___x_6242_) == 0)
{
lean_object* v_a_6243_; uint8_t v___x_6244_; 
v_a_6243_ = lean_ctor_get(v___x_6242_, 0);
v___x_6244_ = lean_unbox(v_a_6243_);
if (v___x_6244_ == 0)
{
lean_dec_ref(v_val_6240_);
lean_dec(v_pre_6231_);
lean_dec_ref_known(v_name_6219_, 2);
lean_dec(v___x_6218_);
return v___x_6242_;
}
else
{
lean_object* v___x_6246_; uint8_t v_isShared_6247_; uint8_t v_isSharedCheck_6305_; 
lean_inc(v_a_6243_);
v_isSharedCheck_6305_ = !lean_is_exclusive(v___x_6242_);
if (v_isSharedCheck_6305_ == 0)
{
lean_object* v_unused_6306_; 
v_unused_6306_ = lean_ctor_get(v___x_6242_, 0);
lean_dec(v_unused_6306_);
v___x_6246_ = v___x_6242_;
v_isShared_6247_ = v_isSharedCheck_6305_;
goto v_resetjp_6245_;
}
else
{
lean_dec(v___x_6242_);
v___x_6246_ = lean_box(0);
v_isShared_6247_ = v_isSharedCheck_6305_;
goto v_resetjp_6245_;
}
v_resetjp_6245_:
{
uint8_t v___x_6248_; uint8_t v___x_6249_; uint8_t v___x_6250_; lean_object* v___x_6251_; uint8_t v___x_6252_; uint8_t v___x_6253_; uint8_t v___x_6254_; uint8_t v___x_6255_; uint8_t v___x_6256_; uint8_t v___x_6257_; uint8_t v___x_6258_; uint8_t v___x_6259_; uint8_t v___x_6260_; uint8_t v___x_6261_; uint8_t v___x_6262_; uint64_t v___x_6263_; lean_object* v___x_6264_; lean_object* v___x_6265_; lean_object* v___x_6266_; lean_object* v___x_6267_; lean_object* v___x_6268_; lean_object* v___x_6269_; lean_object* v___x_6270_; lean_object* v___x_6271_; lean_object* v___x_6272_; lean_object* v___x_6273_; lean_object* v___x_6274_; lean_object* v___x_6275_; uint8_t v_a_6277_; lean_object* v___x_6283_; 
v___x_6248_ = 1;
v___x_6249_ = 0;
v___x_6250_ = 2;
v___x_6251_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_6251_, 0, v___x_6237_);
lean_ctor_set_uint8(v___x_6251_, 1, v___x_6237_);
lean_ctor_set_uint8(v___x_6251_, 2, v___x_6237_);
lean_ctor_set_uint8(v___x_6251_, 3, v___x_6237_);
lean_ctor_set_uint8(v___x_6251_, 4, v___x_6237_);
v___x_6252_ = lean_unbox(v_a_6243_);
lean_ctor_set_uint8(v___x_6251_, 5, v___x_6252_);
v___x_6253_ = lean_unbox(v_a_6243_);
lean_ctor_set_uint8(v___x_6251_, 6, v___x_6253_);
lean_ctor_set_uint8(v___x_6251_, 7, v___x_6237_);
v___x_6254_ = lean_unbox(v_a_6243_);
lean_ctor_set_uint8(v___x_6251_, 8, v___x_6254_);
lean_ctor_set_uint8(v___x_6251_, 9, v___x_6248_);
lean_ctor_set_uint8(v___x_6251_, 10, v___x_6249_);
v___x_6255_ = lean_unbox(v_a_6243_);
lean_ctor_set_uint8(v___x_6251_, 11, v___x_6255_);
v___x_6256_ = lean_unbox(v_a_6243_);
lean_ctor_set_uint8(v___x_6251_, 12, v___x_6256_);
v___x_6257_ = lean_unbox(v_a_6243_);
lean_ctor_set_uint8(v___x_6251_, 13, v___x_6257_);
lean_ctor_set_uint8(v___x_6251_, 14, v___x_6250_);
v___x_6258_ = lean_unbox(v_a_6243_);
lean_ctor_set_uint8(v___x_6251_, 15, v___x_6258_);
v___x_6259_ = lean_unbox(v_a_6243_);
lean_ctor_set_uint8(v___x_6251_, 16, v___x_6259_);
v___x_6260_ = lean_unbox(v_a_6243_);
lean_ctor_set_uint8(v___x_6251_, 17, v___x_6260_);
v___x_6261_ = lean_unbox(v_a_6243_);
lean_ctor_set_uint8(v___x_6251_, 18, v___x_6261_);
lean_ctor_set_uint8(v___x_6251_, 19, v___x_6237_);
v___x_6262_ = lean_unbox(v_a_6243_);
lean_dec(v_a_6243_);
lean_ctor_set_uint8(v___x_6251_, 20, v___x_6262_);
v___x_6263_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_6251_);
v___x_6264_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_6264_, 0, v___x_6251_);
lean_ctor_set_uint64(v___x_6264_, sizeof(void*)*1, v___x_6263_);
v___x_6265_ = lean_unsigned_to_nat(0u);
v___x_6266_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3);
v___x_6267_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_6268_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_));
v___x_6269_ = lean_box(0);
lean_inc(v___x_6218_);
v___x_6270_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_6270_, 0, v___x_6264_);
lean_ctor_set(v___x_6270_, 1, v___x_6218_);
lean_ctor_set(v___x_6270_, 2, v___x_6267_);
lean_ctor_set(v___x_6270_, 3, v___x_6268_);
lean_ctor_set(v___x_6270_, 4, v___x_6269_);
lean_ctor_set(v___x_6270_, 5, v___x_6265_);
lean_ctor_set(v___x_6270_, 6, v___x_6269_);
lean_ctor_set_uint8(v___x_6270_, sizeof(void*)*7, v___x_6237_);
lean_ctor_set_uint8(v___x_6270_, sizeof(void*)*7 + 1, v___x_6237_);
lean_ctor_set_uint8(v___x_6270_, sizeof(void*)*7 + 2, v___x_6237_);
lean_ctor_set_uint8(v___x_6270_, sizeof(void*)*7 + 3, v___x_6234_);
v___x_6271_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_6272_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_6273_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_6274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_6274_, 0, v___x_6271_);
lean_ctor_set(v___x_6274_, 1, v___x_6272_);
lean_ctor_set(v___x_6274_, 2, v___x_6218_);
lean_ctor_set(v___x_6274_, 3, v___x_6266_);
lean_ctor_set(v___x_6274_, 4, v___x_6273_);
v___x_6275_ = lean_st_mk_ref(v___x_6274_);
lean_inc_ref(v_name_6219_);
v___x_6283_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f(v_name_6219_, v_val_6240_, v___x_6270_, v___x_6275_, v___y_6220_, v___y_6221_);
if (lean_obj_tag(v___x_6283_) == 0)
{
lean_object* v_a_6284_; 
v_a_6284_ = lean_ctor_get(v___x_6283_, 0);
lean_inc(v_a_6284_);
lean_dec_ref_known(v___x_6283_, 1);
if (lean_obj_tag(v_a_6284_) == 1)
{
lean_object* v_val_6285_; lean_object* v___x_6286_; lean_object* v___f_6287_; lean_object* v___x_6288_; 
v_val_6285_ = lean_ctor_get(v_a_6284_, 0);
lean_inc(v_val_6285_);
lean_dec_ref_known(v_a_6284_, 1);
v___x_6286_ = lean_box(v___x_6237_);
v___f_6287_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed), 7, 2);
lean_closure_set(v___f_6287_, 0, v_val_6285_);
lean_closure_set(v___f_6287_, 1, v___x_6286_);
v___x_6288_ = l_Lean_Meta_realizeConst(v_pre_6231_, v_name_6219_, v___f_6287_, v___x_6270_, v___x_6275_, v___y_6220_, v___y_6221_);
lean_dec_ref_known(v___x_6270_, 7);
if (lean_obj_tag(v___x_6288_) == 0)
{
lean_dec_ref_known(v___x_6288_, 1);
v_a_6277_ = v___x_6234_;
goto v___jp_6276_;
}
else
{
lean_object* v_a_6289_; lean_object* v___x_6291_; uint8_t v_isShared_6292_; uint8_t v_isSharedCheck_6296_; 
lean_dec(v___x_6275_);
lean_del_object(v___x_6246_);
v_a_6289_ = lean_ctor_get(v___x_6288_, 0);
v_isSharedCheck_6296_ = !lean_is_exclusive(v___x_6288_);
if (v_isSharedCheck_6296_ == 0)
{
v___x_6291_ = v___x_6288_;
v_isShared_6292_ = v_isSharedCheck_6296_;
goto v_resetjp_6290_;
}
else
{
lean_inc(v_a_6289_);
lean_dec(v___x_6288_);
v___x_6291_ = lean_box(0);
v_isShared_6292_ = v_isSharedCheck_6296_;
goto v_resetjp_6290_;
}
v_resetjp_6290_:
{
lean_object* v___x_6294_; 
if (v_isShared_6292_ == 0)
{
v___x_6294_ = v___x_6291_;
goto v_reusejp_6293_;
}
else
{
lean_object* v_reuseFailAlloc_6295_; 
v_reuseFailAlloc_6295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6295_, 0, v_a_6289_);
v___x_6294_ = v_reuseFailAlloc_6295_;
goto v_reusejp_6293_;
}
v_reusejp_6293_:
{
return v___x_6294_;
}
}
}
}
else
{
lean_dec(v_a_6284_);
lean_dec_ref_known(v___x_6270_, 7);
lean_dec(v_pre_6231_);
lean_dec_ref_known(v_name_6219_, 2);
v_a_6277_ = v___x_6237_;
goto v___jp_6276_;
}
}
else
{
lean_object* v_a_6297_; lean_object* v___x_6299_; uint8_t v_isShared_6300_; uint8_t v_isSharedCheck_6304_; 
lean_dec(v___x_6275_);
lean_dec_ref_known(v___x_6270_, 7);
lean_del_object(v___x_6246_);
lean_dec_ref_known(v_name_6219_, 2);
lean_dec(v_pre_6231_);
v_a_6297_ = lean_ctor_get(v___x_6283_, 0);
v_isSharedCheck_6304_ = !lean_is_exclusive(v___x_6283_);
if (v_isSharedCheck_6304_ == 0)
{
v___x_6299_ = v___x_6283_;
v_isShared_6300_ = v_isSharedCheck_6304_;
goto v_resetjp_6298_;
}
else
{
lean_inc(v_a_6297_);
lean_dec(v___x_6283_);
v___x_6299_ = lean_box(0);
v_isShared_6300_ = v_isSharedCheck_6304_;
goto v_resetjp_6298_;
}
v_resetjp_6298_:
{
lean_object* v___x_6302_; 
if (v_isShared_6300_ == 0)
{
v___x_6302_ = v___x_6299_;
goto v_reusejp_6301_;
}
else
{
lean_object* v_reuseFailAlloc_6303_; 
v_reuseFailAlloc_6303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6303_, 0, v_a_6297_);
v___x_6302_ = v_reuseFailAlloc_6303_;
goto v_reusejp_6301_;
}
v_reusejp_6301_:
{
return v___x_6302_;
}
}
}
v___jp_6276_:
{
lean_object* v___x_6278_; lean_object* v___x_6279_; lean_object* v___x_6281_; 
v___x_6278_ = lean_st_ref_get(v___x_6275_);
lean_dec(v___x_6275_);
lean_dec(v___x_6278_);
v___x_6279_ = lean_box(v_a_6277_);
if (v_isShared_6247_ == 0)
{
lean_ctor_set(v___x_6246_, 0, v___x_6279_);
v___x_6281_ = v___x_6246_;
goto v_reusejp_6280_;
}
else
{
lean_object* v_reuseFailAlloc_6282_; 
v_reuseFailAlloc_6282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6282_, 0, v___x_6279_);
v___x_6281_ = v_reuseFailAlloc_6282_;
goto v_reusejp_6280_;
}
v_reusejp_6280_:
{
return v___x_6281_;
}
}
}
}
}
else
{
lean_dec_ref(v_val_6240_);
lean_dec(v_pre_6231_);
lean_dec_ref_known(v_name_6219_, 2);
lean_dec(v___x_6218_);
return v___x_6242_;
}
}
else
{
lean_dec(v_val_6239_);
lean_dec(v_pre_6231_);
lean_dec_ref_known(v_name_6219_, 2);
lean_dec(v___x_6218_);
goto v___jp_6223_;
}
}
else
{
lean_dec(v___x_6238_);
lean_dec_ref_known(v_name_6219_, 2);
lean_dec(v_pre_6231_);
lean_dec(v___x_6218_);
goto v___jp_6223_;
}
}
}
else
{
lean_dec(v_name_6219_);
lean_dec(v___x_6218_);
goto v___jp_6227_;
}
v___jp_6223_:
{
uint8_t v___x_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; 
v___x_6224_ = 0;
v___x_6225_ = lean_box(v___x_6224_);
v___x_6226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6226_, 0, v___x_6225_);
return v___x_6226_;
}
v___jp_6227_:
{
uint8_t v___x_6228_; lean_object* v___x_6229_; lean_object* v___x_6230_; 
v___x_6228_ = 0;
v___x_6229_ = lean_box(v___x_6228_);
v___x_6230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6230_, 0, v___x_6229_);
return v___x_6230_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object* v___x_6307_, lean_object* v_name_6308_, lean_object* v___y_6309_, lean_object* v___y_6310_, lean_object* v___y_6311_){
_start:
{
lean_object* v_res_6312_; 
v_res_6312_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(v___x_6307_, v_name_6308_, v___y_6309_, v___y_6310_);
lean_dec(v___y_6310_);
lean_dec_ref(v___y_6309_);
return v_res_6312_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_6316_; lean_object* v___x_6317_; 
v___f_6316_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_));
v___x_6317_ = l_Lean_registerReservedNameAction(v___f_6316_);
return v___x_6317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object* v_a_6318_){
_start:
{
lean_object* v_res_6319_; 
v_res_6319_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_();
return v_res_6319_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2(lean_object* v_00_u03b1_6320_, lean_object* v_constName_6321_, lean_object* v___y_6322_, lean_object* v___y_6323_){
_start:
{
lean_object* v___x_6325_; 
v___x_6325_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_constName_6321_, v___y_6322_, v___y_6323_);
return v___x_6325_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_6326_, lean_object* v_constName_6327_, lean_object* v___y_6328_, lean_object* v___y_6329_, lean_object* v___y_6330_){
_start:
{
lean_object* v_res_6331_; 
v_res_6331_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2(v_00_u03b1_6326_, v_constName_6327_, v___y_6328_, v___y_6329_);
lean_dec(v___y_6329_);
lean_dec_ref(v___y_6328_);
return v_res_6331_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b1_6332_, lean_object* v_ref_6333_, lean_object* v_constName_6334_, lean_object* v___y_6335_, lean_object* v___y_6336_){
_start:
{
lean_object* v___x_6338_; 
v___x_6338_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(v_ref_6333_, v_constName_6334_, v___y_6335_, v___y_6336_);
return v___x_6338_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_00_u03b1_6339_, lean_object* v_ref_6340_, lean_object* v_constName_6341_, lean_object* v___y_6342_, lean_object* v___y_6343_, lean_object* v___y_6344_){
_start:
{
lean_object* v_res_6345_; 
v_res_6345_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3(v_00_u03b1_6339_, v_ref_6340_, v_constName_6341_, v___y_6342_, v___y_6343_);
lean_dec(v___y_6343_);
lean_dec_ref(v___y_6342_);
lean_dec(v_ref_6340_);
return v_res_6345_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b1_6346_, lean_object* v_ref_6347_, lean_object* v_msg_6348_, lean_object* v_declHint_6349_, lean_object* v___y_6350_, lean_object* v___y_6351_){
_start:
{
lean_object* v___x_6353_; 
v___x_6353_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_ref_6347_, v_msg_6348_, v_declHint_6349_, v___y_6350_, v___y_6351_);
return v___x_6353_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___boxed(lean_object* v_00_u03b1_6354_, lean_object* v_ref_6355_, lean_object* v_msg_6356_, lean_object* v_declHint_6357_, lean_object* v___y_6358_, lean_object* v___y_6359_, lean_object* v___y_6360_){
_start:
{
lean_object* v_res_6361_; 
v_res_6361_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4(v_00_u03b1_6354_, v_ref_6355_, v_msg_6356_, v_declHint_6357_, v___y_6358_, v___y_6359_);
lean_dec(v___y_6359_);
lean_dec_ref(v___y_6358_);
lean_dec(v_ref_6355_);
return v_res_6361_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6(lean_object* v_msg_6362_, lean_object* v_declHint_6363_, lean_object* v___y_6364_, lean_object* v___y_6365_){
_start:
{
lean_object* v___x_6367_; 
v___x_6367_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(v_msg_6362_, v_declHint_6363_, v___y_6365_);
return v___x_6367_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___boxed(lean_object* v_msg_6368_, lean_object* v_declHint_6369_, lean_object* v___y_6370_, lean_object* v___y_6371_, lean_object* v___y_6372_){
_start:
{
lean_object* v_res_6373_; 
v_res_6373_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6(v_msg_6368_, v_declHint_6369_, v___y_6370_, v___y_6371_);
lean_dec(v___y_6371_);
lean_dec_ref(v___y_6370_);
return v_res_6373_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6(lean_object* v_00_u03b1_6374_, lean_object* v_ref_6375_, lean_object* v_msg_6376_, lean_object* v___y_6377_, lean_object* v___y_6378_){
_start:
{
lean_object* v___x_6380_; 
v___x_6380_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(v_ref_6375_, v_msg_6376_, v___y_6377_, v___y_6378_);
return v___x_6380_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___boxed(lean_object* v_00_u03b1_6381_, lean_object* v_ref_6382_, lean_object* v_msg_6383_, lean_object* v___y_6384_, lean_object* v___y_6385_, lean_object* v___y_6386_){
_start:
{
lean_object* v_res_6387_; 
v_res_6387_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6(v_00_u03b1_6381_, v_ref_6382_, v_msg_6383_, v___y_6384_, v___y_6385_);
lean_dec(v___y_6385_);
lean_dec_ref(v___y_6384_);
lean_dec(v_ref_6382_);
return v_res_6387_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8(lean_object* v_00_u03b1_6388_, lean_object* v_msg_6389_, lean_object* v___y_6390_, lean_object* v___y_6391_){
_start:
{
lean_object* v___x_6393_; 
v___x_6393_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(v_msg_6389_, v___y_6390_, v___y_6391_);
return v___x_6393_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___boxed(lean_object* v_00_u03b1_6394_, lean_object* v_msg_6395_, lean_object* v___y_6396_, lean_object* v___y_6397_, lean_object* v___y_6398_){
_start:
{
lean_object* v_res_6399_; 
v_res_6399_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8(v_00_u03b1_6394_, v_msg_6395_, v___y_6396_, v___y_6397_);
lean_dec(v___y_6397_);
lean_dec_ref(v___y_6396_);
return v_res_6399_;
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
res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_genInjectivity = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_genInjectivity);
lean_dec_ref(res);
res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_();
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
