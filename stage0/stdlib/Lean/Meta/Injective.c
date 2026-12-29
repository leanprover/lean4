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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1_value;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_222_, lean_object* v_x_223_, lean_object* v___y_224_, lean_object* v___y_225_){
_start:
{
lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_227_ = lean_apply_1(v_x_223_, lean_box(0));
v___x_228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_228_, 0, v___x_227_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_229_, lean_object* v_x_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(v_00_u03b1_229_, v_x_230_, v___y_231_, v___y_232_);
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
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; 
v___x_239_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___closed__0);
v___x_240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_240_, 0, v___x_239_);
return v___x_240_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object* v___y_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg();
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
v___x_251_ = l_Lean_MessageData_ofFormat(v___x_250_);
return v___x_251_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_252_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__4);
v___x_253_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__2));
v___x_254_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_254_, 0, v___x_253_);
lean_ctor_set(v___x_254_, 1, v___x_252_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(lean_object* v_ref_255_){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; 
v___x_257_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_258_, 0, v_ref_255_);
lean_ctor_set(v___x_258_, 1, v___x_257_);
v___x_259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_259_, 0, v___x_258_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object* v_ref_260_, lean_object* v___y_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_260_);
return v_res_262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(lean_object* v_x_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v___y_269_; lean_object* v___y_279_; uint8_t v___y_280_; lean_object* v___y_281_; uint8_t v___y_282_; lean_object* v___y_283_; uint8_t v___y_284_; uint16_t v___y_285_; lean_object* v_toCold_290_; lean_object* v_currRecDepth_291_; lean_object* v_ref_292_; uint16_t v_optionFlags_293_; uint8_t v_suppressElabErrors_294_; uint8_t v_checkDeprecated_295_; uint8_t v_isRecordingDeps_296_; lean_object* v_maxRecDepth_297_; lean_object* v_cancelTk_x3f_298_; 
v_toCold_290_ = lean_ctor_get(v___y_265_, 0);
v_currRecDepth_291_ = lean_ctor_get(v___y_265_, 1);
v_ref_292_ = lean_ctor_get(v___y_265_, 2);
v_optionFlags_293_ = lean_ctor_get_uint16(v___y_265_, sizeof(void*)*3);
v_suppressElabErrors_294_ = lean_ctor_get_uint8(v___y_265_, sizeof(void*)*3 + 2);
v_checkDeprecated_295_ = lean_ctor_get_uint8(v___y_265_, sizeof(void*)*3 + 3);
v_isRecordingDeps_296_ = lean_ctor_get_uint8(v___y_265_, sizeof(void*)*3 + 4);
v_maxRecDepth_297_ = lean_ctor_get(v_toCold_290_, 3);
v_cancelTk_x3f_298_ = lean_ctor_get(v_toCold_290_, 10);
if (lean_obj_tag(v_cancelTk_x3f_298_) == 1)
{
lean_object* v_val_304_; uint8_t v___x_305_; 
v_val_304_ = lean_ctor_get(v_cancelTk_x3f_298_, 0);
v___x_305_ = l_IO_CancelToken_isSet(v_val_304_);
if (v___x_305_ == 0)
{
goto v___jp_299_;
}
else
{
lean_object* v___x_306_; lean_object* v_a_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_314_; 
lean_dec_ref(v_x_263_);
v___x_306_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg();
v_a_307_ = lean_ctor_get(v___x_306_, 0);
v_isSharedCheck_314_ = !lean_is_exclusive(v___x_306_);
if (v_isSharedCheck_314_ == 0)
{
v___x_309_ = v___x_306_;
v_isShared_310_ = v_isSharedCheck_314_;
goto v_resetjp_308_;
}
else
{
lean_inc(v_a_307_);
lean_dec(v___x_306_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_314_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
lean_object* v___x_312_; 
if (v_isShared_310_ == 0)
{
v___x_312_ = v___x_309_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_a_307_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
}
}
else
{
goto v___jp_299_;
}
v___jp_268_:
{
if (lean_ptr_tag(v___y_269_) == 0)
{
return v___y_269_;
}
else
{
lean_object* v_a_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_277_; 
v_a_270_ = lean_ctor_get(v___y_269_, 0);
v_isSharedCheck_277_ = !lean_is_exclusive(v___y_269_);
if (v_isSharedCheck_277_ == 0)
{
v___x_272_ = v___y_269_;
v_isShared_273_ = v_isSharedCheck_277_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_a_270_);
lean_dec(v___y_269_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_277_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v___x_275_; 
if (v_isShared_273_ == 0)
{
v___x_275_ = v___x_272_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v_a_270_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
}
v___jp_278_:
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_286_ = lean_unsigned_to_nat(1u);
v___x_287_ = lean_nat_add(v___y_281_, v___x_286_);
lean_inc_ref(v___y_279_);
v___x_288_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_288_, 0, v___y_279_);
lean_ctor_set(v___x_288_, 1, v___x_287_);
lean_ctor_set(v___x_288_, 2, v___y_283_);
lean_ctor_set_uint16(v___x_288_, sizeof(void*)*3, v___y_285_);
lean_ctor_set_uint8(v___x_288_, sizeof(void*)*3 + 2, v___y_280_);
lean_ctor_set_uint8(v___x_288_, sizeof(void*)*3 + 3, v___y_282_);
lean_ctor_set_uint8(v___x_288_, sizeof(void*)*3 + 4, v___y_284_);
lean_inc(v___y_266_);
lean_inc(v___y_264_);
v___x_289_ = lean_apply_4(v_x_263_, v___y_264_, v___x_288_, v___y_266_, lean_box(0));
v___y_269_ = v___x_289_;
goto v___jp_268_;
}
v___jp_299_:
{
lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_300_ = lean_unsigned_to_nat(0u);
v___x_301_ = lean_nat_dec_eq(v_maxRecDepth_297_, v___x_300_);
if (v___x_301_ == 0)
{
uint8_t v___x_302_; 
v___x_302_ = lean_nat_dec_eq(v_currRecDepth_291_, v_maxRecDepth_297_);
if (v___x_302_ == 0)
{
lean_inc(v_ref_292_);
v___y_279_ = v_toCold_290_;
v___y_280_ = v_suppressElabErrors_294_;
v___y_281_ = v_currRecDepth_291_;
v___y_282_ = v_checkDeprecated_295_;
v___y_283_ = v_ref_292_;
v___y_284_ = v_isRecordingDeps_296_;
v___y_285_ = v_optionFlags_293_;
goto v___jp_278_;
}
else
{
lean_object* v___x_303_; 
lean_dec_ref(v_x_263_);
lean_inc(v_ref_292_);
v___x_303_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_292_);
v___y_269_ = v___x_303_;
goto v___jp_268_;
}
}
else
{
lean_inc(v_ref_292_);
v___y_279_ = v_toCold_290_;
v___y_280_ = v_suppressElabErrors_294_;
v___y_281_ = v_currRecDepth_291_;
v___y_282_ = v_checkDeprecated_295_;
v___y_283_ = v_ref_292_;
v___y_284_ = v_isRecordingDeps_296_;
v___y_285_ = v_optionFlags_293_;
goto v___jp_278_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_){
_start:
{
lean_object* v_res_320_; 
v_res_320_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(v_x_315_, v___y_316_, v___y_317_, v___y_318_);
lean_dec(v___y_318_);
lean_dec_ref(v___y_317_);
lean_dec(v___y_316_);
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_321_, lean_object* v_x_322_){
_start:
{
if (!lean_is_scalar(v_x_322_))
{
lean_object* v_key_324_; lean_object* v_value_325_; lean_object* v_tail_326_; uint8_t v___x_327_; 
v_key_324_ = lean_ctor_get(v_x_322_, 0);
v_value_325_ = lean_ctor_get(v_x_322_, 1);
v_tail_326_ = lean_ctor_get(v_x_322_, 2);
v___x_327_ = l_Lean_ExprStructEq_beq(v_key_324_, v_a_321_);
if (v___x_327_ == 0)
{
v_x_322_ = v_tail_326_;
goto _start;
}
else
{
lean_object* v___x_329_; 
lean_inc(v_value_325_);
v___x_329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_329_, 0, v_value_325_);
return v___x_329_;
}
}
else
{
lean_object* v___x_323_; 
v___x_323_ = lean_box(0);
return v___x_323_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_330_, lean_object* v_x_331_){
_start:
{
lean_object* v_res_332_; 
v_res_332_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(v_a_330_, v_x_331_);
lean_dec(v_x_331_);
lean_dec_ref(v_a_330_);
return v_res_332_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(lean_object* v_m_333_, lean_object* v_a_334_){
_start:
{
lean_object* v_buckets_335_; lean_object* v___x_336_; uint64_t v___x_337_; uint64_t v___x_338_; uint64_t v___x_339_; uint64_t v_fold_340_; uint64_t v___x_341_; uint64_t v___x_342_; uint64_t v___x_343_; size_t v___x_344_; size_t v___x_345_; size_t v___x_346_; size_t v___x_347_; size_t v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v_buckets_335_ = lean_ctor_get(v_m_333_, 1);
v___x_336_ = lean_array_get_size(v_buckets_335_);
v___x_337_ = l_Lean_ExprStructEq_hash(v_a_334_);
v___x_338_ = 32ULL;
v___x_339_ = lean_uint64_shift_right(v___x_337_, v___x_338_);
v_fold_340_ = lean_uint64_xor(v___x_337_, v___x_339_);
v___x_341_ = 16ULL;
v___x_342_ = lean_uint64_shift_right(v_fold_340_, v___x_341_);
v___x_343_ = lean_uint64_xor(v_fold_340_, v___x_342_);
v___x_344_ = lean_uint64_to_usize(v___x_343_);
v___x_345_ = lean_usize_of_nat(v___x_336_);
v___x_346_ = ((size_t)1ULL);
v___x_347_ = lean_usize_sub(v___x_345_, v___x_346_);
v___x_348_ = lean_usize_land(v___x_344_, v___x_347_);
v___x_349_ = lean_array_uget_borrowed(v_buckets_335_, v___x_348_);
v___x_350_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(v_a_334_, v___x_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_351_, lean_object* v_a_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(v_m_351_, v_a_352_);
lean_dec_ref(v_a_352_);
lean_dec_ref(v_m_351_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3(lean_object* v_pre_355_, lean_object* v_post_356_, size_t v_sz_357_, size_t v_i_358_, lean_object* v_bs_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
uint8_t v___x_364_; 
v___x_364_ = lean_usize_dec_lt(v_i_358_, v_sz_357_);
if (v___x_364_ == 0)
{
lean_object* v___x_365_; 
lean_dec_ref(v_post_356_);
lean_dec_ref(v_pre_355_);
v___x_365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_365_, 0, v_bs_359_);
return v___x_365_;
}
else
{
lean_object* v_v_366_; lean_object* v___x_367_; lean_object* v_bs_x27_368_; lean_object* v___x_369_; 
v_v_366_ = lean_array_uget(v_bs_359_, v_i_358_);
v___x_367_ = lean_unsigned_to_nat(0u);
v_bs_x27_368_ = lean_array_uset(v_bs_359_, v_i_358_, v___x_367_);
lean_inc_ref(v_post_356_);
lean_inc_ref(v_pre_355_);
v___x_369_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_355_, v_post_356_, v_v_366_, v___y_360_, v___y_361_, v___y_362_);
if (lean_ptr_tag(v___x_369_) == 0)
{
lean_object* v_a_370_; size_t v___x_371_; size_t v___x_372_; lean_object* v___x_373_; 
v_a_370_ = lean_ctor_get(v___x_369_, 0);
lean_inc(v_a_370_);
lean_dec_ref_known(v___x_369_, 1);
v___x_371_ = ((size_t)1ULL);
v___x_372_ = lean_usize_add(v_i_358_, v___x_371_);
v___x_373_ = lean_array_uset(v_bs_x27_368_, v_i_358_, v_a_370_);
v_i_358_ = v___x_372_;
v_bs_359_ = v___x_373_;
goto _start;
}
else
{
lean_object* v_a_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_382_; 
lean_dec_ref(v_bs_x27_368_);
lean_dec_ref(v_post_356_);
lean_dec_ref(v_pre_355_);
v_a_375_ = lean_ctor_get(v___x_369_, 0);
v_isSharedCheck_382_ = !lean_is_exclusive(v___x_369_);
if (v_isSharedCheck_382_ == 0)
{
v___x_377_ = v___x_369_;
v_isShared_378_ = v_isSharedCheck_382_;
goto v_resetjp_376_;
}
else
{
lean_inc(v_a_375_);
lean_dec(v___x_369_);
v___x_377_ = lean_box(0);
v_isShared_378_ = v_isSharedCheck_382_;
goto v_resetjp_376_;
}
v_resetjp_376_:
{
lean_object* v___x_380_; 
if (v_isShared_378_ == 0)
{
v___x_380_ = v___x_377_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v_a_375_);
v___x_380_ = v_reuseFailAlloc_381_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
return v___x_380_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1(lean_object* v___x_385_, lean_object* v_pre_386_, lean_object* v_e_387_, lean_object* v_post_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_){
_start:
{
lean_object* v___x_393_; 
v___x_393_ = l_Lean_Core_checkSystem(v___x_385_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_393_) == 0)
{
lean_object* v___x_394_; 
lean_dec_ref_known(v___x_393_, 1);
lean_inc_ref(v_pre_386_);
lean_inc(v___y_391_);
lean_inc_ref(v___y_390_);
lean_inc_ref(v_e_387_);
v___x_394_ = lean_apply_4(v_pre_386_, v_e_387_, v___y_390_, v___y_391_, lean_box(0));
if (lean_ptr_tag(v___x_394_) == 0)
{
lean_object* v_a_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_529_; 
v_a_395_ = lean_ctor_get(v___x_394_, 0);
v_isSharedCheck_529_ = !lean_is_exclusive(v___x_394_);
if (v_isSharedCheck_529_ == 0)
{
v___x_397_ = v___x_394_;
v_isShared_398_ = v_isSharedCheck_529_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_a_395_);
lean_dec(v___x_394_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_529_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___y_400_; lean_object* v_f_401_; lean_object* v_args_402_; lean_object* v___y_420_; 
switch(lean_obj_tag(v_a_395_))
{
case 0:
{
lean_object* v_e_519_; lean_object* v___x_521_; 
lean_dec_ref(v_post_388_);
lean_dec_ref(v_e_387_);
lean_dec_ref(v_pre_386_);
v_e_519_ = lean_ctor_get(v_a_395_, 0);
lean_inc_ref(v_e_519_);
lean_dec_ref_known(v_a_395_, 1);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 0, v_e_519_);
v___x_521_ = v___x_397_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_e_519_);
v___x_521_ = v_reuseFailAlloc_522_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
return v___x_521_;
}
}
case 1:
{
lean_object* v_e_523_; lean_object* v___x_524_; 
lean_del_object(v___x_397_);
lean_dec_ref(v_e_387_);
v_e_523_ = lean_ctor_get(v_a_395_, 0);
lean_inc_ref(v_e_523_);
lean_dec_ref_known(v_a_395_, 1);
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_524_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_386_, v_post_388_, v_e_523_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_524_) == 0)
{
lean_object* v_a_525_; lean_object* v___x_526_; 
v_a_525_ = lean_ctor_get(v___x_524_, 0);
lean_inc(v_a_525_);
lean_dec_ref_known(v___x_524_, 1);
v___x_526_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v_a_525_, v___y_389_, v___y_390_, v___y_391_);
return v___x_526_;
}
else
{
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
return v___x_524_;
}
}
case 2:
{
lean_object* v_e_x3f_527_; 
lean_del_object(v___x_397_);
v_e_x3f_527_ = lean_ctor_get(v_a_395_, 0);
lean_inc(v_e_x3f_527_);
lean_dec_ref_known(v_a_395_, 1);
if (!lean_is_scalar(v_e_x3f_527_))
{
lean_object* v_val_528_; 
lean_dec_ref(v_e_387_);
v_val_528_ = lean_ctor_get(v_e_x3f_527_, 0);
lean_inc(v_val_528_);
lean_dec_ref_known(v_e_x3f_527_, 1);
v___y_420_ = v_val_528_;
goto v___jp_419_;
}
else
{
v___y_420_ = v_e_387_;
goto v___jp_419_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_399_:
{
lean_object* v___x_403_; 
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_403_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_386_, v_post_388_, v_f_401_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_403_) == 0)
{
lean_object* v_a_404_; size_t v_sz_405_; size_t v___x_406_; lean_object* v___x_407_; 
v_a_404_ = lean_ctor_get(v___x_403_, 0);
lean_inc(v_a_404_);
lean_dec_ref_known(v___x_403_, 1);
v_sz_405_ = lean_array_size(v_args_402_);
v___x_406_ = ((size_t)0ULL);
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_407_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3(v_pre_386_, v_post_388_, v_sz_405_, v___x_406_, v_args_402_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_407_) == 0)
{
lean_object* v_a_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v_a_408_ = lean_ctor_get(v___x_407_, 0);
lean_inc(v_a_408_);
lean_dec_ref_known(v___x_407_, 1);
v___x_409_ = l_Lean_Expr_updateAppN(v___y_400_, v_a_404_, v_a_408_);
lean_dec(v_a_408_);
lean_dec_ref(v___y_400_);
v___x_410_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_409_, v___y_389_, v___y_390_, v___y_391_);
return v___x_410_;
}
else
{
lean_object* v_a_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_418_; 
lean_dec(v_a_404_);
lean_dec_ref(v___y_400_);
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
v_a_411_ = lean_ctor_get(v___x_407_, 0);
v_isSharedCheck_418_ = !lean_is_exclusive(v___x_407_);
if (v_isSharedCheck_418_ == 0)
{
v___x_413_ = v___x_407_;
v_isShared_414_ = v_isSharedCheck_418_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_a_411_);
lean_dec(v___x_407_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_418_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
lean_object* v___x_416_; 
if (v_isShared_414_ == 0)
{
v___x_416_ = v___x_413_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v_a_411_);
v___x_416_ = v_reuseFailAlloc_417_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
return v___x_416_;
}
}
}
}
else
{
lean_dec_ref(v_args_402_);
lean_dec_ref(v___y_400_);
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
return v___x_403_;
}
}
v___jp_419_:
{
switch(lean_ptr_tag(v___y_420_))
{
case 7:
{
lean_object* v_binderName_421_; lean_object* v_binderType_422_; lean_object* v_body_423_; uint8_t v_binderInfo_424_; lean_object* v___x_425_; 
v_binderName_421_ = lean_ctor_get(v___y_420_, 0);
v_binderType_422_ = lean_ctor_get(v___y_420_, 1);
v_body_423_ = lean_ctor_get(v___y_420_, 2);
v_binderInfo_424_ = lean_ctor_get_uint8(v___y_420_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_422_);
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_425_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_386_, v_post_388_, v_binderType_422_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_425_) == 0)
{
lean_object* v_a_426_; lean_object* v___x_427_; 
v_a_426_ = lean_ctor_get(v___x_425_, 0);
lean_inc(v_a_426_);
lean_dec_ref_known(v___x_425_, 1);
lean_inc_ref(v_body_423_);
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_427_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_386_, v_post_388_, v_body_423_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_427_) == 0)
{
lean_object* v_a_428_; size_t v___x_429_; size_t v___x_430_; uint8_t v___x_431_; 
v_a_428_ = lean_ctor_get(v___x_427_, 0);
lean_inc(v_a_428_);
lean_dec_ref_known(v___x_427_, 1);
v___x_429_ = lean_ptr_addr(v_binderType_422_);
v___x_430_ = lean_ptr_addr(v_a_426_);
v___x_431_ = lean_usize_dec_eq(v___x_429_, v___x_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; lean_object* v___x_433_; 
lean_inc(v_binderName_421_);
lean_dec_ref_known(v___y_420_, 3);
v___x_432_ = l_Lean_Expr_forallE___override(v_binderName_421_, v_a_426_, v_a_428_, v_binderInfo_424_);
v___x_433_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_432_, v___y_389_, v___y_390_, v___y_391_);
return v___x_433_;
}
else
{
size_t v___x_434_; size_t v___x_435_; uint8_t v___x_436_; 
v___x_434_ = lean_ptr_addr(v_body_423_);
v___x_435_ = lean_ptr_addr(v_a_428_);
v___x_436_ = lean_usize_dec_eq(v___x_434_, v___x_435_);
if (v___x_436_ == 0)
{
lean_object* v___x_437_; lean_object* v___x_438_; 
lean_inc(v_binderName_421_);
lean_dec_ref_known(v___y_420_, 3);
v___x_437_ = l_Lean_Expr_forallE___override(v_binderName_421_, v_a_426_, v_a_428_, v_binderInfo_424_);
v___x_438_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_437_, v___y_389_, v___y_390_, v___y_391_);
return v___x_438_;
}
else
{
uint8_t v___x_439_; 
v___x_439_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_424_, v_binderInfo_424_);
if (v___x_439_ == 0)
{
lean_object* v___x_440_; lean_object* v___x_441_; 
lean_inc(v_binderName_421_);
lean_dec_ref_known(v___y_420_, 3);
v___x_440_ = l_Lean_Expr_forallE___override(v_binderName_421_, v_a_426_, v_a_428_, v_binderInfo_424_);
v___x_441_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_440_, v___y_389_, v___y_390_, v___y_391_);
return v___x_441_;
}
else
{
lean_object* v___x_442_; 
lean_dec(v_a_428_);
lean_dec(v_a_426_);
v___x_442_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___y_420_, v___y_389_, v___y_390_, v___y_391_);
return v___x_442_;
}
}
}
}
else
{
lean_dec(v_a_426_);
lean_dec_ref_known(v___y_420_, 3);
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
return v___x_427_;
}
}
else
{
lean_dec_ref_known(v___y_420_, 3);
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
return v___x_425_;
}
}
case 6:
{
lean_object* v_binderName_443_; lean_object* v_binderType_444_; lean_object* v_body_445_; uint8_t v_binderInfo_446_; lean_object* v___x_447_; 
v_binderName_443_ = lean_ctor_get(v___y_420_, 0);
v_binderType_444_ = lean_ctor_get(v___y_420_, 1);
v_body_445_ = lean_ctor_get(v___y_420_, 2);
v_binderInfo_446_ = lean_ctor_get_uint8(v___y_420_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_444_);
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_447_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_386_, v_post_388_, v_binderType_444_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_447_) == 0)
{
lean_object* v_a_448_; lean_object* v___x_449_; 
v_a_448_ = lean_ctor_get(v___x_447_, 0);
lean_inc(v_a_448_);
lean_dec_ref_known(v___x_447_, 1);
lean_inc_ref(v_body_445_);
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_449_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_386_, v_post_388_, v_body_445_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_449_) == 0)
{
lean_object* v_a_450_; size_t v___x_451_; size_t v___x_452_; uint8_t v___x_453_; 
v_a_450_ = lean_ctor_get(v___x_449_, 0);
lean_inc(v_a_450_);
lean_dec_ref_known(v___x_449_, 1);
v___x_451_ = lean_ptr_addr(v_binderType_444_);
v___x_452_ = lean_ptr_addr(v_a_448_);
v___x_453_ = lean_usize_dec_eq(v___x_451_, v___x_452_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; lean_object* v___x_455_; 
lean_inc(v_binderName_443_);
lean_dec_ref_known(v___y_420_, 3);
v___x_454_ = l_Lean_Expr_lam___override(v_binderName_443_, v_a_448_, v_a_450_, v_binderInfo_446_);
v___x_455_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_454_, v___y_389_, v___y_390_, v___y_391_);
return v___x_455_;
}
else
{
size_t v___x_456_; size_t v___x_457_; uint8_t v___x_458_; 
v___x_456_ = lean_ptr_addr(v_body_445_);
v___x_457_ = lean_ptr_addr(v_a_450_);
v___x_458_ = lean_usize_dec_eq(v___x_456_, v___x_457_);
if (v___x_458_ == 0)
{
lean_object* v___x_459_; lean_object* v___x_460_; 
lean_inc(v_binderName_443_);
lean_dec_ref_known(v___y_420_, 3);
v___x_459_ = l_Lean_Expr_lam___override(v_binderName_443_, v_a_448_, v_a_450_, v_binderInfo_446_);
v___x_460_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_459_, v___y_389_, v___y_390_, v___y_391_);
return v___x_460_;
}
else
{
uint8_t v___x_461_; 
v___x_461_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_446_, v_binderInfo_446_);
if (v___x_461_ == 0)
{
lean_object* v___x_462_; lean_object* v___x_463_; 
lean_inc(v_binderName_443_);
lean_dec_ref_known(v___y_420_, 3);
v___x_462_ = l_Lean_Expr_lam___override(v_binderName_443_, v_a_448_, v_a_450_, v_binderInfo_446_);
v___x_463_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_462_, v___y_389_, v___y_390_, v___y_391_);
return v___x_463_;
}
else
{
lean_object* v___x_464_; 
lean_dec(v_a_450_);
lean_dec(v_a_448_);
v___x_464_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___y_420_, v___y_389_, v___y_390_, v___y_391_);
return v___x_464_;
}
}
}
}
else
{
lean_dec(v_a_448_);
lean_dec_ref_known(v___y_420_, 3);
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
return v___x_449_;
}
}
else
{
lean_dec_ref_known(v___y_420_, 3);
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
return v___x_447_;
}
}
case 8:
{
lean_object* v_declName_465_; lean_object* v_type_466_; lean_object* v_value_467_; lean_object* v_body_468_; uint8_t v_nondep_469_; lean_object* v___x_470_; 
v_declName_465_ = lean_ctor_get(v___y_420_, 0);
v_type_466_ = lean_ctor_get(v___y_420_, 1);
v_value_467_ = lean_ctor_get(v___y_420_, 2);
v_body_468_ = lean_ctor_get(v___y_420_, 3);
v_nondep_469_ = lean_ctor_get_uint8(v___y_420_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_466_);
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_470_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_386_, v_post_388_, v_type_466_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_470_) == 0)
{
lean_object* v_a_471_; lean_object* v___x_472_; 
v_a_471_ = lean_ctor_get(v___x_470_, 0);
lean_inc(v_a_471_);
lean_dec_ref_known(v___x_470_, 1);
lean_inc_ref(v_value_467_);
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_472_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_386_, v_post_388_, v_value_467_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_472_) == 0)
{
lean_object* v_a_473_; lean_object* v___x_474_; 
v_a_473_ = lean_ctor_get(v___x_472_, 0);
lean_inc(v_a_473_);
lean_dec_ref_known(v___x_472_, 1);
lean_inc_ref(v_body_468_);
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_474_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_386_, v_post_388_, v_body_468_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_474_) == 0)
{
lean_object* v_a_475_; size_t v___x_476_; size_t v___x_477_; uint8_t v___x_478_; 
v_a_475_ = lean_ctor_get(v___x_474_, 0);
lean_inc(v_a_475_);
lean_dec_ref_known(v___x_474_, 1);
v___x_476_ = lean_ptr_addr(v_type_466_);
v___x_477_ = lean_ptr_addr(v_a_471_);
v___x_478_ = lean_usize_dec_eq(v___x_476_, v___x_477_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; lean_object* v___x_480_; 
lean_inc(v_declName_465_);
lean_dec_ref_known(v___y_420_, 4);
v___x_479_ = l_Lean_Expr_letE___override(v_declName_465_, v_a_471_, v_a_473_, v_a_475_, v_nondep_469_);
v___x_480_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_479_, v___y_389_, v___y_390_, v___y_391_);
return v___x_480_;
}
else
{
size_t v___x_481_; size_t v___x_482_; uint8_t v___x_483_; 
v___x_481_ = lean_ptr_addr(v_value_467_);
v___x_482_ = lean_ptr_addr(v_a_473_);
v___x_483_ = lean_usize_dec_eq(v___x_481_, v___x_482_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; lean_object* v___x_485_; 
lean_inc(v_declName_465_);
lean_dec_ref_known(v___y_420_, 4);
v___x_484_ = l_Lean_Expr_letE___override(v_declName_465_, v_a_471_, v_a_473_, v_a_475_, v_nondep_469_);
v___x_485_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_484_, v___y_389_, v___y_390_, v___y_391_);
return v___x_485_;
}
else
{
size_t v___x_486_; size_t v___x_487_; uint8_t v___x_488_; 
v___x_486_ = lean_ptr_addr(v_body_468_);
v___x_487_ = lean_ptr_addr(v_a_475_);
v___x_488_ = lean_usize_dec_eq(v___x_486_, v___x_487_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; lean_object* v___x_490_; 
lean_inc(v_declName_465_);
lean_dec_ref_known(v___y_420_, 4);
v___x_489_ = l_Lean_Expr_letE___override(v_declName_465_, v_a_471_, v_a_473_, v_a_475_, v_nondep_469_);
v___x_490_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_489_, v___y_389_, v___y_390_, v___y_391_);
return v___x_490_;
}
else
{
lean_object* v___x_491_; 
lean_dec(v_a_475_);
lean_dec(v_a_473_);
lean_dec(v_a_471_);
v___x_491_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___y_420_, v___y_389_, v___y_390_, v___y_391_);
return v___x_491_;
}
}
}
}
else
{
lean_dec(v_a_473_);
lean_dec(v_a_471_);
lean_dec_ref_known(v___y_420_, 4);
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
return v___x_474_;
}
}
else
{
lean_dec(v_a_471_);
lean_dec_ref_known(v___y_420_, 4);
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
return v___x_472_;
}
}
else
{
lean_dec_ref_known(v___y_420_, 4);
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
return v___x_470_;
}
}
case 5:
{
lean_object* v___x_492_; uint8_t v___x_493_; 
v___x_492_ = l_Lean_Expr_getAppFn(v___y_420_);
v___x_493_ = l_Lean_Expr_isApp(v___y_420_);
if (v___x_493_ == 0)
{
lean_object* v___x_494_; 
v___x_494_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___y_400_ = v___y_420_;
v_f_401_ = v___x_492_;
v_args_402_ = v___x_494_;
goto v___jp_399_;
}
else
{
lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_495_ = l_Lean_Expr_getAppNumArgs(v___y_420_);
v___x_496_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_495_, v___y_420_);
lean_dec(v___x_495_);
v___y_400_ = v___y_420_;
v_f_401_ = v___x_492_;
v_args_402_ = v___x_496_;
goto v___jp_399_;
}
}
case 10:
{
lean_object* v_data_497_; lean_object* v_expr_498_; lean_object* v___x_499_; 
v_data_497_ = lean_ctor_get(v___y_420_, 0);
v_expr_498_ = lean_ctor_get(v___y_420_, 1);
lean_inc_ref(v_expr_498_);
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_499_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_386_, v_post_388_, v_expr_498_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_499_) == 0)
{
lean_object* v_a_500_; size_t v___x_501_; size_t v___x_502_; uint8_t v___x_503_; 
v_a_500_ = lean_ctor_get(v___x_499_, 0);
lean_inc(v_a_500_);
lean_dec_ref_known(v___x_499_, 1);
v___x_501_ = lean_ptr_addr(v_expr_498_);
v___x_502_ = lean_ptr_addr(v_a_500_);
v___x_503_ = lean_usize_dec_eq(v___x_501_, v___x_502_);
if (v___x_503_ == 0)
{
lean_object* v___x_504_; lean_object* v___x_505_; 
lean_inc(v_data_497_);
lean_dec_ref_known(v___y_420_, 2);
v___x_504_ = l_Lean_Expr_mdata___override(v_data_497_, v_a_500_);
v___x_505_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_504_, v___y_389_, v___y_390_, v___y_391_);
return v___x_505_;
}
else
{
lean_object* v___x_506_; 
lean_dec(v_a_500_);
v___x_506_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___y_420_, v___y_389_, v___y_390_, v___y_391_);
return v___x_506_;
}
}
else
{
lean_dec_ref_known(v___y_420_, 2);
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
return v___x_499_;
}
}
case 11:
{
lean_object* v_typeName_507_; lean_object* v_idx_508_; lean_object* v_struct_509_; lean_object* v___x_510_; 
v_typeName_507_ = lean_ctor_get(v___y_420_, 0);
v_idx_508_ = lean_ctor_get(v___y_420_, 1);
v_struct_509_ = lean_ctor_get(v___y_420_, 2);
lean_inc_ref(v_struct_509_);
lean_inc_ref(v_post_388_);
lean_inc_ref(v_pre_386_);
v___x_510_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_386_, v_post_388_, v_struct_509_, v___y_389_, v___y_390_, v___y_391_);
if (lean_ptr_tag(v___x_510_) == 0)
{
lean_object* v_a_511_; size_t v___x_512_; size_t v___x_513_; uint8_t v___x_514_; 
v_a_511_ = lean_ctor_get(v___x_510_, 0);
lean_inc(v_a_511_);
lean_dec_ref_known(v___x_510_, 1);
v___x_512_ = lean_ptr_addr(v_struct_509_);
v___x_513_ = lean_ptr_addr(v_a_511_);
v___x_514_ = lean_usize_dec_eq(v___x_512_, v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; 
lean_inc(v_idx_508_);
lean_inc(v_typeName_507_);
lean_dec_ref_known(v___y_420_, 3);
v___x_515_ = l_Lean_Expr_proj___override(v_typeName_507_, v_idx_508_, v_a_511_);
v___x_516_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___x_515_, v___y_389_, v___y_390_, v___y_391_);
return v___x_516_;
}
else
{
lean_object* v___x_517_; 
lean_dec(v_a_511_);
v___x_517_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___y_420_, v___y_389_, v___y_390_, v___y_391_);
return v___x_517_;
}
}
else
{
lean_dec_ref_known(v___y_420_, 3);
lean_dec_ref(v_post_388_);
lean_dec_ref(v_pre_386_);
return v___x_510_;
}
}
default: 
{
lean_object* v___x_518_; 
v___x_518_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_386_, v_post_388_, v___y_420_, v___y_389_, v___y_390_, v___y_391_);
return v___x_518_;
}
}
}
}
}
else
{
lean_object* v_a_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_537_; 
lean_dec_ref(v_post_388_);
lean_dec_ref(v_e_387_);
lean_dec_ref(v_pre_386_);
v_a_530_ = lean_ctor_get(v___x_394_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_394_);
if (v_isSharedCheck_537_ == 0)
{
v___x_532_ = v___x_394_;
v_isShared_533_ = v_isSharedCheck_537_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_a_530_);
lean_dec(v___x_394_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_537_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_535_; 
if (v_isShared_533_ == 0)
{
v___x_535_ = v___x_532_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_a_530_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
else
{
lean_object* v_a_538_; lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_545_; 
lean_dec_ref(v_post_388_);
lean_dec_ref(v_e_387_);
lean_dec_ref(v_pre_386_);
v_a_538_ = lean_ctor_get(v___x_393_, 0);
v_isSharedCheck_545_ = !lean_is_exclusive(v___x_393_);
if (v_isSharedCheck_545_ == 0)
{
v___x_540_ = v___x_393_;
v_isShared_541_ = v_isSharedCheck_545_;
goto v_resetjp_539_;
}
else
{
lean_inc(v_a_538_);
lean_dec(v___x_393_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_545_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
lean_object* v___x_543_; 
if (v_isShared_541_ == 0)
{
v___x_543_ = v___x_540_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v_a_538_);
v___x_543_ = v_reuseFailAlloc_544_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
return v___x_543_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___boxed(lean_object* v___x_546_, lean_object* v_pre_547_, lean_object* v_e_548_, lean_object* v_post_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1(v___x_546_, v_pre_547_, v_e_548_, v_post_549_, v___y_550_, v___y_551_, v___y_552_);
lean_dec(v___y_552_);
lean_dec_ref(v___y_551_);
lean_dec(v___y_550_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(lean_object* v_pre_555_, lean_object* v_post_556_, lean_object* v_e_557_, lean_object* v_a_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
lean_object* v___x_562_; lean_object* v___x_563_; 
lean_inc(v_a_558_);
v___x_562_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_562_, 0, lean_box(0));
lean_closure_set(v___x_562_, 1, lean_box(0));
lean_closure_set(v___x_562_, 2, v_a_558_);
v___x_563_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(lean_box(0), v___x_562_, v___y_559_, v___y_560_);
if (lean_ptr_tag(v___x_563_) == 0)
{
lean_object* v_a_564_; lean_object* v___x_566_; uint8_t v_isShared_567_; uint8_t v_isSharedCheck_595_; 
v_a_564_ = lean_ctor_get(v___x_563_, 0);
v_isSharedCheck_595_ = !lean_is_exclusive(v___x_563_);
if (v_isSharedCheck_595_ == 0)
{
v___x_566_ = v___x_563_;
v_isShared_567_ = v_isSharedCheck_595_;
goto v_resetjp_565_;
}
else
{
lean_inc(v_a_564_);
lean_dec(v___x_563_);
v___x_566_ = lean_box(0);
v_isShared_567_ = v_isSharedCheck_595_;
goto v_resetjp_565_;
}
v_resetjp_565_:
{
lean_object* v___x_568_; 
v___x_568_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(v_a_564_, v_e_557_);
lean_dec(v_a_564_);
if (!lean_is_scalar(v___x_568_))
{
lean_object* v_val_591_; lean_object* v___x_593_; 
lean_dec_ref(v_e_557_);
lean_dec_ref(v_post_556_);
lean_dec_ref(v_pre_555_);
v_val_591_ = lean_ctor_get(v___x_568_, 0);
lean_inc(v_val_591_);
lean_dec_ref_known(v___x_568_, 1);
if (v_isShared_567_ == 0)
{
lean_ctor_set(v___x_566_, 0, v_val_591_);
v___x_593_ = v___x_566_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_val_591_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
else
{
lean_object* v___x_569_; lean_object* v___f_570_; lean_object* v___x_571_; 
lean_del_object(v___x_566_);
v___x_569_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___closed__0));
lean_inc_ref(v_e_557_);
v___f_570_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v___f_570_, 0, v___x_569_);
lean_closure_set(v___f_570_, 1, v_pre_555_);
lean_closure_set(v___f_570_, 2, v_e_557_);
lean_closure_set(v___f_570_, 3, v_post_556_);
v___x_571_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(v___f_570_, v_a_558_, v___y_559_, v___y_560_);
if (lean_ptr_tag(v___x_571_) == 0)
{
lean_object* v_a_572_; lean_object* v___f_573_; lean_object* v___x_574_; 
v_a_572_ = lean_ctor_get(v___x_571_, 0);
lean_inc_n(v_a_572_, 2);
lean_dec_ref_known(v___x_571_, 1);
lean_inc(v_a_558_);
v___f_573_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_573_, 0, v_a_558_);
lean_closure_set(v___f_573_, 1, v_e_557_);
lean_closure_set(v___f_573_, 2, v_a_572_);
v___x_574_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__0(lean_box(0), v___f_573_, v___y_559_, v___y_560_);
if (lean_ptr_tag(v___x_574_) == 0)
{
lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_581_; 
v_isSharedCheck_581_ = !lean_is_exclusive(v___x_574_);
if (v_isSharedCheck_581_ == 0)
{
lean_object* v_unused_582_; 
v_unused_582_ = lean_ctor_get(v___x_574_, 0);
lean_dec(v_unused_582_);
v___x_576_ = v___x_574_;
v_isShared_577_ = v_isSharedCheck_581_;
goto v_resetjp_575_;
}
else
{
lean_dec(v___x_574_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_581_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
lean_object* v___x_579_; 
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 0, v_a_572_);
v___x_579_ = v___x_576_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v_a_572_);
v___x_579_ = v_reuseFailAlloc_580_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
return v___x_579_;
}
}
}
else
{
lean_object* v_a_583_; lean_object* v___x_585_; uint8_t v_isShared_586_; uint8_t v_isSharedCheck_590_; 
lean_dec(v_a_572_);
v_a_583_ = lean_ctor_get(v___x_574_, 0);
v_isSharedCheck_590_ = !lean_is_exclusive(v___x_574_);
if (v_isSharedCheck_590_ == 0)
{
v___x_585_ = v___x_574_;
v_isShared_586_ = v_isSharedCheck_590_;
goto v_resetjp_584_;
}
else
{
lean_inc(v_a_583_);
lean_dec(v___x_574_);
v___x_585_ = lean_box(0);
v_isShared_586_ = v_isSharedCheck_590_;
goto v_resetjp_584_;
}
v_resetjp_584_:
{
lean_object* v___x_588_; 
if (v_isShared_586_ == 0)
{
v___x_588_ = v___x_585_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v_a_583_);
v___x_588_ = v_reuseFailAlloc_589_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
return v___x_588_;
}
}
}
}
else
{
lean_dec_ref(v_e_557_);
return v___x_571_;
}
}
}
}
else
{
lean_object* v_a_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_603_; 
lean_dec_ref(v_e_557_);
lean_dec_ref(v_post_556_);
lean_dec_ref(v_pre_555_);
v_a_596_ = lean_ctor_get(v___x_563_, 0);
v_isSharedCheck_603_ = !lean_is_exclusive(v___x_563_);
if (v_isSharedCheck_603_ == 0)
{
v___x_598_ = v___x_563_;
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_a_596_);
lean_dec(v___x_563_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_601_; 
if (v_isShared_599_ == 0)
{
v___x_601_ = v___x_598_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_a_596_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
return v___x_601_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(lean_object* v_pre_604_, lean_object* v_post_605_, lean_object* v_e_606_, lean_object* v_a_607_, lean_object* v___y_608_, lean_object* v___y_609_){
_start:
{
lean_object* v___x_611_; 
lean_inc_ref(v_post_605_);
lean_inc(v___y_609_);
lean_inc_ref(v___y_608_);
lean_inc_ref(v_e_606_);
v___x_611_ = lean_apply_4(v_post_605_, v_e_606_, v___y_608_, v___y_609_, lean_box(0));
if (lean_ptr_tag(v___x_611_) == 0)
{
lean_object* v_a_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_630_; 
v_a_612_ = lean_ctor_get(v___x_611_, 0);
v_isSharedCheck_630_ = !lean_is_exclusive(v___x_611_);
if (v_isSharedCheck_630_ == 0)
{
v___x_614_ = v___x_611_;
v_isShared_615_ = v_isSharedCheck_630_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_a_612_);
lean_dec(v___x_611_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_630_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
switch(lean_obj_tag(v_a_612_))
{
case 0:
{
lean_object* v_e_616_; lean_object* v___x_618_; 
lean_dec_ref(v_e_606_);
lean_dec_ref(v_post_605_);
lean_dec_ref(v_pre_604_);
v_e_616_ = lean_ctor_get(v_a_612_, 0);
lean_inc_ref(v_e_616_);
lean_dec_ref_known(v_a_612_, 1);
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 0, v_e_616_);
v___x_618_ = v___x_614_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v_e_616_);
v___x_618_ = v_reuseFailAlloc_619_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
return v___x_618_;
}
}
case 1:
{
lean_object* v_e_620_; lean_object* v___x_621_; 
lean_del_object(v___x_614_);
lean_dec_ref(v_e_606_);
v_e_620_ = lean_ctor_get(v_a_612_, 0);
lean_inc_ref(v_e_620_);
lean_dec_ref_known(v_a_612_, 1);
v___x_621_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_604_, v_post_605_, v_e_620_, v_a_607_, v___y_608_, v___y_609_);
return v___x_621_;
}
case 2:
{
lean_object* v_e_x3f_622_; 
lean_dec_ref(v_post_605_);
lean_dec_ref(v_pre_604_);
v_e_x3f_622_ = lean_ctor_get(v_a_612_, 0);
lean_inc(v_e_x3f_622_);
lean_dec_ref_known(v_a_612_, 1);
if (!lean_is_scalar(v_e_x3f_622_))
{
lean_object* v_val_626_; lean_object* v___x_628_; 
lean_dec_ref(v_e_606_);
v_val_626_ = lean_ctor_get(v_e_x3f_622_, 0);
lean_inc(v_val_626_);
lean_dec_ref_known(v_e_x3f_622_, 1);
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 0, v_val_626_);
v___x_628_ = v___x_614_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v_val_626_);
v___x_628_ = v_reuseFailAlloc_629_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
return v___x_628_;
}
}
else
{
lean_object* v___x_624_; 
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 0, v_e_606_);
v___x_624_ = v___x_614_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v_e_606_);
v___x_624_ = v_reuseFailAlloc_625_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
return v___x_624_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_a_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_638_; 
lean_dec_ref(v_e_606_);
lean_dec_ref(v_post_605_);
lean_dec_ref(v_pre_604_);
v_a_631_ = lean_ctor_get(v___x_611_, 0);
v_isSharedCheck_638_ = !lean_is_exclusive(v___x_611_);
if (v_isSharedCheck_638_ == 0)
{
v___x_633_ = v___x_611_;
v_isShared_634_ = v_isSharedCheck_638_;
goto v_resetjp_632_;
}
else
{
lean_inc(v_a_631_);
lean_dec(v___x_611_);
v___x_633_ = lean_box(0);
v_isShared_634_ = v_isSharedCheck_638_;
goto v_resetjp_632_;
}
v_resetjp_632_:
{
lean_object* v___x_636_; 
if (v_isShared_634_ == 0)
{
v___x_636_ = v___x_633_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v_a_631_);
v___x_636_ = v_reuseFailAlloc_637_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
return v___x_636_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_639_, lean_object* v_post_640_, lean_object* v_e_641_, lean_object* v_a_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__2(v_pre_639_, v_post_640_, v_e_641_, v_a_642_, v___y_643_, v___y_644_);
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec(v_a_642_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_647_, lean_object* v_post_648_, lean_object* v_sz_649_, lean_object* v_i_650_, lean_object* v_bs_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_){
_start:
{
size_t v_sz_boxed_656_; size_t v_i_boxed_657_; lean_object* v_res_658_; 
v_sz_boxed_656_ = lean_unbox_usize(v_sz_649_);
lean_dec(v_sz_649_);
v_i_boxed_657_ = lean_unbox_usize(v_i_650_);
lean_dec(v_i_650_);
v_res_658_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__3(v_pre_647_, v_post_648_, v_sz_boxed_656_, v_i_boxed_657_, v_bs_651_, v___y_652_, v___y_653_, v___y_654_);
lean_dec(v___y_654_);
lean_dec_ref(v___y_653_);
lean_dec(v___y_652_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___boxed(lean_object* v_pre_659_, lean_object* v_post_660_, lean_object* v_e_661_, lean_object* v_a_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_659_, v_post_660_, v_e_661_, v_a_662_, v___y_663_, v___y_664_);
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec(v_a_662_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(lean_object* v_00_u03b1_667_, lean_object* v_x_668_, lean_object* v___y_669_, lean_object* v___y_670_){
_start:
{
lean_object* v___x_672_; lean_object* v___x_673_; 
v___x_672_ = lean_apply_1(v_x_668_, lean_box(0));
v___x_673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_673_, 0, v___x_672_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0___boxed(lean_object* v_00_u03b1_674_, lean_object* v_x_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_){
_start:
{
lean_object* v_res_679_; 
v_res_679_ = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(v_00_u03b1_674_, v_x_675_, v___y_676_, v___y_677_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
return v_res_679_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0(void){
_start:
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_680_ = lean_box(0);
v___x_681_ = lean_unsigned_to_nat(16u);
v___x_682_ = lean_mk_array(v___x_681_, v___x_680_);
return v___x_682_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1(void){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_683_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0, &l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0_once, _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__0);
v___x_684_ = lean_unsigned_to_nat(0u);
v___x_685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_685_, 0, v___x_684_);
lean_ctor_set(v___x_685_, 1, v___x_683_);
return v___x_685_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2(void){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_686_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1, &l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1_once, _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__1);
v___x_687_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_687_, 0, lean_box(0));
lean_closure_set(v___x_687_, 1, lean_box(0));
lean_closure_set(v___x_687_, 2, v___x_686_);
return v___x_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0(lean_object* v_input_688_, lean_object* v_pre_689_, lean_object* v_post_690_, lean_object* v___y_691_, lean_object* v___y_692_){
_start:
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v_a_696_; lean_object* v___x_697_; 
v___x_694_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2, &l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2_once, _init_l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___closed__2);
v___x_695_ = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(lean_box(0), v___x_694_, v___y_691_, v___y_692_);
v_a_696_ = lean_ctor_get(v___x_695_, 0);
lean_inc(v_a_696_);
lean_dec_ref(v___x_695_);
v___x_697_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0(v_pre_689_, v_post_690_, v_input_688_, v_a_696_, v___y_691_, v___y_692_);
if (lean_ptr_tag(v___x_697_) == 0)
{
lean_object* v_a_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_707_; 
v_a_698_ = lean_ctor_get(v___x_697_, 0);
lean_inc(v_a_698_);
lean_dec_ref_known(v___x_697_, 1);
v___x_699_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_699_, 0, lean_box(0));
lean_closure_set(v___x_699_, 1, lean_box(0));
lean_closure_set(v___x_699_, 2, v_a_696_);
v___x_700_ = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___lam__0(lean_box(0), v___x_699_, v___y_691_, v___y_692_);
v_isSharedCheck_707_ = !lean_is_exclusive(v___x_700_);
if (v_isSharedCheck_707_ == 0)
{
lean_object* v_unused_708_; 
v_unused_708_ = lean_ctor_get(v___x_700_, 0);
lean_dec(v_unused_708_);
v___x_702_ = v___x_700_;
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
else
{
lean_dec(v___x_700_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___x_705_; 
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 0, v_a_698_);
v___x_705_ = v___x_702_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v_a_698_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
return v___x_705_;
}
}
}
else
{
lean_dec(v_a_696_);
return v___x_697_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0___boxed(lean_object* v_input_709_, lean_object* v_pre_710_, lean_object* v_post_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_){
_start:
{
lean_object* v_res_715_; 
v_res_715_ = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0(v_input_709_, v_pre_710_, v_post_711_, v___y_712_, v___y_713_);
lean_dec(v___y_713_);
lean_dec_ref(v___y_712_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam(lean_object* v_type_718_, lean_object* v_a_719_, lean_object* v_a_720_){
_start:
{
lean_object* v___f_722_; lean_object* v___f_723_; lean_object* v___x_724_; 
v___f_722_ = ((lean_object*)(l_Lean_Meta_elimOptParam___closed__0));
v___f_723_ = ((lean_object*)(l_Lean_Meta_elimOptParam___closed__1));
v___x_724_ = l_Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0(v_type_718_, v___f_722_, v___f_723_, v_a_719_, v_a_720_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimOptParam___boxed(lean_object* v_type_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l_Lean_Meta_elimOptParam(v_type_725_, v_a_726_, v_a_727_);
lean_dec(v_a_727_);
lean_dec_ref(v_a_726_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_730_, lean_object* v_m_731_, lean_object* v_a_732_){
_start:
{
lean_object* v___x_733_; 
v___x_733_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___redArg(v_m_731_, v_a_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_734_, lean_object* v_m_735_, lean_object* v_a_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1(v_00_u03b2_734_, v_m_735_, v_a_736_);
lean_dec_ref(v_a_736_);
lean_dec_ref(v_m_735_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_738_, lean_object* v_ref_739_, lean_object* v___y_740_, lean_object* v___y_741_){
_start:
{
lean_object* v___x_743_; 
v___x_743_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_739_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_744_, lean_object* v_ref_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
lean_object* v_res_749_; 
v_res_749_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_744_, v_ref_745_, v___y_746_, v___y_747_);
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_750_, lean_object* v___y_751_, lean_object* v___y_752_){
_start:
{
lean_object* v___x_754_; 
v___x_754_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___redArg();
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_){
_start:
{
lean_object* v_res_759_; 
v_res_759_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_755_, v___y_756_, v___y_757_);
lean_dec(v___y_757_);
lean_dec_ref(v___y_756_);
return v_res_759_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_760_, lean_object* v_x_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___redArg(v_x_761_, v___y_762_, v___y_763_, v___y_764_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_767_, lean_object* v_x_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__4(v_00_u03b1_767_, v_x_768_, v___y_769_, v___y_770_, v___y_771_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v___y_769_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_774_, lean_object* v_m_775_, lean_object* v_a_776_, lean_object* v_b_777_){
_start:
{
lean_object* v___x_778_; 
v___x_778_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5___redArg(v_m_775_, v_a_776_, v_b_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_779_, lean_object* v_a_780_, lean_object* v_x_781_){
_start:
{
lean_object* v___x_782_; 
v___x_782_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___redArg(v_a_780_, v_x_781_);
return v___x_782_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_783_, lean_object* v_a_784_, lean_object* v_x_785_){
_start:
{
lean_object* v_res_786_; 
v_res_786_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_783_, v_a_784_, v_x_785_);
lean_dec(v_x_785_);
lean_dec_ref(v_a_784_);
return v_res_786_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_787_, lean_object* v_a_788_, lean_object* v_x_789_){
_start:
{
uint8_t v___x_790_; 
v___x_790_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___redArg(v_a_788_, v_x_789_);
return v___x_790_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_791_, lean_object* v_a_792_, lean_object* v_x_793_){
_start:
{
uint8_t v_res_794_; lean_object* v_r_795_; 
v_res_794_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_791_, v_a_792_, v_x_793_);
lean_dec(v_x_793_);
lean_dec_ref(v_a_792_);
v_r_795_ = lean_box(v_res_794_);
return v_r_795_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_796_, lean_object* v_data_797_){
_start:
{
lean_object* v___x_798_; 
v___x_798_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10___redArg(v_data_797_);
return v___x_798_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_799_, lean_object* v_a_800_, lean_object* v_b_801_, lean_object* v_x_802_){
_start:
{
lean_object* v___x_803_; 
v___x_803_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__11___redArg(v_a_800_, v_b_801_, v_x_802_);
return v___x_803_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_804_, lean_object* v_i_805_, lean_object* v_source_806_, lean_object* v_target_807_){
_start:
{
lean_object* v___x_808_; 
v___x_808_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_805_, v_source_806_, v_target_807_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_809_, lean_object* v_x_810_, lean_object* v_x_811_){
_start:
{
lean_object* v___x_812_; 
v___x_812_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_810_, v_x_811_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0(uint8_t v_skipIfPropOrEq_813_, lean_object* v_as_814_, size_t v_sz_815_, size_t v_i_816_, lean_object* v_b_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_){
_start:
{
lean_object* v_a_824_; uint8_t v___x_828_; 
v___x_828_ = lean_usize_dec_lt(v_i_816_, v_sz_815_);
if (v___x_828_ == 0)
{
lean_object* v___x_829_; 
v___x_829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_829_, 0, v_b_817_);
return v___x_829_;
}
else
{
lean_object* v_snd_830_; lean_object* v_fst_831_; lean_object* v___x_833_; uint8_t v_isShared_834_; uint8_t v_isSharedCheck_909_; 
v_snd_830_ = lean_ctor_get(v_b_817_, 1);
v_fst_831_ = lean_ctor_get(v_b_817_, 0);
v_isSharedCheck_909_ = !lean_is_exclusive(v_b_817_);
if (v_isSharedCheck_909_ == 0)
{
v___x_833_ = v_b_817_;
v_isShared_834_ = v_isSharedCheck_909_;
goto v_resetjp_832_;
}
else
{
lean_inc(v_snd_830_);
lean_inc(v_fst_831_);
lean_dec(v_b_817_);
v___x_833_ = lean_box(0);
v_isShared_834_ = v_isSharedCheck_909_;
goto v_resetjp_832_;
}
v_resetjp_832_:
{
lean_object* v_array_835_; lean_object* v_start_836_; lean_object* v_stop_837_; uint8_t v___x_838_; 
v_array_835_ = lean_ctor_get(v_snd_830_, 0);
v_start_836_ = lean_ctor_get(v_snd_830_, 1);
v_stop_837_ = lean_ctor_get(v_snd_830_, 2);
v___x_838_ = lean_nat_dec_lt(v_start_836_, v_stop_837_);
if (v___x_838_ == 0)
{
lean_object* v___x_840_; 
if (v_isShared_834_ == 0)
{
v___x_840_ = v___x_833_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_fst_831_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_snd_830_);
v___x_840_ = v_reuseFailAlloc_842_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
lean_object* v___x_841_; 
v___x_841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
return v___x_841_;
}
}
else
{
lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_905_; 
lean_inc(v_stop_837_);
lean_inc(v_start_836_);
lean_inc_ref(v_array_835_);
v_isSharedCheck_905_ = !lean_is_exclusive(v_snd_830_);
if (v_isSharedCheck_905_ == 0)
{
lean_object* v_unused_906_; lean_object* v_unused_907_; lean_object* v_unused_908_; 
v_unused_906_ = lean_ctor_get(v_snd_830_, 2);
lean_dec(v_unused_906_);
v_unused_907_ = lean_ctor_get(v_snd_830_, 1);
lean_dec(v_unused_907_);
v_unused_908_ = lean_ctor_get(v_snd_830_, 0);
lean_dec(v_unused_908_);
v___x_844_ = v_snd_830_;
v_isShared_845_ = v_isSharedCheck_905_;
goto v_resetjp_843_;
}
else
{
lean_dec(v_snd_830_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_905_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v_a_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_851_; 
v_a_846_ = lean_array_uget_borrowed(v_as_814_, v_i_816_);
v___x_847_ = lean_array_fget(v_array_835_, v_start_836_);
v___x_848_ = lean_unsigned_to_nat(1u);
v___x_849_ = lean_nat_add(v_start_836_, v___x_848_);
lean_dec(v_start_836_);
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 1, v___x_849_);
v___x_851_ = v___x_844_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_array_835_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v___x_849_);
lean_ctor_set(v_reuseFailAlloc_904_, 2, v_stop_837_);
v___x_851_ = v_reuseFailAlloc_904_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
lean_object* v___x_852_; 
lean_inc(v_a_846_);
v___x_852_ = lean_infer_type(v_a_846_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_ptr_tag(v___x_852_) == 0)
{
if (v_skipIfPropOrEq_813_ == 0)
{
lean_object* v___x_853_; 
lean_dec_ref_known(v___x_852_, 1);
lean_inc(v_a_846_);
v___x_853_ = l_Lean_Meta_mkEqHEq(v_a_846_, v___x_847_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_ptr_tag(v___x_853_) == 0)
{
lean_object* v_a_854_; lean_object* v___x_855_; lean_object* v___x_857_; 
v_a_854_ = lean_ctor_get(v___x_853_, 0);
lean_inc(v_a_854_);
lean_dec_ref_known(v___x_853_, 1);
v___x_855_ = lean_array_push(v_fst_831_, v_a_854_);
if (v_isShared_834_ == 0)
{
lean_ctor_set(v___x_833_, 1, v___x_851_);
lean_ctor_set(v___x_833_, 0, v___x_855_);
v___x_857_ = v___x_833_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_858_, 1, v___x_851_);
v___x_857_ = v_reuseFailAlloc_858_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
v_a_824_ = v___x_857_;
goto v___jp_823_;
}
}
else
{
lean_object* v_a_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_866_; 
lean_dec_ref(v___x_851_);
lean_del_object(v___x_833_);
lean_dec(v_fst_831_);
v_a_859_ = lean_ctor_get(v___x_853_, 0);
v_isSharedCheck_866_ = !lean_is_exclusive(v___x_853_);
if (v_isSharedCheck_866_ == 0)
{
v___x_861_ = v___x_853_;
v_isShared_862_ = v_isSharedCheck_866_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_a_859_);
lean_dec(v___x_853_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_866_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_864_; 
if (v_isShared_862_ == 0)
{
v___x_864_ = v___x_861_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v_a_859_);
v___x_864_ = v_reuseFailAlloc_865_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
return v___x_864_;
}
}
}
}
else
{
lean_object* v_a_867_; lean_object* v___x_868_; 
v_a_867_ = lean_ctor_get(v___x_852_, 0);
lean_inc(v_a_867_);
lean_dec_ref_known(v___x_852_, 1);
v___x_868_ = l_Lean_Meta_isProp(v_a_867_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_ptr_tag(v___x_868_) == 0)
{
lean_object* v_a_869_; uint8_t v___x_874_; 
v_a_869_ = lean_ctor_get(v___x_868_, 0);
lean_inc(v_a_869_);
lean_dec_ref_known(v___x_868_, 1);
v___x_874_ = lean_unbox(v_a_869_);
lean_dec(v_a_869_);
if (v___x_874_ == 0)
{
uint8_t v___x_875_; 
v___x_875_ = lean_expr_eqv(v_a_846_, v___x_847_);
if (v___x_875_ == 0)
{
lean_object* v___x_876_; 
lean_del_object(v___x_833_);
lean_inc(v_a_846_);
v___x_876_ = l_Lean_Meta_mkEqHEq(v_a_846_, v___x_847_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_ptr_tag(v___x_876_) == 0)
{
lean_object* v_a_877_; lean_object* v___x_878_; lean_object* v___x_879_; 
v_a_877_ = lean_ctor_get(v___x_876_, 0);
lean_inc(v_a_877_);
lean_dec_ref_known(v___x_876_, 1);
v___x_878_ = lean_array_push(v_fst_831_, v_a_877_);
v___x_879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_879_, 0, v___x_878_);
lean_ctor_set(v___x_879_, 1, v___x_851_);
v_a_824_ = v___x_879_;
goto v___jp_823_;
}
else
{
lean_object* v_a_880_; lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_887_; 
lean_dec_ref(v___x_851_);
lean_dec(v_fst_831_);
v_a_880_ = lean_ctor_get(v___x_876_, 0);
v_isSharedCheck_887_ = !lean_is_exclusive(v___x_876_);
if (v_isSharedCheck_887_ == 0)
{
v___x_882_ = v___x_876_;
v_isShared_883_ = v_isSharedCheck_887_;
goto v_resetjp_881_;
}
else
{
lean_inc(v_a_880_);
lean_dec(v___x_876_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_887_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
lean_object* v___x_885_; 
if (v_isShared_883_ == 0)
{
v___x_885_ = v___x_882_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_886_; 
v_reuseFailAlloc_886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_886_, 0, v_a_880_);
v___x_885_ = v_reuseFailAlloc_886_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
return v___x_885_;
}
}
}
}
else
{
lean_dec(v___x_847_);
goto v___jp_870_;
}
}
else
{
lean_dec(v___x_847_);
goto v___jp_870_;
}
v___jp_870_:
{
lean_object* v___x_872_; 
if (v_isShared_834_ == 0)
{
lean_ctor_set(v___x_833_, 1, v___x_851_);
v___x_872_ = v___x_833_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v_fst_831_);
lean_ctor_set(v_reuseFailAlloc_873_, 1, v___x_851_);
v___x_872_ = v_reuseFailAlloc_873_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
v_a_824_ = v___x_872_;
goto v___jp_823_;
}
}
}
else
{
lean_object* v_a_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_895_; 
lean_dec_ref(v___x_851_);
lean_dec(v___x_847_);
lean_del_object(v___x_833_);
lean_dec(v_fst_831_);
v_a_888_ = lean_ctor_get(v___x_868_, 0);
v_isSharedCheck_895_ = !lean_is_exclusive(v___x_868_);
if (v_isSharedCheck_895_ == 0)
{
v___x_890_ = v___x_868_;
v_isShared_891_ = v_isSharedCheck_895_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_a_888_);
lean_dec(v___x_868_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_895_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v___x_893_; 
if (v_isShared_891_ == 0)
{
v___x_893_ = v___x_890_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_894_, 0, v_a_888_);
v___x_893_ = v_reuseFailAlloc_894_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
return v___x_893_;
}
}
}
}
}
else
{
lean_object* v_a_896_; lean_object* v___x_898_; uint8_t v_isShared_899_; uint8_t v_isSharedCheck_903_; 
lean_dec_ref(v___x_851_);
lean_dec(v___x_847_);
lean_del_object(v___x_833_);
lean_dec(v_fst_831_);
v_a_896_ = lean_ctor_get(v___x_852_, 0);
v_isSharedCheck_903_ = !lean_is_exclusive(v___x_852_);
if (v_isSharedCheck_903_ == 0)
{
v___x_898_ = v___x_852_;
v_isShared_899_ = v_isSharedCheck_903_;
goto v_resetjp_897_;
}
else
{
lean_inc(v_a_896_);
lean_dec(v___x_852_);
v___x_898_ = lean_box(0);
v_isShared_899_ = v_isSharedCheck_903_;
goto v_resetjp_897_;
}
v_resetjp_897_:
{
lean_object* v___x_901_; 
if (v_isShared_899_ == 0)
{
v___x_901_ = v___x_898_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v_a_896_);
v___x_901_ = v_reuseFailAlloc_902_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
return v___x_901_;
}
}
}
}
}
}
}
}
v___jp_823_:
{
size_t v___x_825_; size_t v___x_826_; 
v___x_825_ = ((size_t)1ULL);
v___x_826_ = lean_usize_add(v_i_816_, v___x_825_);
v_i_816_ = v___x_826_;
v_b_817_ = v_a_824_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0___boxed(lean_object* v_skipIfPropOrEq_910_, lean_object* v_as_911_, lean_object* v_sz_912_, lean_object* v_i_913_, lean_object* v_b_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_){
_start:
{
uint8_t v_skipIfPropOrEq_boxed_920_; size_t v_sz_boxed_921_; size_t v_i_boxed_922_; lean_object* v_res_923_; 
v_skipIfPropOrEq_boxed_920_ = lean_unbox(v_skipIfPropOrEq_910_);
v_sz_boxed_921_ = lean_unbox_usize(v_sz_912_);
lean_dec(v_sz_912_);
v_i_boxed_922_ = lean_unbox_usize(v_i_913_);
lean_dec(v_i_913_);
v_res_923_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0(v_skipIfPropOrEq_boxed_920_, v_as_911_, v_sz_boxed_921_, v_i_boxed_922_, v_b_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_);
lean_dec(v___y_918_);
lean_dec_ref(v___y_917_);
lean_dec(v___y_916_);
lean_dec_ref(v___y_915_);
lean_dec_ref(v_as_911_);
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(lean_object* v_args1_924_, lean_object* v_args2_925_, uint8_t v_skipIfPropOrEq_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_){
_start:
{
lean_object* v___x_932_; lean_object* v_eqs_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; size_t v_sz_937_; size_t v___x_938_; lean_object* v___x_939_; 
v___x_932_ = lean_unsigned_to_nat(0u);
v_eqs_933_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_934_ = lean_array_get_size(v_args2_925_);
v___x_935_ = l_Array_toSubarray___redArg(v_args2_925_, v___x_932_, v___x_934_);
v___x_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_936_, 0, v_eqs_933_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
v_sz_937_ = lean_array_size(v_args1_924_);
v___x_938_ = ((size_t)0ULL);
v___x_939_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkEqs_spec__0(v_skipIfPropOrEq_926_, v_args1_924_, v_sz_937_, v___x_938_, v___x_936_, v_a_927_, v_a_928_, v_a_929_, v_a_930_);
if (lean_ptr_tag(v___x_939_) == 0)
{
lean_object* v_a_940_; lean_object* v___x_942_; uint8_t v_isShared_943_; uint8_t v_isSharedCheck_948_; 
v_a_940_ = lean_ctor_get(v___x_939_, 0);
v_isSharedCheck_948_ = !lean_is_exclusive(v___x_939_);
if (v_isSharedCheck_948_ == 0)
{
v___x_942_ = v___x_939_;
v_isShared_943_ = v_isSharedCheck_948_;
goto v_resetjp_941_;
}
else
{
lean_inc(v_a_940_);
lean_dec(v___x_939_);
v___x_942_ = lean_box(0);
v_isShared_943_ = v_isSharedCheck_948_;
goto v_resetjp_941_;
}
v_resetjp_941_:
{
lean_object* v_fst_944_; lean_object* v___x_946_; 
v_fst_944_ = lean_ctor_get(v_a_940_, 0);
lean_inc(v_fst_944_);
lean_dec(v_a_940_);
if (v_isShared_943_ == 0)
{
lean_ctor_set(v___x_942_, 0, v_fst_944_);
v___x_946_ = v___x_942_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v_fst_944_);
v___x_946_ = v_reuseFailAlloc_947_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
return v___x_946_;
}
}
}
else
{
lean_object* v_a_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_956_; 
v_a_949_ = lean_ctor_get(v___x_939_, 0);
v_isSharedCheck_956_ = !lean_is_exclusive(v___x_939_);
if (v_isSharedCheck_956_ == 0)
{
v___x_951_ = v___x_939_;
v_isShared_952_ = v_isSharedCheck_956_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_a_949_);
lean_dec(v___x_939_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_956_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v___x_954_; 
if (v_isShared_952_ == 0)
{
v___x_954_ = v___x_951_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v_a_949_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs___boxed(lean_object* v_args1_957_, lean_object* v_args2_958_, lean_object* v_skipIfPropOrEq_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_){
_start:
{
uint8_t v_skipIfPropOrEq_boxed_965_; lean_object* v_res_966_; 
v_skipIfPropOrEq_boxed_965_ = lean_unbox(v_skipIfPropOrEq_959_);
v_res_966_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v_args1_957_, v_args2_958_, v_skipIfPropOrEq_boxed_965_, v_a_960_, v_a_961_, v_a_962_, v_a_963_);
lean_dec(v_a_963_);
lean_dec_ref(v_a_962_);
lean_dec(v_a_961_);
lean_dec_ref(v_a_960_);
lean_dec_ref(v_args1_957_);
return v_res_966_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1(void){
_start:
{
lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_968_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__0));
v___x_969_ = l_Lean_stringToMessageData(v___x_968_);
return v___x_969_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3(void){
_start:
{
lean_object* v___x_971_; lean_object* v___x_972_; 
v___x_971_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__2));
v___x_972_ = l_Lean_stringToMessageData(v___x_971_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(lean_object* v_ctorName_973_){
_start:
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_974_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__1);
v___x_975_ = l_Lean_MessageData_ofName(v_ctorName_973_);
v___x_976_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_974_);
lean_ctor_set(v___x_976_, 1, v___x_975_);
v___x_977_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader___closed__3);
v___x_978_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_978_, 0, v___x_976_);
lean_ctor_set(v___x_978_, 1, v___x_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(lean_object* v_msgData_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_){
_start:
{
lean_object* v___x_985_; lean_object* v_env_986_; uint8_t v___x_987_; lean_object* v_env_988_; lean_object* v___x_989_; lean_object* v_toCold_990_; lean_object* v_mctx_991_; lean_object* v_lctx_992_; lean_object* v_options_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_985_ = lean_st_ref_get(v___y_983_);
v_env_986_ = lean_ctor_get(v___x_985_, 0);
lean_inc_ref(v_env_986_);
lean_dec(v___x_985_);
v___x_987_ = 0;
v_env_988_ = l_Lean_Environment_setRecordingDeps(v_env_986_, v___x_987_);
v___x_989_ = lean_st_ref_get(v___y_981_);
v_toCold_990_ = lean_ctor_get(v___y_982_, 0);
v_mctx_991_ = lean_ctor_get(v___x_989_, 0);
lean_inc_ref(v_mctx_991_);
lean_dec(v___x_989_);
v_lctx_992_ = lean_ctor_get(v___y_980_, 2);
v_options_993_ = lean_ctor_get(v_toCold_990_, 2);
lean_inc_ref(v_options_993_);
lean_inc_ref(v_lctx_992_);
v___x_994_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_994_, 0, v_env_988_);
lean_ctor_set(v___x_994_, 1, v_mctx_991_);
lean_ctor_set(v___x_994_, 2, v_lctx_992_);
lean_ctor_set(v___x_994_, 3, v_options_993_);
v___x_995_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_995_, 0, v___x_994_);
lean_ctor_set(v___x_995_, 1, v_msgData_979_);
v___x_996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_996_, 0, v___x_995_);
return v___x_996_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0___boxed(lean_object* v_msgData_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_){
_start:
{
lean_object* v_res_1003_; 
v_res_1003_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msgData_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_);
lean_dec(v___y_1001_);
lean_dec_ref(v___y_1000_);
lean_dec(v___y_999_);
lean_dec_ref(v___y_998_);
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(lean_object* v_msg_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_){
_start:
{
lean_object* v_ref_1010_; lean_object* v___x_1011_; lean_object* v_a_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1020_; 
v_ref_1010_ = lean_ctor_get(v___y_1007_, 2);
v___x_1011_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msg_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
v_a_1012_ = lean_ctor_get(v___x_1011_, 0);
v_isSharedCheck_1020_ = !lean_is_exclusive(v___x_1011_);
if (v_isSharedCheck_1020_ == 0)
{
v___x_1014_ = v___x_1011_;
v_isShared_1015_ = v_isSharedCheck_1020_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_a_1012_);
lean_dec(v___x_1011_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1020_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v___x_1016_; lean_object* v___x_1018_; 
lean_inc(v_ref_1010_);
v___x_1016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1016_, 0, v_ref_1010_);
lean_ctor_set(v___x_1016_, 1, v_a_1012_);
if (v_isShared_1015_ == 0)
{
lean_ctor_set_tag(v___x_1014_, 1);
lean_ctor_set(v___x_1014_, 0, v___x_1016_);
v___x_1018_ = v___x_1014_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v___x_1016_);
v___x_1018_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
return v___x_1018_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg___boxed(lean_object* v_msg_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_){
_start:
{
lean_object* v_res_1027_; 
v_res_1027_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v_msg_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
lean_dec(v___y_1023_);
lean_dec_ref(v___y_1022_);
return v_res_1027_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(lean_object* v_ctorName_1028_, lean_object* v_mvarId_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_){
_start:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; 
v___x_1035_ = l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(v_ctorName_1028_);
v___x_1036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1036_, 0, v_mvarId_1029_);
v___x_1037_ = l_Lean_indentD(v___x_1036_);
v___x_1038_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1038_, 0, v___x_1035_);
lean_ctor_set(v___x_1038_, 1, v___x_1037_);
v___x_1039_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_1038_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg___boxed(lean_object* v_ctorName_1040_, lean_object* v_mvarId_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_){
_start:
{
lean_object* v_res_1047_; 
v_res_1047_ = l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(v_ctorName_1040_, v_mvarId_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_);
lean_dec(v_a_1045_);
lean_dec_ref(v_a_1044_);
lean_dec(v_a_1043_);
lean_dec_ref(v_a_1042_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure(lean_object* v_00_u03b1_1048_, lean_object* v_ctorName_1049_, lean_object* v_mvarId_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_){
_start:
{
lean_object* v___x_1056_; 
v___x_1056_ = l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(v_ctorName_1049_, v_mvarId_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___boxed(lean_object* v_00_u03b1_1057_, lean_object* v_ctorName_1058_, lean_object* v_mvarId_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_){
_start:
{
lean_object* v_res_1065_; 
v_res_1065_ = l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure(v_00_u03b1_1057_, v_ctorName_1058_, v_mvarId_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_);
lean_dec(v_a_1063_);
lean_dec_ref(v_a_1062_);
lean_dec(v_a_1061_);
lean_dec_ref(v_a_1060_);
return v_res_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0(lean_object* v_00_u03b1_1066_, lean_object* v_msg_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_){
_start:
{
lean_object* v___x_1073_; 
v___x_1073_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v_msg_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_);
return v___x_1073_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___boxed(lean_object* v_00_u03b1_1074_, lean_object* v_msg_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v_res_1081_; 
v_res_1081_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0(v_00_u03b1_1074_, v_msg_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
return v_res_1081_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0(lean_object* v_ctorName_1082_, lean_object* v_as_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_){
_start:
{
if (!lean_is_scalar(v_as_1083_))
{
lean_object* v_head_1091_; lean_object* v_tail_1092_; lean_object* v___x_1093_; 
v_head_1091_ = lean_ctor_get(v_as_1083_, 0);
lean_inc_n(v_head_1091_, 2);
v_tail_1092_ = lean_ctor_get(v_as_1083_, 1);
lean_inc(v_tail_1092_);
lean_dec_ref_known(v_as_1083_, 2);
v___x_1093_ = l_Lean_MVarId_assumptionCore(v_head_1091_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_);
if (lean_ptr_tag(v___x_1093_) == 0)
{
lean_object* v_a_1094_; uint8_t v___x_1095_; 
v_a_1094_ = lean_ctor_get(v___x_1093_, 0);
lean_inc(v_a_1094_);
lean_dec_ref_known(v___x_1093_, 1);
v___x_1095_ = lean_unbox(v_a_1094_);
lean_dec(v_a_1094_);
if (v___x_1095_ == 0)
{
lean_object* v___x_1096_; 
lean_dec(v_tail_1092_);
v___x_1096_ = l___private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure___redArg(v_ctorName_1082_, v_head_1091_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_);
return v___x_1096_;
}
else
{
lean_dec(v_head_1091_);
v_as_1083_ = v_tail_1092_;
goto _start;
}
}
else
{
lean_object* v_a_1098_; lean_object* v___x_1100_; uint8_t v_isShared_1101_; uint8_t v_isSharedCheck_1105_; 
lean_dec(v_tail_1092_);
lean_dec(v_head_1091_);
lean_dec(v_ctorName_1082_);
v_a_1098_ = lean_ctor_get(v___x_1093_, 0);
v_isSharedCheck_1105_ = !lean_is_exclusive(v___x_1093_);
if (v_isSharedCheck_1105_ == 0)
{
v___x_1100_ = v___x_1093_;
v_isShared_1101_ = v_isSharedCheck_1105_;
goto v_resetjp_1099_;
}
else
{
lean_inc(v_a_1098_);
lean_dec(v___x_1093_);
v___x_1100_ = lean_box(0);
v_isShared_1101_ = v_isSharedCheck_1105_;
goto v_resetjp_1099_;
}
v_resetjp_1099_:
{
lean_object* v___x_1103_; 
if (v_isShared_1101_ == 0)
{
v___x_1103_ = v___x_1100_;
goto v_reusejp_1102_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v_a_1098_);
v___x_1103_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1102_;
}
v_reusejp_1102_:
{
return v___x_1103_;
}
}
}
}
else
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
lean_dec(v_ctorName_1082_);
v___x_1089_ = lean_box(0);
v___x_1090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1090_, 0, v___x_1089_);
return v___x_1090_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0___boxed(lean_object* v_ctorName_1106_, lean_object* v_as_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_){
_start:
{
lean_object* v_res_1113_; 
v_res_1113_ = l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0(v_ctorName_1106_, v_as_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_);
lean_dec(v___y_1111_);
lean_dec_ref(v___y_1110_);
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
return v_res_1113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption(lean_object* v_mvarId_1114_, lean_object* v_ctorName_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_){
_start:
{
lean_object* v___x_1121_; 
v___x_1121_ = l_Lean_MVarId_splitAndCore(v_mvarId_1114_, v_a_1116_, v_a_1117_, v_a_1118_, v_a_1119_);
if (lean_ptr_tag(v___x_1121_) == 0)
{
lean_object* v_a_1122_; lean_object* v___x_1123_; 
v_a_1122_ = lean_ctor_get(v___x_1121_, 0);
lean_inc(v_a_1122_);
lean_dec_ref_known(v___x_1121_, 1);
v___x_1123_ = l_List_forM___at___00__private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption_spec__0(v_ctorName_1115_, v_a_1122_, v_a_1116_, v_a_1117_, v_a_1118_, v_a_1119_);
return v___x_1123_;
}
else
{
lean_object* v_a_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1131_; 
lean_dec(v_ctorName_1115_);
v_a_1124_ = lean_ctor_get(v___x_1121_, 0);
v_isSharedCheck_1131_ = !lean_is_exclusive(v___x_1121_);
if (v_isSharedCheck_1131_ == 0)
{
v___x_1126_ = v___x_1121_;
v_isShared_1127_ = v_isSharedCheck_1131_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_a_1124_);
lean_dec(v___x_1121_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1131_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
lean_object* v___x_1129_; 
if (v_isShared_1127_ == 0)
{
v___x_1129_ = v___x_1126_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1130_; 
v_reuseFailAlloc_1130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1130_, 0, v_a_1124_);
v___x_1129_ = v_reuseFailAlloc_1130_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
return v___x_1129_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption___boxed(lean_object* v_mvarId_1132_, lean_object* v_ctorName_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_){
_start:
{
lean_object* v_res_1139_; 
v_res_1139_ = l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption(v_mvarId_1132_, v_ctorName_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_);
lean_dec(v_a_1137_);
lean_dec_ref(v_a_1136_);
lean_dec(v_a_1135_);
lean_dec_ref(v_a_1134_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheoremNameFor(lean_object* v_ctorName_1143_){
_start:
{
lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1144_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheoremNameFor___closed__1));
v___x_1145_ = l_Lean_Name_append(v_ctorName_1143_, v___x_1144_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveEqTheoremNameFor(lean_object* v_ctorName_1149_){
_start:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = ((lean_object*)(l_Lean_Meta_mkInjectiveEqTheoremNameFor___closed__1));
v___x_1151_ = l_Lean_Name_append(v_ctorName_1149_, v___x_1150_);
return v___x_1151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0(lean_object* v_k_1152_, lean_object* v_b_1153_, lean_object* v_c_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_){
_start:
{
lean_object* v___x_1160_; 
lean_inc(v___y_1158_);
lean_inc_ref(v___y_1157_);
lean_inc(v___y_1156_);
lean_inc_ref(v___y_1155_);
v___x_1160_ = lean_apply_7(v_k_1152_, v_b_1153_, v_c_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, lean_box(0));
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed(lean_object* v_k_1161_, lean_object* v_b_1162_, lean_object* v_c_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_){
_start:
{
lean_object* v_res_1169_; 
v_res_1169_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0(v_k_1161_, v_b_1162_, v_c_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_);
lean_dec(v___y_1167_);
lean_dec_ref(v___y_1166_);
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(lean_object* v_type_1170_, lean_object* v_k_1171_, uint8_t v_cleanupAnnotations_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
lean_object* v___f_1178_; uint8_t v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___f_1178_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1178_, 0, v_k_1171_);
v___x_1179_ = 0;
v___x_1180_ = lean_box(0);
v___x_1181_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_1179_, v___x_1180_, v_type_1170_, v___f_1178_, v_cleanupAnnotations_1172_, v___x_1179_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_);
if (lean_ptr_tag(v___x_1181_) == 0)
{
lean_object* v_a_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1189_; 
v_a_1182_ = lean_ctor_get(v___x_1181_, 0);
v_isSharedCheck_1189_ = !lean_is_exclusive(v___x_1181_);
if (v_isSharedCheck_1189_ == 0)
{
v___x_1184_ = v___x_1181_;
v_isShared_1185_ = v_isSharedCheck_1189_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_a_1182_);
lean_dec(v___x_1181_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1189_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v___x_1187_; 
if (v_isShared_1185_ == 0)
{
v___x_1187_ = v___x_1184_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v_a_1182_);
v___x_1187_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
return v___x_1187_;
}
}
}
else
{
lean_object* v_a_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1197_; 
v_a_1190_ = lean_ctor_get(v___x_1181_, 0);
v_isSharedCheck_1197_ = !lean_is_exclusive(v___x_1181_);
if (v_isSharedCheck_1197_ == 0)
{
v___x_1192_ = v___x_1181_;
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_a_1190_);
lean_dec(v___x_1181_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1195_; 
if (v_isShared_1193_ == 0)
{
v___x_1195_ = v___x_1192_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v_a_1190_);
v___x_1195_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
return v___x_1195_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___boxed(lean_object* v_type_1198_, lean_object* v_k_1199_, lean_object* v_cleanupAnnotations_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1206_; lean_object* v_res_1207_; 
v_cleanupAnnotations_boxed_1206_ = lean_unbox(v_cleanupAnnotations_1200_);
v_res_1207_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v_type_1198_, v_k_1199_, v_cleanupAnnotations_boxed_1206_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
lean_dec(v___y_1204_);
lean_dec_ref(v___y_1203_);
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
return v_res_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1(lean_object* v_00_u03b1_1208_, lean_object* v_type_1209_, lean_object* v_k_1210_, uint8_t v_cleanupAnnotations_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_){
_start:
{
lean_object* v___x_1217_; 
v___x_1217_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v_type_1209_, v_k_1210_, v_cleanupAnnotations_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___boxed(lean_object* v_00_u03b1_1218_, lean_object* v_type_1219_, lean_object* v_k_1220_, lean_object* v_cleanupAnnotations_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1227_; lean_object* v_res_1228_; 
v_cleanupAnnotations_boxed_1227_ = lean_unbox(v_cleanupAnnotations_1221_);
v_res_1228_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1(v_00_u03b1_1218_, v_type_1219_, v_k_1220_, v_cleanupAnnotations_boxed_1227_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
lean_dec(v___y_1223_);
lean_dec_ref(v___y_1222_);
return v_res_1228_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1229_ = lean_unsigned_to_nat(32u);
v___x_1230_ = lean_mk_empty_array_with_capacity(v___x_1229_);
v___x_1231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1230_);
return v___x_1231_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1(void){
_start:
{
size_t v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; 
v___x_1232_ = ((size_t)5ULL);
v___x_1233_ = lean_unsigned_to_nat(0u);
v___x_1234_ = lean_unsigned_to_nat(32u);
v___x_1235_ = lean_mk_empty_array_with_capacity(v___x_1234_);
v___x_1236_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__0);
v___x_1237_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1237_, 0, v___x_1236_);
lean_ctor_set(v___x_1237_, 1, v___x_1235_);
lean_ctor_set(v___x_1237_, 2, v___x_1233_);
lean_ctor_set(v___x_1237_, 3, v___x_1233_);
lean_ctor_set_usize(v___x_1237_, 4, v___x_1232_);
return v___x_1237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(lean_object* v___y_1238_){
_start:
{
lean_object* v___x_1240_; lean_object* v_traceState_1241_; lean_object* v_traces_1242_; lean_object* v___x_1243_; lean_object* v_traceState_1244_; lean_object* v_env_1245_; lean_object* v_nextMacroScope_1246_; lean_object* v_ngen_1247_; lean_object* v_auxDeclNGen_1248_; lean_object* v_cache_1249_; lean_object* v_recordedDeps_1250_; lean_object* v_messages_1251_; lean_object* v_infoState_1252_; lean_object* v_snapshotTasks_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1272_; 
v___x_1240_ = lean_st_ref_get(v___y_1238_);
v_traceState_1241_ = lean_ctor_get(v___x_1240_, 4);
lean_inc_ref(v_traceState_1241_);
lean_dec(v___x_1240_);
v_traces_1242_ = lean_ctor_get(v_traceState_1241_, 0);
lean_inc_ref(v_traces_1242_);
lean_dec_ref(v_traceState_1241_);
v___x_1243_ = lean_st_ref_take(v___y_1238_);
v_traceState_1244_ = lean_ctor_get(v___x_1243_, 4);
v_env_1245_ = lean_ctor_get(v___x_1243_, 0);
v_nextMacroScope_1246_ = lean_ctor_get(v___x_1243_, 1);
v_ngen_1247_ = lean_ctor_get(v___x_1243_, 2);
v_auxDeclNGen_1248_ = lean_ctor_get(v___x_1243_, 3);
v_cache_1249_ = lean_ctor_get(v___x_1243_, 5);
v_recordedDeps_1250_ = lean_ctor_get(v___x_1243_, 6);
v_messages_1251_ = lean_ctor_get(v___x_1243_, 7);
v_infoState_1252_ = lean_ctor_get(v___x_1243_, 8);
v_snapshotTasks_1253_ = lean_ctor_get(v___x_1243_, 9);
v_isSharedCheck_1272_ = !lean_is_exclusive(v___x_1243_);
if (v_isSharedCheck_1272_ == 0)
{
v___x_1255_ = v___x_1243_;
v_isShared_1256_ = v_isSharedCheck_1272_;
goto v_resetjp_1254_;
}
else
{
lean_inc(v_snapshotTasks_1253_);
lean_inc(v_infoState_1252_);
lean_inc(v_messages_1251_);
lean_inc(v_recordedDeps_1250_);
lean_inc(v_cache_1249_);
lean_inc(v_traceState_1244_);
lean_inc(v_auxDeclNGen_1248_);
lean_inc(v_ngen_1247_);
lean_inc(v_nextMacroScope_1246_);
lean_inc(v_env_1245_);
lean_dec(v___x_1243_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1272_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
uint64_t v_tid_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1270_; 
v_tid_1257_ = lean_ctor_get_uint64(v_traceState_1244_, sizeof(void*)*1);
v_isSharedCheck_1270_ = !lean_is_exclusive(v_traceState_1244_);
if (v_isSharedCheck_1270_ == 0)
{
lean_object* v_unused_1271_; 
v_unused_1271_ = lean_ctor_get(v_traceState_1244_, 0);
lean_dec(v_unused_1271_);
v___x_1259_ = v_traceState_1244_;
v_isShared_1260_ = v_isSharedCheck_1270_;
goto v_resetjp_1258_;
}
else
{
lean_dec(v_traceState_1244_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1270_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v___x_1261_; lean_object* v___x_1263_; 
v___x_1261_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___closed__1);
if (v_isShared_1260_ == 0)
{
lean_ctor_set(v___x_1259_, 0, v___x_1261_);
v___x_1263_ = v___x_1259_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v___x_1261_);
lean_ctor_set_uint64(v_reuseFailAlloc_1269_, sizeof(void*)*1, v_tid_1257_);
v___x_1263_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
lean_object* v___x_1265_; 
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 4, v___x_1263_);
v___x_1265_ = v___x_1255_;
goto v_reusejp_1264_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v_env_1245_);
lean_ctor_set(v_reuseFailAlloc_1268_, 1, v_nextMacroScope_1246_);
lean_ctor_set(v_reuseFailAlloc_1268_, 2, v_ngen_1247_);
lean_ctor_set(v_reuseFailAlloc_1268_, 3, v_auxDeclNGen_1248_);
lean_ctor_set(v_reuseFailAlloc_1268_, 4, v___x_1263_);
lean_ctor_set(v_reuseFailAlloc_1268_, 5, v_cache_1249_);
lean_ctor_set(v_reuseFailAlloc_1268_, 6, v_recordedDeps_1250_);
lean_ctor_set(v_reuseFailAlloc_1268_, 7, v_messages_1251_);
lean_ctor_set(v_reuseFailAlloc_1268_, 8, v_infoState_1252_);
lean_ctor_set(v_reuseFailAlloc_1268_, 9, v_snapshotTasks_1253_);
v___x_1265_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1264_;
}
v_reusejp_1264_:
{
lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___x_1266_ = lean_st_ref_put(v___y_1238_, v___x_1265_);
v___x_1267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1267_, 0, v_traces_1242_);
return v___x_1267_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg___boxed(lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v_res_1275_; 
v_res_1275_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v___y_1273_);
lean_dec(v___y_1273_);
return v_res_1275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5(lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
lean_object* v___x_1281_; 
v___x_1281_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v___y_1279_);
return v___x_1281_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___boxed(lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_){
_start:
{
lean_object* v_res_1287_; 
v_res_1287_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5(v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_);
lean_dec(v___y_1285_);
lean_dec_ref(v___y_1284_);
lean_dec(v___y_1283_);
lean_dec_ref(v___y_1282_);
return v_res_1287_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(lean_object* v_opts_1288_, lean_object* v_opt_1289_){
_start:
{
lean_object* v_name_1290_; lean_object* v_defValue_1291_; lean_object* v_map_1292_; lean_object* v___x_1293_; 
v_name_1290_ = lean_ctor_get(v_opt_1289_, 0);
v_defValue_1291_ = lean_ctor_get(v_opt_1289_, 1);
v_map_1292_ = lean_ctor_get(v_opts_1288_, 0);
v___x_1293_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1292_, v_name_1290_);
if (!lean_is_scalar(v___x_1293_))
{
lean_object* v_val_1295_; 
v_val_1295_ = lean_ctor_get(v___x_1293_, 0);
lean_inc(v_val_1295_);
lean_dec_ref_known(v___x_1293_, 1);
if (lean_obj_tag(v_val_1295_) == 1)
{
uint8_t v_v_1296_; 
v_v_1296_ = lean_ctor_get_uint8(v_val_1295_, 0);
lean_dec_ref_known(v_val_1295_, 0);
return v_v_1296_;
}
else
{
uint8_t v___x_1297_; 
lean_dec(v_val_1295_);
v___x_1297_ = lean_unbox(v_defValue_1291_);
return v___x_1297_;
}
}
else
{
uint8_t v___x_1294_; 
v___x_1294_ = lean_unbox(v_defValue_1291_);
return v___x_1294_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6___boxed(lean_object* v_opts_1298_, lean_object* v_opt_1299_){
_start:
{
uint8_t v_res_1300_; lean_object* v_r_1301_; 
v_res_1300_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_opts_1298_, v_opt_1299_);
lean_dec_ref(v_opt_1299_);
lean_dec_ref(v_opts_1298_);
v_r_1301_ = lean_box(v_res_1300_);
return v_r_1301_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0(lean_object* v_as_1308_, size_t v_sz_1309_, size_t v_i_1310_, lean_object* v_b_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_){
_start:
{
lean_object* v_a_1318_; uint8_t v___x_1322_; 
v___x_1322_ = lean_usize_dec_lt(v_i_1310_, v_sz_1309_);
if (v___x_1322_ == 0)
{
lean_object* v___x_1323_; 
v___x_1323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1323_, 0, v_b_1311_);
return v___x_1323_;
}
else
{
uint8_t v___x_1324_; lean_object* v_a_1325_; lean_object* v_proofs_1327_; lean_object* v___x_1329_; 
v___x_1324_ = 0;
v_a_1325_ = lean_array_uget_borrowed(v_as_1308_, v_i_1310_);
lean_inc(v_a_1325_);
v___x_1329_ = lean_infer_type(v_a_1325_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_);
if (lean_ptr_tag(v___x_1329_) == 0)
{
lean_object* v_a_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; uint8_t v___x_1333_; 
v_a_1330_ = lean_ctor_get(v___x_1329_, 0);
lean_inc(v_a_1330_);
lean_dec_ref_known(v___x_1329_, 1);
v___x_1331_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__1));
v___x_1332_ = lean_unsigned_to_nat(3u);
v___x_1333_ = l_Lean_Expr_isAppOfArity(v_a_1330_, v___x_1331_, v___x_1332_);
if (v___x_1333_ == 0)
{
lean_object* v___x_1334_; lean_object* v___x_1335_; uint8_t v___x_1336_; 
v___x_1334_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__3));
v___x_1335_ = lean_unsigned_to_nat(4u);
v___x_1336_ = l_Lean_Expr_isAppOfArity(v_a_1330_, v___x_1334_, v___x_1335_);
if (v___x_1336_ == 0)
{
lean_dec(v_a_1330_);
v_proofs_1327_ = v_b_1311_;
goto v___jp_1326_;
}
else
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; uint8_t v___x_1341_; 
v___x_1337_ = l_Lean_Expr_appFn_x21(v_a_1330_);
v___x_1338_ = l_Lean_Expr_appFn_x21(v___x_1337_);
v___x_1339_ = l_Lean_Expr_appArg_x21(v___x_1338_);
v___x_1340_ = l_Lean_Expr_appArg_x21(v_a_1330_);
lean_dec(v_a_1330_);
v___x_1341_ = lean_expr_eqv(v___x_1339_, v___x_1340_);
lean_dec_ref(v___x_1340_);
lean_dec_ref(v___x_1339_);
if (v___x_1341_ == 0)
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1342_ = l_Lean_Expr_appFn_x21(v___x_1338_);
lean_dec_ref(v___x_1338_);
v___x_1343_ = l_Lean_Expr_appArg_x21(v___x_1342_);
lean_dec_ref(v___x_1342_);
v___x_1344_ = l_Lean_Expr_appArg_x21(v___x_1337_);
lean_dec_ref(v___x_1337_);
v___x_1345_ = l_Lean_Meta_isExprDefEq(v___x_1343_, v___x_1344_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_);
if (lean_ptr_tag(v___x_1345_) == 0)
{
lean_object* v_a_1346_; uint8_t v___x_1347_; 
v_a_1346_ = lean_ctor_get(v___x_1345_, 0);
lean_inc(v_a_1346_);
lean_dec_ref_known(v___x_1345_, 1);
v___x_1347_ = lean_unbox(v_a_1346_);
lean_dec(v_a_1346_);
if (v___x_1347_ == 0)
{
v_proofs_1327_ = v_b_1311_;
goto v___jp_1326_;
}
else
{
lean_object* v___x_1348_; 
lean_inc(v_a_1325_);
v___x_1348_ = l_Lean_Meta_mkEqOfHEq(v_a_1325_, v___x_1324_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_);
if (lean_ptr_tag(v___x_1348_) == 0)
{
lean_object* v_a_1349_; lean_object* v___x_1350_; 
v_a_1349_ = lean_ctor_get(v___x_1348_, 0);
lean_inc(v_a_1349_);
lean_dec_ref_known(v___x_1348_, 1);
v___x_1350_ = lean_array_push(v_b_1311_, v_a_1349_);
v_a_1318_ = v___x_1350_;
goto v___jp_1317_;
}
else
{
lean_object* v_a_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1358_; 
lean_dec_ref(v_b_1311_);
v_a_1351_ = lean_ctor_get(v___x_1348_, 0);
v_isSharedCheck_1358_ = !lean_is_exclusive(v___x_1348_);
if (v_isSharedCheck_1358_ == 0)
{
v___x_1353_ = v___x_1348_;
v_isShared_1354_ = v_isSharedCheck_1358_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_a_1351_);
lean_dec(v___x_1348_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1358_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v___x_1356_; 
if (v_isShared_1354_ == 0)
{
v___x_1356_ = v___x_1353_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1357_; 
v_reuseFailAlloc_1357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1357_, 0, v_a_1351_);
v___x_1356_ = v_reuseFailAlloc_1357_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
return v___x_1356_;
}
}
}
}
}
else
{
lean_object* v_a_1359_; lean_object* v___x_1361_; uint8_t v_isShared_1362_; uint8_t v_isSharedCheck_1366_; 
lean_dec_ref(v_b_1311_);
v_a_1359_ = lean_ctor_get(v___x_1345_, 0);
v_isSharedCheck_1366_ = !lean_is_exclusive(v___x_1345_);
if (v_isSharedCheck_1366_ == 0)
{
v___x_1361_ = v___x_1345_;
v_isShared_1362_ = v_isSharedCheck_1366_;
goto v_resetjp_1360_;
}
else
{
lean_inc(v_a_1359_);
lean_dec(v___x_1345_);
v___x_1361_ = lean_box(0);
v_isShared_1362_ = v_isSharedCheck_1366_;
goto v_resetjp_1360_;
}
v_resetjp_1360_:
{
lean_object* v___x_1364_; 
if (v_isShared_1362_ == 0)
{
v___x_1364_ = v___x_1361_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v_a_1359_);
v___x_1364_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
return v___x_1364_;
}
}
}
}
else
{
lean_dec_ref(v___x_1338_);
lean_dec_ref(v___x_1337_);
v_a_1318_ = v_b_1311_;
goto v___jp_1317_;
}
}
}
else
{
lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; uint8_t v___x_1370_; 
v___x_1367_ = l_Lean_Expr_appFn_x21(v_a_1330_);
v___x_1368_ = l_Lean_Expr_appArg_x21(v___x_1367_);
lean_dec_ref(v___x_1367_);
v___x_1369_ = l_Lean_Expr_appArg_x21(v_a_1330_);
lean_dec(v_a_1330_);
v___x_1370_ = lean_expr_eqv(v___x_1368_, v___x_1369_);
lean_dec_ref(v___x_1369_);
lean_dec_ref(v___x_1368_);
if (v___x_1370_ == 0)
{
v_proofs_1327_ = v_b_1311_;
goto v___jp_1326_;
}
else
{
v_a_1318_ = v_b_1311_;
goto v___jp_1317_;
}
}
}
else
{
lean_object* v_a_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1378_; 
lean_dec_ref(v_b_1311_);
v_a_1371_ = lean_ctor_get(v___x_1329_, 0);
v_isSharedCheck_1378_ = !lean_is_exclusive(v___x_1329_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1373_ = v___x_1329_;
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_a_1371_);
lean_dec(v___x_1329_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1376_; 
if (v_isShared_1374_ == 0)
{
v___x_1376_ = v___x_1373_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v_a_1371_);
v___x_1376_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
return v___x_1376_;
}
}
}
v___jp_1326_:
{
lean_object* v___x_1328_; 
lean_inc(v_a_1325_);
v___x_1328_ = lean_array_push(v_proofs_1327_, v_a_1325_);
v_a_1318_ = v___x_1328_;
goto v___jp_1317_;
}
}
v___jp_1317_:
{
size_t v___x_1319_; size_t v___x_1320_; 
v___x_1319_ = ((size_t)1ULL);
v___x_1320_ = lean_usize_add(v_i_1310_, v___x_1319_);
v_i_1310_ = v___x_1320_;
v_b_1311_ = v_a_1318_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___boxed(lean_object* v_as_1379_, lean_object* v_sz_1380_, lean_object* v_i_1381_, lean_object* v_b_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
size_t v_sz_boxed_1388_; size_t v_i_boxed_1389_; lean_object* v_res_1390_; 
v_sz_boxed_1388_ = lean_unbox_usize(v_sz_1380_);
lean_dec(v_sz_1380_);
v_i_boxed_1389_ = lean_unbox_usize(v_i_1381_);
lean_dec(v_i_1381_);
v_res_1390_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0(v_as_1379_, v_sz_boxed_1388_, v_i_boxed_1389_, v_b_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_);
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
lean_dec(v___y_1384_);
lean_dec_ref(v___y_1383_);
lean_dec_ref(v_as_1379_);
return v_res_1390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0(uint8_t v___x_1391_, uint8_t v___x_1392_, uint8_t v___x_1393_, lean_object* v_xs_1394_, lean_object* v_h_1395_, lean_object* v_a_1396_, lean_object* v_hs_1397_, lean_object* v_x_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_){
_start:
{
lean_object* v___x_1404_; size_t v_sz_1405_; size_t v___x_1406_; lean_object* v___x_1407_; 
v___x_1404_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v_sz_1405_ = lean_array_size(v_hs_1397_);
v___x_1406_ = ((size_t)0ULL);
v___x_1407_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0(v_hs_1397_, v_sz_1405_, v___x_1406_, v___x_1404_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
if (lean_ptr_tag(v___x_1407_) == 0)
{
lean_object* v_a_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v_a_1408_ = lean_ctor_get(v___x_1407_, 0);
lean_inc(v_a_1408_);
lean_dec_ref_known(v___x_1407_, 1);
v___x_1409_ = lean_array_to_list(v_a_1408_);
v___x_1410_ = l_Lean_Meta_mkAndIntroN(v___x_1409_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
if (lean_ptr_tag(v___x_1410_) == 0)
{
lean_object* v_a_1411_; lean_object* v___x_1412_; 
v_a_1411_ = lean_ctor_get(v___x_1410_, 0);
lean_inc(v_a_1411_);
lean_dec_ref_known(v___x_1410_, 1);
v___x_1412_ = l_Lean_Meta_mkLambdaFVars(v_hs_1397_, v_a_1411_, v___x_1391_, v___x_1392_, v___x_1391_, v___x_1392_, v___x_1393_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
if (lean_ptr_tag(v___x_1412_) == 0)
{
lean_object* v_a_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; 
v_a_1413_ = lean_ctor_get(v___x_1412_, 0);
lean_inc(v_a_1413_);
lean_dec_ref_known(v___x_1412_, 1);
v___x_1414_ = lean_array_push(v_xs_1394_, v_h_1395_);
v___x_1415_ = l_Lean_Expr_app___override(v_a_1396_, v_a_1413_);
v___x_1416_ = l_Lean_Meta_mkLambdaFVars(v___x_1414_, v___x_1415_, v___x_1391_, v___x_1392_, v___x_1391_, v___x_1392_, v___x_1393_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
lean_dec_ref(v___x_1414_);
return v___x_1416_;
}
else
{
lean_dec(v_a_1396_);
lean_dec_ref(v_h_1395_);
lean_dec_ref(v_xs_1394_);
return v___x_1412_;
}
}
else
{
lean_dec(v_a_1396_);
lean_dec_ref(v_h_1395_);
lean_dec_ref(v_xs_1394_);
return v___x_1410_;
}
}
else
{
lean_object* v_a_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1424_; 
lean_dec(v_a_1396_);
lean_dec_ref(v_h_1395_);
lean_dec_ref(v_xs_1394_);
v_a_1417_ = lean_ctor_get(v___x_1407_, 0);
v_isSharedCheck_1424_ = !lean_is_exclusive(v___x_1407_);
if (v_isSharedCheck_1424_ == 0)
{
v___x_1419_ = v___x_1407_;
v_isShared_1420_ = v_isSharedCheck_1424_;
goto v_resetjp_1418_;
}
else
{
lean_inc(v_a_1417_);
lean_dec(v___x_1407_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1424_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
lean_object* v___x_1422_; 
if (v_isShared_1420_ == 0)
{
v___x_1422_ = v___x_1419_;
goto v_reusejp_1421_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v_a_1417_);
v___x_1422_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1421_;
}
v_reusejp_1421_:
{
return v___x_1422_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0___boxed(lean_object* v___x_1425_, lean_object* v___x_1426_, lean_object* v___x_1427_, lean_object* v_xs_1428_, lean_object* v_h_1429_, lean_object* v_a_1430_, lean_object* v_hs_1431_, lean_object* v_x_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_){
_start:
{
uint8_t v___x_13379__boxed_1438_; uint8_t v___x_13380__boxed_1439_; uint8_t v___x_13381__boxed_1440_; lean_object* v_res_1441_; 
v___x_13379__boxed_1438_ = lean_unbox(v___x_1425_);
v___x_13380__boxed_1439_ = lean_unbox(v___x_1426_);
v___x_13381__boxed_1440_ = lean_unbox(v___x_1427_);
v_res_1441_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0(v___x_13379__boxed_1438_, v___x_13380__boxed_1439_, v___x_13381__boxed_1440_, v_xs_1428_, v_h_1429_, v_a_1430_, v_hs_1431_, v_x_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec_ref(v_x_1432_);
lean_dec_ref(v_hs_1431_);
return v_res_1441_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1(uint8_t v___x_1442_, uint8_t v___x_1443_, uint8_t v___x_1444_, lean_object* v_xs_1445_, lean_object* v_andEqs_1446_, lean_object* v_h_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_){
_start:
{
lean_object* v___y_1454_; lean_object* v___x_1474_; uint8_t v_transparency_1475_; uint8_t v___x_1476_; uint8_t v___x_1477_; 
v___x_1474_ = l_Lean_Meta_Context_config(v___y_1448_);
v_transparency_1475_ = lean_ctor_get_uint8(v___x_1474_, 9);
lean_dec_ref(v___x_1474_);
v___x_1476_ = 1;
v___x_1477_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1475_, v___x_1476_);
if (v___x_1477_ == 0)
{
lean_object* v_keyedConfig_1478_; uint8_t v_trackZetaDelta_1479_; lean_object* v_zetaDeltaSet_1480_; lean_object* v_lctx_1481_; lean_object* v_localInstances_1482_; lean_object* v_defEqCtx_x3f_1483_; lean_object* v_synthPendingDepth_1484_; lean_object* v_customCanUnfoldPredicate_x3f_1485_; uint8_t v_univApprox_1486_; uint8_t v_inTypeClassResolution_1487_; uint8_t v_cacheInferType_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v_keyedConfig_1478_ = lean_ctor_get(v___y_1448_, 0);
v_trackZetaDelta_1479_ = lean_ctor_get_uint8(v___y_1448_, sizeof(void*)*7);
v_zetaDeltaSet_1480_ = lean_ctor_get(v___y_1448_, 1);
v_lctx_1481_ = lean_ctor_get(v___y_1448_, 2);
v_localInstances_1482_ = lean_ctor_get(v___y_1448_, 3);
v_defEqCtx_x3f_1483_ = lean_ctor_get(v___y_1448_, 4);
v_synthPendingDepth_1484_ = lean_ctor_get(v___y_1448_, 5);
v_customCanUnfoldPredicate_x3f_1485_ = lean_ctor_get(v___y_1448_, 6);
v_univApprox_1486_ = lean_ctor_get_uint8(v___y_1448_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1487_ = lean_ctor_get_uint8(v___y_1448_, sizeof(void*)*7 + 2);
v_cacheInferType_1488_ = lean_ctor_get_uint8(v___y_1448_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1478_);
v___x_1489_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1476_, v_keyedConfig_1478_);
lean_inc(v_customCanUnfoldPredicate_x3f_1485_);
lean_inc(v_synthPendingDepth_1484_);
lean_inc(v_defEqCtx_x3f_1483_);
lean_inc_ref(v_localInstances_1482_);
lean_inc_ref(v_lctx_1481_);
lean_inc(v_zetaDeltaSet_1480_);
v___x_1490_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1490_, 0, v___x_1489_);
lean_ctor_set(v___x_1490_, 1, v_zetaDeltaSet_1480_);
lean_ctor_set(v___x_1490_, 2, v_lctx_1481_);
lean_ctor_set(v___x_1490_, 3, v_localInstances_1482_);
lean_ctor_set(v___x_1490_, 4, v_defEqCtx_x3f_1483_);
lean_ctor_set(v___x_1490_, 5, v_synthPendingDepth_1484_);
lean_ctor_set(v___x_1490_, 6, v_customCanUnfoldPredicate_x3f_1485_);
lean_ctor_set_uint8(v___x_1490_, sizeof(void*)*7, v_trackZetaDelta_1479_);
lean_ctor_set_uint8(v___x_1490_, sizeof(void*)*7 + 1, v_univApprox_1486_);
lean_ctor_set_uint8(v___x_1490_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1487_);
lean_ctor_set_uint8(v___x_1490_, sizeof(void*)*7 + 3, v_cacheInferType_1488_);
lean_inc_ref(v_h_1447_);
v___x_1491_ = l_Lean_Meta_mkNoConfusion(v_andEqs_1446_, v_h_1447_, v___x_1490_, v___y_1449_, v___y_1450_, v___y_1451_);
lean_dec_ref_known(v___x_1490_, 7);
v___y_1454_ = v___x_1491_;
goto v___jp_1453_;
}
else
{
lean_object* v___x_1492_; 
lean_inc_ref(v_h_1447_);
v___x_1492_ = l_Lean_Meta_mkNoConfusion(v_andEqs_1446_, v_h_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
v___y_1454_ = v___x_1492_;
goto v___jp_1453_;
}
v___jp_1453_:
{
if (lean_ptr_tag(v___y_1454_) == 0)
{
lean_object* v_a_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___f_1459_; lean_object* v___x_1460_; 
v_a_1455_ = lean_ctor_get(v___y_1454_, 0);
lean_inc_n(v_a_1455_, 2);
lean_dec_ref_known(v___y_1454_, 1);
v___x_1456_ = lean_box(v___x_1442_);
v___x_1457_ = lean_box(v___x_1443_);
v___x_1458_ = lean_box(v___x_1444_);
v___f_1459_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__0___boxed), 13, 6);
lean_closure_set(v___f_1459_, 0, v___x_1456_);
lean_closure_set(v___f_1459_, 1, v___x_1457_);
lean_closure_set(v___f_1459_, 2, v___x_1458_);
lean_closure_set(v___f_1459_, 3, v_xs_1445_);
lean_closure_set(v___f_1459_, 4, v_h_1447_);
lean_closure_set(v___f_1459_, 5, v_a_1455_);
v___x_1460_ = lean_infer_type(v_a_1455_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
if (lean_ptr_tag(v___x_1460_) == 0)
{
lean_object* v_a_1461_; lean_object* v___x_1462_; 
v_a_1461_ = lean_ctor_get(v___x_1460_, 0);
lean_inc(v_a_1461_);
lean_dec_ref_known(v___x_1460_, 1);
v___x_1462_ = l_Lean_Meta_whnfForall(v_a_1461_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
if (lean_ptr_tag(v___x_1462_) == 0)
{
lean_object* v_a_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; 
v_a_1463_ = lean_ctor_get(v___x_1462_, 0);
lean_inc(v_a_1463_);
lean_dec_ref_known(v___x_1462_, 1);
v___x_1464_ = l_Lean_Expr_bindingDomain_x21(v_a_1463_);
lean_dec(v_a_1463_);
v___x_1465_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v___x_1464_, v___f_1459_, v___x_1442_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
return v___x_1465_;
}
else
{
lean_dec_ref(v___f_1459_);
return v___x_1462_;
}
}
else
{
lean_dec_ref(v___f_1459_);
return v___x_1460_;
}
}
else
{
lean_object* v_a_1466_; lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1473_; 
lean_dec_ref(v_h_1447_);
lean_dec_ref(v_xs_1445_);
v_a_1466_ = lean_ctor_get(v___y_1454_, 0);
v_isSharedCheck_1473_ = !lean_is_exclusive(v___y_1454_);
if (v_isSharedCheck_1473_ == 0)
{
v___x_1468_ = v___y_1454_;
v_isShared_1469_ = v_isSharedCheck_1473_;
goto v_resetjp_1467_;
}
else
{
lean_inc(v_a_1466_);
lean_dec(v___y_1454_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1473_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
lean_object* v___x_1471_; 
if (v_isShared_1469_ == 0)
{
v___x_1471_ = v___x_1468_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v_a_1466_);
v___x_1471_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
return v___x_1471_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1___boxed(lean_object* v___x_1493_, lean_object* v___x_1494_, lean_object* v___x_1495_, lean_object* v_xs_1496_, lean_object* v_andEqs_1497_, lean_object* v_h_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
uint8_t v___x_13452__boxed_1504_; uint8_t v___x_13453__boxed_1505_; uint8_t v___x_13454__boxed_1506_; lean_object* v_res_1507_; 
v___x_13452__boxed_1504_ = lean_unbox(v___x_1493_);
v___x_13453__boxed_1505_ = lean_unbox(v___x_1494_);
v___x_13454__boxed_1506_ = lean_unbox(v___x_1495_);
v_res_1507_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1(v___x_13452__boxed_1504_, v___x_13453__boxed_1505_, v___x_13454__boxed_1506_, v_xs_1496_, v_andEqs_1497_, v_h_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_);
lean_dec(v___y_1502_);
lean_dec_ref(v___y_1501_);
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
return v_res_1507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0(lean_object* v_k_1508_, lean_object* v_b_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v___x_1515_; 
lean_inc(v___y_1513_);
lean_inc_ref(v___y_1512_);
lean_inc(v___y_1511_);
lean_inc_ref(v___y_1510_);
v___x_1515_ = lean_apply_6(v_k_1508_, v_b_1509_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, lean_box(0));
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0___boxed(lean_object* v_k_1516_, lean_object* v_b_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_){
_start:
{
lean_object* v_res_1523_; 
v_res_1523_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0(v_k_1516_, v_b_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(lean_object* v_name_1524_, uint8_t v_bi_1525_, lean_object* v_type_1526_, lean_object* v_k_1527_, uint8_t v_kind_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_){
_start:
{
lean_object* v___f_1534_; lean_object* v___x_1535_; 
v___f_1534_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1534_, 0, v_k_1527_);
v___x_1535_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1524_, v_bi_1525_, v_type_1526_, v___f_1534_, v_kind_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_);
if (lean_ptr_tag(v___x_1535_) == 0)
{
lean_object* v_a_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1543_; 
v_a_1536_ = lean_ctor_get(v___x_1535_, 0);
v_isSharedCheck_1543_ = !lean_is_exclusive(v___x_1535_);
if (v_isSharedCheck_1543_ == 0)
{
v___x_1538_ = v___x_1535_;
v_isShared_1539_ = v_isSharedCheck_1543_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_a_1536_);
lean_dec(v___x_1535_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1543_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v___x_1541_; 
if (v_isShared_1539_ == 0)
{
v___x_1541_ = v___x_1538_;
goto v_reusejp_1540_;
}
else
{
lean_object* v_reuseFailAlloc_1542_; 
v_reuseFailAlloc_1542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1542_, 0, v_a_1536_);
v___x_1541_ = v_reuseFailAlloc_1542_;
goto v_reusejp_1540_;
}
v_reusejp_1540_:
{
return v___x_1541_;
}
}
}
else
{
lean_object* v_a_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1551_; 
v_a_1544_ = lean_ctor_get(v___x_1535_, 0);
v_isSharedCheck_1551_ = !lean_is_exclusive(v___x_1535_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1546_ = v___x_1535_;
v_isShared_1547_ = v_isSharedCheck_1551_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_a_1544_);
lean_dec(v___x_1535_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1551_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v___x_1549_; 
if (v_isShared_1547_ == 0)
{
v___x_1549_ = v___x_1546_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_a_1544_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
return v___x_1549_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg___boxed(lean_object* v_name_1552_, lean_object* v_bi_1553_, lean_object* v_type_1554_, lean_object* v_k_1555_, lean_object* v_kind_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_){
_start:
{
uint8_t v_bi_boxed_1562_; uint8_t v_kind_boxed_1563_; lean_object* v_res_1564_; 
v_bi_boxed_1562_ = lean_unbox(v_bi_1553_);
v_kind_boxed_1563_ = lean_unbox(v_kind_1556_);
v_res_1564_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(v_name_1552_, v_bi_boxed_1562_, v_type_1554_, v_k_1555_, v_kind_boxed_1563_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
lean_dec(v___y_1558_);
lean_dec_ref(v___y_1557_);
return v_res_1564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(lean_object* v_name_1565_, lean_object* v_type_1566_, lean_object* v_k_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_){
_start:
{
uint8_t v___x_1573_; uint8_t v___x_1574_; lean_object* v___x_1575_; 
v___x_1573_ = 0;
v___x_1574_ = 0;
v___x_1575_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(v_name_1565_, v___x_1573_, v_type_1566_, v_k_1567_, v___x_1574_, v___y_1568_, v___y_1569_, v___y_1570_, v___y_1571_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg___boxed(lean_object* v_name_1576_, lean_object* v_type_1577_, lean_object* v_k_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_){
_start:
{
lean_object* v_res_1584_; 
v_res_1584_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v_name_1576_, v_type_1577_, v_k_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_);
lean_dec(v___y_1582_);
lean_dec_ref(v___y_1581_);
lean_dec(v___y_1580_);
lean_dec_ref(v___y_1579_);
return v_res_1584_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(lean_object* v_cls_1588_, lean_object* v_msg_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_){
_start:
{
lean_object* v_ref_1595_; lean_object* v___x_1596_; lean_object* v_a_1597_; lean_object* v___x_1599_; uint8_t v_isShared_1600_; uint8_t v_isSharedCheck_1642_; 
v_ref_1595_ = lean_ctor_get(v___y_1592_, 2);
v___x_1596_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msg_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_);
v_a_1597_ = lean_ctor_get(v___x_1596_, 0);
v_isSharedCheck_1642_ = !lean_is_exclusive(v___x_1596_);
if (v_isSharedCheck_1642_ == 0)
{
v___x_1599_ = v___x_1596_;
v_isShared_1600_ = v_isSharedCheck_1642_;
goto v_resetjp_1598_;
}
else
{
lean_inc(v_a_1597_);
lean_dec(v___x_1596_);
v___x_1599_ = lean_box(0);
v_isShared_1600_ = v_isSharedCheck_1642_;
goto v_resetjp_1598_;
}
v_resetjp_1598_:
{
lean_object* v___x_1601_; lean_object* v_traceState_1602_; lean_object* v_env_1603_; lean_object* v_nextMacroScope_1604_; lean_object* v_ngen_1605_; lean_object* v_auxDeclNGen_1606_; lean_object* v_cache_1607_; lean_object* v_recordedDeps_1608_; lean_object* v_messages_1609_; lean_object* v_infoState_1610_; lean_object* v_snapshotTasks_1611_; lean_object* v___x_1613_; uint8_t v_isShared_1614_; uint8_t v_isSharedCheck_1641_; 
v___x_1601_ = lean_st_ref_take(v___y_1593_);
v_traceState_1602_ = lean_ctor_get(v___x_1601_, 4);
v_env_1603_ = lean_ctor_get(v___x_1601_, 0);
v_nextMacroScope_1604_ = lean_ctor_get(v___x_1601_, 1);
v_ngen_1605_ = lean_ctor_get(v___x_1601_, 2);
v_auxDeclNGen_1606_ = lean_ctor_get(v___x_1601_, 3);
v_cache_1607_ = lean_ctor_get(v___x_1601_, 5);
v_recordedDeps_1608_ = lean_ctor_get(v___x_1601_, 6);
v_messages_1609_ = lean_ctor_get(v___x_1601_, 7);
v_infoState_1610_ = lean_ctor_get(v___x_1601_, 8);
v_snapshotTasks_1611_ = lean_ctor_get(v___x_1601_, 9);
v_isSharedCheck_1641_ = !lean_is_exclusive(v___x_1601_);
if (v_isSharedCheck_1641_ == 0)
{
v___x_1613_ = v___x_1601_;
v_isShared_1614_ = v_isSharedCheck_1641_;
goto v_resetjp_1612_;
}
else
{
lean_inc(v_snapshotTasks_1611_);
lean_inc(v_infoState_1610_);
lean_inc(v_messages_1609_);
lean_inc(v_recordedDeps_1608_);
lean_inc(v_cache_1607_);
lean_inc(v_traceState_1602_);
lean_inc(v_auxDeclNGen_1606_);
lean_inc(v_ngen_1605_);
lean_inc(v_nextMacroScope_1604_);
lean_inc(v_env_1603_);
lean_dec(v___x_1601_);
v___x_1613_ = lean_box(0);
v_isShared_1614_ = v_isSharedCheck_1641_;
goto v_resetjp_1612_;
}
v_resetjp_1612_:
{
uint64_t v_tid_1615_; lean_object* v_traces_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1640_; 
v_tid_1615_ = lean_ctor_get_uint64(v_traceState_1602_, sizeof(void*)*1);
v_traces_1616_ = lean_ctor_get(v_traceState_1602_, 0);
v_isSharedCheck_1640_ = !lean_is_exclusive(v_traceState_1602_);
if (v_isSharedCheck_1640_ == 0)
{
v___x_1618_ = v_traceState_1602_;
v_isShared_1619_ = v_isSharedCheck_1640_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_traces_1616_);
lean_dec(v_traceState_1602_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1640_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; double v___x_1622_; uint8_t v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1631_; 
v___x_1620_ = lean_box(0);
v___x_1621_ = lean_box(0);
v___x_1622_ = lean_float_of_bits(0ULL);
v___x_1623_ = 0;
v___x_1624_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0));
v___x_1625_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1625_, 0, v_cls_1588_);
lean_ctor_set(v___x_1625_, 1, v___x_1621_);
lean_ctor_set(v___x_1625_, 2, v___x_1624_);
lean_ctor_set_float(v___x_1625_, sizeof(void*)*3, v___x_1622_);
lean_ctor_set_float(v___x_1625_, sizeof(void*)*3 + 8, v___x_1622_);
lean_ctor_set_uint8(v___x_1625_, sizeof(void*)*3 + 16, v___x_1623_);
v___x_1626_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__1));
v___x_1627_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1627_, 0, v___x_1625_);
lean_ctor_set(v___x_1627_, 1, v_a_1597_);
lean_ctor_set(v___x_1627_, 2, v___x_1626_);
lean_inc(v_ref_1595_);
v___x_1628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1628_, 0, v_ref_1595_);
lean_ctor_set(v___x_1628_, 1, v___x_1627_);
v___x_1629_ = l_Lean_PersistentArray_push___redArg(v_traces_1616_, v___x_1628_);
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 0, v___x_1629_);
v___x_1631_ = v___x_1618_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v___x_1629_);
lean_ctor_set_uint64(v_reuseFailAlloc_1639_, sizeof(void*)*1, v_tid_1615_);
v___x_1631_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
lean_object* v___x_1633_; 
if (v_isShared_1614_ == 0)
{
lean_ctor_set(v___x_1613_, 4, v___x_1631_);
v___x_1633_ = v___x_1613_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_env_1603_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v_nextMacroScope_1604_);
lean_ctor_set(v_reuseFailAlloc_1638_, 2, v_ngen_1605_);
lean_ctor_set(v_reuseFailAlloc_1638_, 3, v_auxDeclNGen_1606_);
lean_ctor_set(v_reuseFailAlloc_1638_, 4, v___x_1631_);
lean_ctor_set(v_reuseFailAlloc_1638_, 5, v_cache_1607_);
lean_ctor_set(v_reuseFailAlloc_1638_, 6, v_recordedDeps_1608_);
lean_ctor_set(v_reuseFailAlloc_1638_, 7, v_messages_1609_);
lean_ctor_set(v_reuseFailAlloc_1638_, 8, v_infoState_1610_);
lean_ctor_set(v_reuseFailAlloc_1638_, 9, v_snapshotTasks_1611_);
v___x_1633_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
lean_object* v___x_1634_; lean_object* v___x_1636_; 
v___x_1634_ = lean_st_ref_put(v___y_1593_, v___x_1633_);
if (v_isShared_1600_ == 0)
{
lean_ctor_set(v___x_1599_, 0, v___x_1620_);
v___x_1636_ = v___x_1599_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v___x_1620_);
v___x_1636_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
return v___x_1636_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___boxed(lean_object* v_cls_1643_, lean_object* v_msg_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_){
_start:
{
lean_object* v_res_1650_; 
v_res_1650_ = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_1643_, v_msg_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_);
lean_dec(v___y_1648_);
lean_dec_ref(v___y_1647_);
lean_dec(v___y_1646_);
lean_dec_ref(v___y_1645_);
return v_res_1650_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5(void){
_start:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; 
v___x_1658_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__4));
v___x_1659_ = l_Lean_stringToMessageData(v___x_1658_);
return v___x_1659_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2(lean_object* v_eq_1660_, lean_object* v_andEqs_1661_, lean_object* v_xs_1662_, lean_object* v_name_1663_, lean_object* v_levelParams_1664_, lean_object* v_cls_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_){
_start:
{
lean_object* v___x_1671_; 
lean_inc_ref(v_andEqs_1661_);
lean_inc_ref(v_eq_1660_);
v___x_1671_ = l_Lean_mkArrow(v_eq_1660_, v_andEqs_1661_, v___y_1668_, v___y_1669_);
if (lean_ptr_tag(v___x_1671_) == 0)
{
lean_object* v_a_1672_; uint8_t v___x_1673_; uint8_t v___x_1674_; uint8_t v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___f_1679_; lean_object* v___x_1680_; 
v_a_1672_ = lean_ctor_get(v___x_1671_, 0);
lean_inc(v_a_1672_);
lean_dec_ref_known(v___x_1671_, 1);
v___x_1673_ = 0;
v___x_1674_ = 1;
v___x_1675_ = 1;
v___x_1676_ = lean_box(v___x_1673_);
v___x_1677_ = lean_box(v___x_1674_);
v___x_1678_ = lean_box(v___x_1675_);
lean_inc_ref(v_xs_1662_);
v___f_1679_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__1___boxed), 11, 5);
lean_closure_set(v___f_1679_, 0, v___x_1676_);
lean_closure_set(v___f_1679_, 1, v___x_1677_);
lean_closure_set(v___f_1679_, 2, v___x_1678_);
lean_closure_set(v___f_1679_, 3, v_xs_1662_);
lean_closure_set(v___f_1679_, 4, v_andEqs_1661_);
v___x_1680_ = l_Lean_Meta_mkForallFVars(v_xs_1662_, v_a_1672_, v___x_1673_, v___x_1674_, v___x_1674_, v___x_1675_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_);
lean_dec_ref(v_xs_1662_);
if (lean_ptr_tag(v___x_1680_) == 0)
{
lean_object* v_a_1681_; lean_object* v___y_1683_; lean_object* v___y_1684_; lean_object* v___y_1685_; lean_object* v___y_1686_; lean_object* v_toCold_1714_; lean_object* v_options_1715_; uint8_t v_hasTrace_1716_; 
v_a_1681_ = lean_ctor_get(v___x_1680_, 0);
lean_inc(v_a_1681_);
lean_dec_ref_known(v___x_1680_, 1);
v_toCold_1714_ = lean_ctor_get(v___y_1668_, 0);
v_options_1715_ = lean_ctor_get(v_toCold_1714_, 2);
v_hasTrace_1716_ = lean_ctor_get_uint8(v_options_1715_, sizeof(void*)*1);
if (v_hasTrace_1716_ == 0)
{
lean_dec(v_cls_1665_);
v___y_1683_ = v___y_1666_;
v___y_1684_ = v___y_1667_;
v___y_1685_ = v___y_1668_;
v___y_1686_ = v___y_1669_;
goto v___jp_1682_;
}
else
{
lean_object* v_inheritedTraceOptions_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; uint8_t v___x_1720_; 
v_inheritedTraceOptions_1717_ = lean_ctor_get(v_toCold_1714_, 11);
v___x_1718_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__3));
lean_inc(v_cls_1665_);
v___x_1719_ = l_Lean_Name_append(v___x_1718_, v_cls_1665_);
v___x_1720_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1717_, v_options_1715_, v___x_1719_);
lean_dec(v___x_1719_);
if (v___x_1720_ == 0)
{
lean_dec(v_cls_1665_);
v___y_1683_ = v___y_1666_;
v___y_1684_ = v___y_1667_;
v___y_1685_ = v___y_1668_;
v___y_1686_ = v___y_1669_;
goto v___jp_1682_;
}
else
{
lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1721_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
lean_inc(v_a_1681_);
v___x_1722_ = l_Lean_MessageData_ofExpr(v_a_1681_);
v___x_1723_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1723_, 0, v___x_1721_);
lean_ctor_set(v___x_1723_, 1, v___x_1722_);
v___x_1724_ = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_1665_, v___x_1723_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_);
if (lean_ptr_tag(v___x_1724_) == 0)
{
lean_dec_ref_known(v___x_1724_, 1);
v___y_1683_ = v___y_1666_;
v___y_1684_ = v___y_1667_;
v___y_1685_ = v___y_1668_;
v___y_1686_ = v___y_1669_;
goto v___jp_1682_;
}
else
{
lean_dec(v_a_1681_);
lean_dec_ref(v___f_1679_);
lean_dec(v_levelParams_1664_);
lean_dec(v_name_1663_);
lean_dec_ref(v_eq_1660_);
return v___x_1724_;
}
}
}
v___jp_1682_:
{
lean_object* v___x_1687_; lean_object* v___x_1688_; 
v___x_1687_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__1));
v___x_1688_ = l_Lean_Core_mkFreshUserName(v___x_1687_, v___y_1685_, v___y_1686_);
if (lean_ptr_tag(v___x_1688_) == 0)
{
lean_object* v_a_1689_; lean_object* v___x_1690_; 
v_a_1689_ = lean_ctor_get(v___x_1688_, 0);
lean_inc(v_a_1689_);
lean_dec_ref_known(v___x_1688_, 1);
v___x_1690_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v_a_1689_, v_eq_1660_, v___f_1679_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_);
if (lean_ptr_tag(v___x_1690_) == 0)
{
lean_object* v_a_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
v_a_1691_ = lean_ctor_get(v___x_1690_, 0);
lean_inc(v_a_1691_);
lean_dec_ref_known(v___x_1690_, 1);
lean_inc(v_name_1663_);
v___x_1692_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1692_, 0, v_name_1663_);
lean_ctor_set(v___x_1692_, 1, v_levelParams_1664_);
lean_ctor_set(v___x_1692_, 2, v_a_1681_);
v___x_1693_ = lean_box(0);
v___x_1694_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1694_, 0, v_name_1663_);
lean_ctor_set(v___x_1694_, 1, v___x_1693_);
v___x_1695_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1692_);
lean_ctor_set(v___x_1695_, 1, v_a_1691_);
lean_ctor_set(v___x_1695_, 2, v___x_1694_);
v___x_1696_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1696_, 0, v___x_1695_);
v___x_1697_ = l_Lean_addDecl(v___x_1696_, v___x_1673_, v___y_1685_, v___y_1686_);
return v___x_1697_;
}
else
{
lean_object* v_a_1698_; lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1705_; 
lean_dec(v_a_1681_);
lean_dec(v_levelParams_1664_);
lean_dec(v_name_1663_);
v_a_1698_ = lean_ctor_get(v___x_1690_, 0);
v_isSharedCheck_1705_ = !lean_is_exclusive(v___x_1690_);
if (v_isSharedCheck_1705_ == 0)
{
v___x_1700_ = v___x_1690_;
v_isShared_1701_ = v_isSharedCheck_1705_;
goto v_resetjp_1699_;
}
else
{
lean_inc(v_a_1698_);
lean_dec(v___x_1690_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1705_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v___x_1703_; 
if (v_isShared_1701_ == 0)
{
v___x_1703_ = v___x_1700_;
goto v_reusejp_1702_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v_a_1698_);
v___x_1703_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1702_;
}
v_reusejp_1702_:
{
return v___x_1703_;
}
}
}
}
else
{
lean_object* v_a_1706_; lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_1713_; 
lean_dec(v_a_1681_);
lean_dec_ref(v___f_1679_);
lean_dec(v_levelParams_1664_);
lean_dec(v_name_1663_);
lean_dec_ref(v_eq_1660_);
v_a_1706_ = lean_ctor_get(v___x_1688_, 0);
v_isSharedCheck_1713_ = !lean_is_exclusive(v___x_1688_);
if (v_isSharedCheck_1713_ == 0)
{
v___x_1708_ = v___x_1688_;
v_isShared_1709_ = v_isSharedCheck_1713_;
goto v_resetjp_1707_;
}
else
{
lean_inc(v_a_1706_);
lean_dec(v___x_1688_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_1713_;
goto v_resetjp_1707_;
}
v_resetjp_1707_:
{
lean_object* v___x_1711_; 
if (v_isShared_1709_ == 0)
{
v___x_1711_ = v___x_1708_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v_a_1706_);
v___x_1711_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
return v___x_1711_;
}
}
}
}
}
else
{
lean_object* v_a_1725_; lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1732_; 
lean_dec_ref(v___f_1679_);
lean_dec(v_cls_1665_);
lean_dec(v_levelParams_1664_);
lean_dec(v_name_1663_);
lean_dec_ref(v_eq_1660_);
v_a_1725_ = lean_ctor_get(v___x_1680_, 0);
v_isSharedCheck_1732_ = !lean_is_exclusive(v___x_1680_);
if (v_isSharedCheck_1732_ == 0)
{
v___x_1727_ = v___x_1680_;
v_isShared_1728_ = v_isSharedCheck_1732_;
goto v_resetjp_1726_;
}
else
{
lean_inc(v_a_1725_);
lean_dec(v___x_1680_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1732_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
lean_object* v___x_1730_; 
if (v_isShared_1728_ == 0)
{
v___x_1730_ = v___x_1727_;
goto v_reusejp_1729_;
}
else
{
lean_object* v_reuseFailAlloc_1731_; 
v_reuseFailAlloc_1731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1731_, 0, v_a_1725_);
v___x_1730_ = v_reuseFailAlloc_1731_;
goto v_reusejp_1729_;
}
v_reusejp_1729_:
{
return v___x_1730_;
}
}
}
}
else
{
lean_object* v_a_1733_; lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1740_; 
lean_dec(v_cls_1665_);
lean_dec(v_levelParams_1664_);
lean_dec(v_name_1663_);
lean_dec_ref(v_xs_1662_);
lean_dec_ref(v_andEqs_1661_);
lean_dec_ref(v_eq_1660_);
v_a_1733_ = lean_ctor_get(v___x_1671_, 0);
v_isSharedCheck_1740_ = !lean_is_exclusive(v___x_1671_);
if (v_isSharedCheck_1740_ == 0)
{
v___x_1735_ = v___x_1671_;
v_isShared_1736_ = v_isSharedCheck_1740_;
goto v_resetjp_1734_;
}
else
{
lean_inc(v_a_1733_);
lean_dec(v___x_1671_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1740_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v___x_1738_; 
if (v_isShared_1736_ == 0)
{
v___x_1738_ = v___x_1735_;
goto v_reusejp_1737_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v_a_1733_);
v___x_1738_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1737_;
}
v_reusejp_1737_:
{
return v___x_1738_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___boxed(lean_object* v_eq_1741_, lean_object* v_andEqs_1742_, lean_object* v_xs_1743_, lean_object* v_name_1744_, lean_object* v_levelParams_1745_, lean_object* v_cls_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_){
_start:
{
lean_object* v_res_1752_; 
v_res_1752_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2(v_eq_1741_, v_andEqs_1742_, v_xs_1743_, v_name_1744_, v_levelParams_1745_, v_cls_1746_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
lean_dec(v___y_1750_);
lean_dec_ref(v___y_1749_);
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
return v_res_1752_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1754_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__0));
v___x_1755_ = l_Lean_stringToMessageData(v___x_1754_);
return v___x_1755_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3(void){
_start:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; 
v___x_1757_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__2));
v___x_1758_ = l_Lean_stringToMessageData(v___x_1757_);
return v___x_1758_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3(lean_object* v_name_1759_, lean_object* v_x_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_){
_start:
{
lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; 
v___x_1766_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__1);
v___x_1767_ = l_Lean_MessageData_ofName(v_name_1759_);
v___x_1768_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1766_);
lean_ctor_set(v___x_1768_, 1, v___x_1767_);
v___x_1769_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_1770_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1768_);
lean_ctor_set(v___x_1770_, 1, v___x_1769_);
v___x_1771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1770_);
return v___x_1771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___boxed(lean_object* v_name_1772_, lean_object* v_x_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_){
_start:
{
lean_object* v_res_1779_; 
v_res_1779_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3(v_name_1772_, v_x_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_);
lean_dec(v___y_1777_);
lean_dec_ref(v___y_1776_);
lean_dec(v___y_1775_);
lean_dec_ref(v___y_1774_);
lean_dec_ref(v_x_1773_);
return v_res_1779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5(size_t v_sz_1780_, size_t v_i_1781_, lean_object* v_bs_1782_){
_start:
{
uint8_t v___x_1783_; 
v___x_1783_ = lean_usize_dec_lt(v_i_1781_, v_sz_1780_);
if (v___x_1783_ == 0)
{
return v_bs_1782_;
}
else
{
lean_object* v_v_1784_; lean_object* v___x_1785_; lean_object* v_bs_x27_1786_; lean_object* v___x_1787_; uint8_t v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; size_t v___x_1791_; size_t v___x_1792_; lean_object* v___x_1793_; 
v_v_1784_ = lean_array_uget(v_bs_1782_, v_i_1781_);
v___x_1785_ = lean_unsigned_to_nat(0u);
v_bs_x27_1786_ = lean_array_uset(v_bs_1782_, v_i_1781_, v___x_1785_);
v___x_1787_ = l_Lean_Expr_fvarId_x21(v_v_1784_);
lean_dec(v_v_1784_);
v___x_1788_ = 1;
v___x_1789_ = lean_box(v___x_1788_);
v___x_1790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1790_, 0, v___x_1787_);
lean_ctor_set(v___x_1790_, 1, v___x_1789_);
v___x_1791_ = ((size_t)1ULL);
v___x_1792_ = lean_usize_add(v_i_1781_, v___x_1791_);
v___x_1793_ = lean_array_uset(v_bs_x27_1786_, v_i_1781_, v___x_1790_);
v_i_1781_ = v___x_1792_;
v_bs_1782_ = v___x_1793_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5___boxed(lean_object* v_sz_1795_, lean_object* v_i_1796_, lean_object* v_bs_1797_){
_start:
{
size_t v_sz_boxed_1798_; size_t v_i_boxed_1799_; lean_object* v_res_1800_; 
v_sz_boxed_1798_ = lean_unbox_usize(v_sz_1795_);
lean_dec(v_sz_1795_);
v_i_boxed_1799_ = lean_unbox_usize(v_i_1796_);
lean_dec(v_i_1796_);
v_res_1800_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5(v_sz_boxed_1798_, v_i_boxed_1799_, v_bs_1797_);
return v_res_1800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(lean_object* v_bs_1801_, lean_object* v_k_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_){
_start:
{
lean_object* v___x_1808_; 
v___x_1808_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_box(0), v_bs_1801_, v_k_1802_, v___y_1803_, v___y_1804_, v___y_1805_, v___y_1806_);
if (lean_ptr_tag(v___x_1808_) == 0)
{
lean_object* v_a_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1816_; 
v_a_1809_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1816_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1816_ == 0)
{
v___x_1811_ = v___x_1808_;
v_isShared_1812_ = v_isSharedCheck_1816_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_a_1809_);
lean_dec(v___x_1808_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1816_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
lean_object* v___x_1814_; 
if (v_isShared_1812_ == 0)
{
v___x_1814_ = v___x_1811_;
goto v_reusejp_1813_;
}
else
{
lean_object* v_reuseFailAlloc_1815_; 
v_reuseFailAlloc_1815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1815_, 0, v_a_1809_);
v___x_1814_ = v_reuseFailAlloc_1815_;
goto v_reusejp_1813_;
}
v_reusejp_1813_:
{
return v___x_1814_;
}
}
}
else
{
lean_object* v_a_1817_; lean_object* v___x_1819_; uint8_t v_isShared_1820_; uint8_t v_isSharedCheck_1824_; 
v_a_1817_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1824_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1824_ == 0)
{
v___x_1819_ = v___x_1808_;
v_isShared_1820_ = v_isSharedCheck_1824_;
goto v_resetjp_1818_;
}
else
{
lean_inc(v_a_1817_);
lean_dec(v___x_1808_);
v___x_1819_ = lean_box(0);
v_isShared_1820_ = v_isSharedCheck_1824_;
goto v_resetjp_1818_;
}
v_resetjp_1818_:
{
lean_object* v___x_1822_; 
if (v_isShared_1820_ == 0)
{
v___x_1822_ = v___x_1819_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v_a_1817_);
v___x_1822_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
return v___x_1822_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg___boxed(lean_object* v_bs_1825_, lean_object* v_k_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(v_bs_1825_, v_k_1826_, v___y_1827_, v___y_1828_, v___y_1829_, v___y_1830_);
lean_dec(v___y_1830_);
lean_dec_ref(v___y_1829_);
lean_dec(v___y_1828_);
lean_dec_ref(v___y_1827_);
lean_dec_ref(v_bs_1825_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(lean_object* v_bs_1833_, lean_object* v_k_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_){
_start:
{
size_t v_sz_1840_; size_t v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; 
v_sz_1840_ = lean_array_size(v_bs_1833_);
v___x_1841_ = ((size_t)0ULL);
v___x_1842_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__5(v_sz_1840_, v___x_1841_, v_bs_1833_);
v___x_1843_ = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(v___x_1842_, v_k_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_);
lean_dec_ref(v___x_1842_);
return v___x_1843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg___boxed(lean_object* v_bs_1844_, lean_object* v_k_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_){
_start:
{
lean_object* v_res_1851_; 
v_res_1851_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_bs_1844_, v_k_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_);
lean_dec(v___y_1849_);
lean_dec_ref(v___y_1848_);
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
return v_res_1851_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12(lean_object* v_e_1852_){
_start:
{
if (lean_ptr_tag(v_e_1852_) == 0)
{
uint8_t v___x_1853_; 
v___x_1853_ = 2;
return v___x_1853_;
}
else
{
uint8_t v___x_1854_; 
v___x_1854_ = 0;
return v___x_1854_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12___boxed(lean_object* v_e_1855_){
_start:
{
uint8_t v_res_1856_; lean_object* v_r_1857_; 
v_res_1856_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12(v_e_1855_);
lean_dec_ref(v_e_1855_);
v_r_1857_ = lean_box(v_res_1856_);
return v_r_1857_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11(size_t v_sz_1858_, size_t v_i_1859_, lean_object* v_bs_1860_){
_start:
{
uint8_t v___x_1861_; 
v___x_1861_ = lean_usize_dec_lt(v_i_1859_, v_sz_1858_);
if (v___x_1861_ == 0)
{
return v_bs_1860_;
}
else
{
lean_object* v_v_1862_; lean_object* v_msg_1863_; lean_object* v___x_1864_; lean_object* v_bs_x27_1865_; size_t v___x_1866_; size_t v___x_1867_; lean_object* v___x_1868_; 
v_v_1862_ = lean_array_uget_borrowed(v_bs_1860_, v_i_1859_);
v_msg_1863_ = lean_ctor_get(v_v_1862_, 1);
lean_inc_ref(v_msg_1863_);
v___x_1864_ = lean_unsigned_to_nat(0u);
v_bs_x27_1865_ = lean_array_uset(v_bs_1860_, v_i_1859_, v___x_1864_);
v___x_1866_ = ((size_t)1ULL);
v___x_1867_ = lean_usize_add(v_i_1859_, v___x_1866_);
v___x_1868_ = lean_array_uset(v_bs_x27_1865_, v_i_1859_, v_msg_1863_);
v_i_1859_ = v___x_1867_;
v_bs_1860_ = v___x_1868_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11___boxed(lean_object* v_sz_1870_, lean_object* v_i_1871_, lean_object* v_bs_1872_){
_start:
{
size_t v_sz_boxed_1873_; size_t v_i_boxed_1874_; lean_object* v_res_1875_; 
v_sz_boxed_1873_ = lean_unbox_usize(v_sz_1870_);
lean_dec(v_sz_1870_);
v_i_boxed_1874_ = lean_unbox_usize(v_i_1871_);
lean_dec(v_i_1871_);
v_res_1875_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11(v_sz_boxed_1873_, v_i_boxed_1874_, v_bs_1872_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10(lean_object* v_oldTraces_1876_, lean_object* v_data_1877_, lean_object* v_ref_1878_, lean_object* v_msg_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_){
_start:
{
lean_object* v_toCold_1885_; lean_object* v_currRecDepth_1886_; lean_object* v_ref_1887_; uint16_t v_optionFlags_1888_; uint8_t v_suppressElabErrors_1889_; uint8_t v_checkDeprecated_1890_; uint8_t v_isRecordingDeps_1891_; lean_object* v_ref_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v_traceState_1895_; lean_object* v_traces_1896_; lean_object* v___x_1897_; size_t v_sz_1898_; size_t v___x_1899_; lean_object* v___x_1900_; lean_object* v_msg_1901_; lean_object* v___x_1902_; lean_object* v_a_1903_; lean_object* v___x_1905_; uint8_t v_isShared_1906_; uint8_t v_isSharedCheck_1941_; 
v_toCold_1885_ = lean_ctor_get(v___y_1882_, 0);
v_currRecDepth_1886_ = lean_ctor_get(v___y_1882_, 1);
v_ref_1887_ = lean_ctor_get(v___y_1882_, 2);
v_optionFlags_1888_ = lean_ctor_get_uint16(v___y_1882_, sizeof(void*)*3);
v_suppressElabErrors_1889_ = lean_ctor_get_uint8(v___y_1882_, sizeof(void*)*3 + 2);
v_checkDeprecated_1890_ = lean_ctor_get_uint8(v___y_1882_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1891_ = lean_ctor_get_uint8(v___y_1882_, sizeof(void*)*3 + 4);
v_ref_1892_ = l_Lean_replaceRef(v_ref_1878_, v_ref_1887_);
lean_inc(v_currRecDepth_1886_);
lean_inc_ref(v_toCold_1885_);
v___x_1893_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1893_, 0, v_toCold_1885_);
lean_ctor_set(v___x_1893_, 1, v_currRecDepth_1886_);
lean_ctor_set(v___x_1893_, 2, v_ref_1892_);
lean_ctor_set_uint16(v___x_1893_, sizeof(void*)*3, v_optionFlags_1888_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 2, v_suppressElabErrors_1889_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 3, v_checkDeprecated_1890_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 4, v_isRecordingDeps_1891_);
v___x_1894_ = lean_st_ref_get(v___y_1883_);
v_traceState_1895_ = lean_ctor_get(v___x_1894_, 4);
lean_inc_ref(v_traceState_1895_);
lean_dec(v___x_1894_);
v_traces_1896_ = lean_ctor_get(v_traceState_1895_, 0);
lean_inc_ref(v_traces_1896_);
lean_dec_ref(v_traceState_1895_);
v___x_1897_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1896_);
lean_dec_ref(v_traces_1896_);
v_sz_1898_ = lean_array_size(v___x_1897_);
v___x_1899_ = ((size_t)0ULL);
v___x_1900_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10_spec__11(v_sz_1898_, v___x_1899_, v___x_1897_);
v_msg_1901_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_1901_, 0, v_data_1877_);
lean_ctor_set(v_msg_1901_, 1, v_msg_1879_);
lean_ctor_set(v_msg_1901_, 2, v___x_1900_);
v___x_1902_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0_spec__0(v_msg_1901_, v___y_1880_, v___y_1881_, v___x_1893_, v___y_1883_);
lean_dec_ref_known(v___x_1893_, 3);
v_a_1903_ = lean_ctor_get(v___x_1902_, 0);
v_isSharedCheck_1941_ = !lean_is_exclusive(v___x_1902_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1905_ = v___x_1902_;
v_isShared_1906_ = v_isSharedCheck_1941_;
goto v_resetjp_1904_;
}
else
{
lean_inc(v_a_1903_);
lean_dec(v___x_1902_);
v___x_1905_ = lean_box(0);
v_isShared_1906_ = v_isSharedCheck_1941_;
goto v_resetjp_1904_;
}
v_resetjp_1904_:
{
lean_object* v___x_1907_; lean_object* v_traceState_1908_; lean_object* v_env_1909_; lean_object* v_nextMacroScope_1910_; lean_object* v_ngen_1911_; lean_object* v_auxDeclNGen_1912_; lean_object* v_cache_1913_; lean_object* v_recordedDeps_1914_; lean_object* v_messages_1915_; lean_object* v_infoState_1916_; lean_object* v_snapshotTasks_1917_; lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1940_; 
v___x_1907_ = lean_st_ref_take(v___y_1883_);
v_traceState_1908_ = lean_ctor_get(v___x_1907_, 4);
v_env_1909_ = lean_ctor_get(v___x_1907_, 0);
v_nextMacroScope_1910_ = lean_ctor_get(v___x_1907_, 1);
v_ngen_1911_ = lean_ctor_get(v___x_1907_, 2);
v_auxDeclNGen_1912_ = lean_ctor_get(v___x_1907_, 3);
v_cache_1913_ = lean_ctor_get(v___x_1907_, 5);
v_recordedDeps_1914_ = lean_ctor_get(v___x_1907_, 6);
v_messages_1915_ = lean_ctor_get(v___x_1907_, 7);
v_infoState_1916_ = lean_ctor_get(v___x_1907_, 8);
v_snapshotTasks_1917_ = lean_ctor_get(v___x_1907_, 9);
v_isSharedCheck_1940_ = !lean_is_exclusive(v___x_1907_);
if (v_isSharedCheck_1940_ == 0)
{
v___x_1919_ = v___x_1907_;
v_isShared_1920_ = v_isSharedCheck_1940_;
goto v_resetjp_1918_;
}
else
{
lean_inc(v_snapshotTasks_1917_);
lean_inc(v_infoState_1916_);
lean_inc(v_messages_1915_);
lean_inc(v_recordedDeps_1914_);
lean_inc(v_cache_1913_);
lean_inc(v_traceState_1908_);
lean_inc(v_auxDeclNGen_1912_);
lean_inc(v_ngen_1911_);
lean_inc(v_nextMacroScope_1910_);
lean_inc(v_env_1909_);
lean_dec(v___x_1907_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1940_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
uint64_t v_tid_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1938_; 
v_tid_1921_ = lean_ctor_get_uint64(v_traceState_1908_, sizeof(void*)*1);
v_isSharedCheck_1938_ = !lean_is_exclusive(v_traceState_1908_);
if (v_isSharedCheck_1938_ == 0)
{
lean_object* v_unused_1939_; 
v_unused_1939_ = lean_ctor_get(v_traceState_1908_, 0);
lean_dec(v_unused_1939_);
v___x_1923_ = v_traceState_1908_;
v_isShared_1924_ = v_isSharedCheck_1938_;
goto v_resetjp_1922_;
}
else
{
lean_dec(v_traceState_1908_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1938_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1929_; 
v___x_1925_ = lean_box(0);
v___x_1926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1926_, 0, v_ref_1878_);
lean_ctor_set(v___x_1926_, 1, v_a_1903_);
v___x_1927_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1876_, v___x_1926_);
if (v_isShared_1924_ == 0)
{
lean_ctor_set(v___x_1923_, 0, v___x_1927_);
v___x_1929_ = v___x_1923_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v___x_1927_);
lean_ctor_set_uint64(v_reuseFailAlloc_1937_, sizeof(void*)*1, v_tid_1921_);
v___x_1929_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
lean_object* v___x_1931_; 
if (v_isShared_1920_ == 0)
{
lean_ctor_set(v___x_1919_, 4, v___x_1929_);
v___x_1931_ = v___x_1919_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v_env_1909_);
lean_ctor_set(v_reuseFailAlloc_1936_, 1, v_nextMacroScope_1910_);
lean_ctor_set(v_reuseFailAlloc_1936_, 2, v_ngen_1911_);
lean_ctor_set(v_reuseFailAlloc_1936_, 3, v_auxDeclNGen_1912_);
lean_ctor_set(v_reuseFailAlloc_1936_, 4, v___x_1929_);
lean_ctor_set(v_reuseFailAlloc_1936_, 5, v_cache_1913_);
lean_ctor_set(v_reuseFailAlloc_1936_, 6, v_recordedDeps_1914_);
lean_ctor_set(v_reuseFailAlloc_1936_, 7, v_messages_1915_);
lean_ctor_set(v_reuseFailAlloc_1936_, 8, v_infoState_1916_);
lean_ctor_set(v_reuseFailAlloc_1936_, 9, v_snapshotTasks_1917_);
v___x_1931_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
lean_object* v___x_1932_; lean_object* v___x_1934_; 
v___x_1932_ = lean_st_ref_put(v___y_1883_, v___x_1931_);
if (v_isShared_1906_ == 0)
{
lean_ctor_set(v___x_1905_, 0, v___x_1925_);
v___x_1934_ = v___x_1905_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v___x_1925_);
v___x_1934_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
return v___x_1934_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10___boxed(lean_object* v_oldTraces_1942_, lean_object* v_data_1943_, lean_object* v_ref_1944_, lean_object* v_msg_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_){
_start:
{
lean_object* v_res_1951_; 
v_res_1951_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10(v_oldTraces_1942_, v_data_1943_, v_ref_1944_, v_msg_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_);
lean_dec(v___y_1949_);
lean_dec_ref(v___y_1948_);
lean_dec(v___y_1947_);
lean_dec_ref(v___y_1946_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(lean_object* v_x_1952_){
_start:
{
if (lean_ptr_tag(v_x_1952_) == 0)
{
lean_object* v_a_1954_; lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1961_; 
v_a_1954_ = lean_ctor_get(v_x_1952_, 0);
v_isSharedCheck_1961_ = !lean_is_exclusive(v_x_1952_);
if (v_isSharedCheck_1961_ == 0)
{
v___x_1956_ = v_x_1952_;
v_isShared_1957_ = v_isSharedCheck_1961_;
goto v_resetjp_1955_;
}
else
{
lean_inc(v_a_1954_);
lean_dec(v_x_1952_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1961_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v___x_1959_; 
if (v_isShared_1957_ == 0)
{
lean_ctor_set_tag(v___x_1956_, 1);
v___x_1959_ = v___x_1956_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1960_; 
v_reuseFailAlloc_1960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1960_, 0, v_a_1954_);
v___x_1959_ = v_reuseFailAlloc_1960_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
return v___x_1959_;
}
}
}
else
{
lean_object* v_a_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1969_; 
v_a_1962_ = lean_ctor_get(v_x_1952_, 0);
v_isSharedCheck_1969_ = !lean_is_exclusive(v_x_1952_);
if (v_isSharedCheck_1969_ == 0)
{
v___x_1964_ = v_x_1952_;
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_a_1962_);
lean_dec(v_x_1952_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
lean_object* v___x_1967_; 
if (v_isShared_1965_ == 0)
{
lean_ctor_set_tag(v___x_1964_, 0);
v___x_1967_ = v___x_1964_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1968_; 
v_reuseFailAlloc_1968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1968_, 0, v_a_1962_);
v___x_1967_ = v_reuseFailAlloc_1968_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
return v___x_1967_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg___boxed(lean_object* v_x_1970_, lean_object* v___y_1971_){
_start:
{
lean_object* v_res_1972_; 
v_res_1972_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_x_1970_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(lean_object* v_opts_1973_, lean_object* v_opt_1974_){
_start:
{
lean_object* v_name_1975_; lean_object* v_defValue_1976_; lean_object* v_map_1977_; lean_object* v___x_1978_; 
v_name_1975_ = lean_ctor_get(v_opt_1974_, 0);
v_defValue_1976_ = lean_ctor_get(v_opt_1974_, 1);
v_map_1977_ = lean_ctor_get(v_opts_1973_, 0);
v___x_1978_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1977_, v_name_1975_);
if (!lean_is_scalar(v___x_1978_))
{
lean_object* v_val_1979_; 
v_val_1979_ = lean_ctor_get(v___x_1978_, 0);
lean_inc(v_val_1979_);
lean_dec_ref_known(v___x_1978_, 1);
if (lean_obj_tag(v_val_1979_) == 3)
{
lean_object* v_v_1980_; 
v_v_1980_ = lean_ctor_get(v_val_1979_, 0);
lean_inc(v_v_1980_);
lean_dec_ref_known(v_val_1979_, 1);
return v_v_1980_;
}
else
{
lean_dec(v_val_1979_);
lean_inc(v_defValue_1976_);
return v_defValue_1976_;
}
}
else
{
lean_inc(v_defValue_1976_);
return v_defValue_1976_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13___boxed(lean_object* v_opts_1981_, lean_object* v_opt_1982_){
_start:
{
lean_object* v_res_1983_; 
v_res_1983_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(v_opts_1981_, v_opt_1982_);
lean_dec_ref(v_opt_1982_);
lean_dec_ref(v_opts_1981_);
return v_res_1983_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1(void){
_start:
{
lean_object* v___x_1985_; lean_object* v___x_1986_; 
v___x_1985_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__0));
v___x_1986_ = l_Lean_stringToMessageData(v___x_1985_);
return v___x_1986_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(lean_object* v_cls_1987_, uint8_t v_collapsed_1988_, lean_object* v_tag_1989_, lean_object* v_opts_1990_, uint8_t v_clsEnabled_1991_, lean_object* v_oldTraces_1992_, lean_object* v_msg_1993_, lean_object* v_resStartStop_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_){
_start:
{
lean_object* v_fst_2000_; lean_object* v_snd_2001_; lean_object* v___y_2003_; lean_object* v___y_2004_; lean_object* v_data_2005_; lean_object* v_fst_2008_; lean_object* v_snd_2009_; lean_object* v___x_2010_; uint8_t v___x_2011_; lean_object* v___y_2013_; lean_object* v_a_2014_; uint8_t v___y_2029_; double v___y_2061_; 
v_fst_2000_ = lean_ctor_get(v_resStartStop_1994_, 0);
lean_inc(v_fst_2000_);
v_snd_2001_ = lean_ctor_get(v_resStartStop_1994_, 1);
lean_inc(v_snd_2001_);
lean_dec_ref(v_resStartStop_1994_);
v_fst_2008_ = lean_ctor_get(v_snd_2001_, 0);
lean_inc(v_fst_2008_);
v_snd_2009_ = lean_ctor_get(v_snd_2001_, 1);
lean_inc(v_snd_2009_);
lean_dec(v_snd_2001_);
v___x_2010_ = l_Lean_trace_profiler;
v___x_2011_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_opts_1990_, v___x_2010_);
if (v___x_2011_ == 0)
{
v___y_2029_ = v___x_2011_;
goto v___jp_2028_;
}
else
{
lean_object* v___x_2066_; uint8_t v___x_2067_; 
v___x_2066_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2067_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_opts_1990_, v___x_2066_);
if (v___x_2067_ == 0)
{
lean_object* v___x_2068_; lean_object* v___x_2069_; double v___x_2070_; double v___x_2071_; double v___x_2072_; 
v___x_2068_ = l_Lean_trace_profiler_threshold;
v___x_2069_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(v_opts_1990_, v___x_2068_);
v___x_2070_ = lean_float_of_nat(v___x_2069_);
lean_dec(v___x_2069_);
v___x_2071_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2072_ = lean_float_div(v___x_2070_, v___x_2071_);
v___y_2061_ = v___x_2072_;
goto v___jp_2060_;
}
else
{
lean_object* v___x_2073_; lean_object* v___x_2074_; double v___x_2075_; 
v___x_2073_ = l_Lean_trace_profiler_threshold;
v___x_2074_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__13(v_opts_1990_, v___x_2073_);
v___x_2075_ = lean_float_of_nat(v___x_2074_);
lean_dec(v___x_2074_);
v___y_2061_ = v___x_2075_;
goto v___jp_2060_;
}
}
v___jp_2002_:
{
lean_object* v___x_2006_; 
lean_inc(v___y_2003_);
v___x_2006_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__10(v_oldTraces_1992_, v_data_2005_, v___y_2003_, v___y_2004_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_);
if (lean_ptr_tag(v___x_2006_) == 0)
{
lean_object* v___x_2007_; 
lean_dec_ref_known(v___x_2006_, 1);
v___x_2007_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_fst_2000_);
return v___x_2007_;
}
else
{
lean_dec(v_fst_2000_);
return v___x_2006_;
}
}
v___jp_2012_:
{
uint8_t v_result_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; double v___x_2018_; lean_object* v_data_2019_; 
v_result_2015_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__12(v_fst_2000_);
v___x_2016_ = lean_box(v_result_2015_);
v___x_2017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2016_);
v___x_2018_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1989_);
lean_inc_ref(v___x_2017_);
lean_inc(v_cls_1987_);
v_data_2019_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2019_, 0, v_cls_1987_);
lean_ctor_set(v_data_2019_, 1, v___x_2017_);
lean_ctor_set(v_data_2019_, 2, v_tag_1989_);
lean_ctor_set_float(v_data_2019_, sizeof(void*)*3, v___x_2018_);
lean_ctor_set_float(v_data_2019_, sizeof(void*)*3 + 8, v___x_2018_);
lean_ctor_set_uint8(v_data_2019_, sizeof(void*)*3 + 16, v_collapsed_1988_);
if (v___x_2011_ == 0)
{
lean_dec_ref_known(v___x_2017_, 1);
lean_dec(v_snd_2009_);
lean_dec(v_fst_2008_);
lean_dec_ref(v_tag_1989_);
lean_dec(v_cls_1987_);
v___y_2003_ = v___y_2013_;
v___y_2004_ = v_a_2014_;
v_data_2005_ = v_data_2019_;
goto v___jp_2002_;
}
else
{
lean_object* v_data_2020_; double v___x_2021_; double v___x_2022_; 
lean_dec_ref_known(v_data_2019_, 3);
v_data_2020_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2020_, 0, v_cls_1987_);
lean_ctor_set(v_data_2020_, 1, v___x_2017_);
lean_ctor_set(v_data_2020_, 2, v_tag_1989_);
v___x_2021_ = lean_unbox_float(v_fst_2008_);
lean_dec(v_fst_2008_);
lean_ctor_set_float(v_data_2020_, sizeof(void*)*3, v___x_2021_);
v___x_2022_ = lean_unbox_float(v_snd_2009_);
lean_dec(v_snd_2009_);
lean_ctor_set_float(v_data_2020_, sizeof(void*)*3 + 8, v___x_2022_);
lean_ctor_set_uint8(v_data_2020_, sizeof(void*)*3 + 16, v_collapsed_1988_);
v___y_2003_ = v___y_2013_;
v___y_2004_ = v_a_2014_;
v_data_2005_ = v_data_2020_;
goto v___jp_2002_;
}
}
v___jp_2023_:
{
lean_object* v_ref_2024_; lean_object* v___x_2025_; 
v_ref_2024_ = lean_ctor_get(v___y_1997_, 2);
lean_inc(v___y_1998_);
lean_inc_ref(v___y_1997_);
lean_inc(v___y_1996_);
lean_inc_ref(v___y_1995_);
lean_inc(v_fst_2000_);
v___x_2025_ = lean_apply_6(v_msg_1993_, v_fst_2000_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_, lean_box(0));
if (lean_ptr_tag(v___x_2025_) == 0)
{
lean_object* v_a_2026_; 
v_a_2026_ = lean_ctor_get(v___x_2025_, 0);
lean_inc(v_a_2026_);
lean_dec_ref_known(v___x_2025_, 1);
v___y_2013_ = v_ref_2024_;
v_a_2014_ = v_a_2026_;
goto v___jp_2012_;
}
else
{
lean_object* v___x_2027_; 
lean_dec_ref_known(v___x_2025_, 1);
v___x_2027_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___closed__1);
v___y_2013_ = v_ref_2024_;
v_a_2014_ = v___x_2027_;
goto v___jp_2012_;
}
}
v___jp_2028_:
{
if (v_clsEnabled_1991_ == 0)
{
if (v___y_2029_ == 0)
{
lean_object* v___x_2030_; lean_object* v_traceState_2031_; lean_object* v_env_2032_; lean_object* v_nextMacroScope_2033_; lean_object* v_ngen_2034_; lean_object* v_auxDeclNGen_2035_; lean_object* v_cache_2036_; lean_object* v_recordedDeps_2037_; lean_object* v_messages_2038_; lean_object* v_infoState_2039_; lean_object* v_snapshotTasks_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2059_; 
lean_dec(v_snd_2009_);
lean_dec(v_fst_2008_);
lean_dec_ref(v_msg_1993_);
lean_dec_ref(v_tag_1989_);
lean_dec(v_cls_1987_);
v___x_2030_ = lean_st_ref_take(v___y_1998_);
v_traceState_2031_ = lean_ctor_get(v___x_2030_, 4);
v_env_2032_ = lean_ctor_get(v___x_2030_, 0);
v_nextMacroScope_2033_ = lean_ctor_get(v___x_2030_, 1);
v_ngen_2034_ = lean_ctor_get(v___x_2030_, 2);
v_auxDeclNGen_2035_ = lean_ctor_get(v___x_2030_, 3);
v_cache_2036_ = lean_ctor_get(v___x_2030_, 5);
v_recordedDeps_2037_ = lean_ctor_get(v___x_2030_, 6);
v_messages_2038_ = lean_ctor_get(v___x_2030_, 7);
v_infoState_2039_ = lean_ctor_get(v___x_2030_, 8);
v_snapshotTasks_2040_ = lean_ctor_get(v___x_2030_, 9);
v_isSharedCheck_2059_ = !lean_is_exclusive(v___x_2030_);
if (v_isSharedCheck_2059_ == 0)
{
v___x_2042_ = v___x_2030_;
v_isShared_2043_ = v_isSharedCheck_2059_;
goto v_resetjp_2041_;
}
else
{
lean_inc(v_snapshotTasks_2040_);
lean_inc(v_infoState_2039_);
lean_inc(v_messages_2038_);
lean_inc(v_recordedDeps_2037_);
lean_inc(v_cache_2036_);
lean_inc(v_traceState_2031_);
lean_inc(v_auxDeclNGen_2035_);
lean_inc(v_ngen_2034_);
lean_inc(v_nextMacroScope_2033_);
lean_inc(v_env_2032_);
lean_dec(v___x_2030_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2059_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
uint64_t v_tid_2044_; lean_object* v_traces_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2058_; 
v_tid_2044_ = lean_ctor_get_uint64(v_traceState_2031_, sizeof(void*)*1);
v_traces_2045_ = lean_ctor_get(v_traceState_2031_, 0);
v_isSharedCheck_2058_ = !lean_is_exclusive(v_traceState_2031_);
if (v_isSharedCheck_2058_ == 0)
{
v___x_2047_ = v_traceState_2031_;
v_isShared_2048_ = v_isSharedCheck_2058_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_traces_2045_);
lean_dec(v_traceState_2031_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2058_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
lean_object* v___x_2049_; lean_object* v___x_2051_; 
v___x_2049_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1992_, v_traces_2045_);
lean_dec_ref(v_traces_2045_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 0, v___x_2049_);
v___x_2051_ = v___x_2047_;
goto v_reusejp_2050_;
}
else
{
lean_object* v_reuseFailAlloc_2057_; 
v_reuseFailAlloc_2057_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2057_, 0, v___x_2049_);
lean_ctor_set_uint64(v_reuseFailAlloc_2057_, sizeof(void*)*1, v_tid_2044_);
v___x_2051_ = v_reuseFailAlloc_2057_;
goto v_reusejp_2050_;
}
v_reusejp_2050_:
{
lean_object* v___x_2053_; 
if (v_isShared_2043_ == 0)
{
lean_ctor_set(v___x_2042_, 4, v___x_2051_);
v___x_2053_ = v___x_2042_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v_env_2032_);
lean_ctor_set(v_reuseFailAlloc_2056_, 1, v_nextMacroScope_2033_);
lean_ctor_set(v_reuseFailAlloc_2056_, 2, v_ngen_2034_);
lean_ctor_set(v_reuseFailAlloc_2056_, 3, v_auxDeclNGen_2035_);
lean_ctor_set(v_reuseFailAlloc_2056_, 4, v___x_2051_);
lean_ctor_set(v_reuseFailAlloc_2056_, 5, v_cache_2036_);
lean_ctor_set(v_reuseFailAlloc_2056_, 6, v_recordedDeps_2037_);
lean_ctor_set(v_reuseFailAlloc_2056_, 7, v_messages_2038_);
lean_ctor_set(v_reuseFailAlloc_2056_, 8, v_infoState_2039_);
lean_ctor_set(v_reuseFailAlloc_2056_, 9, v_snapshotTasks_2040_);
v___x_2053_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
lean_object* v___x_2054_; lean_object* v___x_2055_; 
v___x_2054_ = lean_st_ref_put(v___y_1998_, v___x_2053_);
v___x_2055_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_fst_2000_);
return v___x_2055_;
}
}
}
}
}
else
{
goto v___jp_2023_;
}
}
else
{
goto v___jp_2023_;
}
}
v___jp_2060_:
{
double v___x_2062_; double v___x_2063_; double v___x_2064_; uint8_t v___x_2065_; 
v___x_2062_ = lean_unbox_float(v_snd_2009_);
v___x_2063_ = lean_unbox_float(v_fst_2008_);
v___x_2064_ = lean_float_sub(v___x_2062_, v___x_2063_);
v___x_2065_ = lean_float_decLt(v___y_2061_, v___x_2064_);
v___y_2029_ = v___x_2065_;
goto v___jp_2028_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7___boxed(lean_object* v_cls_2076_, lean_object* v_collapsed_2077_, lean_object* v_tag_2078_, lean_object* v_opts_2079_, lean_object* v_clsEnabled_2080_, lean_object* v_oldTraces_2081_, lean_object* v_msg_2082_, lean_object* v_resStartStop_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_){
_start:
{
uint8_t v_collapsed_boxed_2089_; uint8_t v_clsEnabled_boxed_2090_; lean_object* v_res_2091_; 
v_collapsed_boxed_2089_ = lean_unbox(v_collapsed_2077_);
v_clsEnabled_boxed_2090_ = lean_unbox(v_clsEnabled_2080_);
v_res_2091_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_2076_, v_collapsed_boxed_2089_, v_tag_2078_, v_opts_2079_, v_clsEnabled_boxed_2090_, v_oldTraces_2081_, v_msg_2082_, v_resStartStop_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_);
lean_dec(v___y_2087_);
lean_dec_ref(v___y_2086_);
lean_dec(v___y_2085_);
lean_dec_ref(v___y_2084_);
lean_dec_ref(v_opts_2079_);
return v_res_2091_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3(void){
_start:
{
lean_object* v_cls_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; 
v_cls_2097_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_2098_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__3));
v___x_2099_ = l_Lean_Name_append(v___x_2098_, v_cls_2097_);
return v___x_2099_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem(lean_object* v_ctorVal_2100_, lean_object* v_xs_2101_, lean_object* v_eq_2102_, lean_object* v_andEqs_2103_, lean_object* v_a_2104_, lean_object* v_a_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_){
_start:
{
lean_object* v_toConstantVal_2109_; lean_object* v_toCold_2110_; lean_object* v_options_2111_; lean_object* v_name_2112_; lean_object* v_levelParams_2113_; lean_object* v_inheritedTraceOptions_2114_; uint8_t v_hasTrace_2115_; lean_object* v_name_2116_; lean_object* v_cls_2117_; lean_object* v___f_2118_; 
v_toConstantVal_2109_ = lean_ctor_get(v_ctorVal_2100_, 0);
lean_inc_ref(v_toConstantVal_2109_);
lean_dec_ref(v_ctorVal_2100_);
v_toCold_2110_ = lean_ctor_get(v_a_2106_, 0);
v_options_2111_ = lean_ctor_get(v_toCold_2110_, 2);
v_name_2112_ = lean_ctor_get(v_toConstantVal_2109_, 0);
lean_inc(v_name_2112_);
v_levelParams_2113_ = lean_ctor_get(v_toConstantVal_2109_, 1);
lean_inc(v_levelParams_2113_);
lean_dec_ref(v_toConstantVal_2109_);
v_inheritedTraceOptions_2114_ = lean_ctor_get(v_toCold_2110_, 11);
v_hasTrace_2115_ = lean_ctor_get_uint8(v_options_2111_, sizeof(void*)*1);
v_name_2116_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2112_);
v_cls_2117_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
lean_inc(v_name_2116_);
lean_inc_ref(v_xs_2101_);
v___f_2118_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___boxed), 11, 6);
lean_closure_set(v___f_2118_, 0, v_eq_2102_);
lean_closure_set(v___f_2118_, 1, v_andEqs_2103_);
lean_closure_set(v___f_2118_, 2, v_xs_2101_);
lean_closure_set(v___f_2118_, 3, v_name_2116_);
lean_closure_set(v___f_2118_, 4, v_levelParams_2113_);
lean_closure_set(v___f_2118_, 5, v_cls_2117_);
if (v_hasTrace_2115_ == 0)
{
lean_object* v___x_2119_; 
lean_dec(v_name_2116_);
v___x_2119_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_2101_, v___f_2118_, v_a_2104_, v_a_2105_, v_a_2106_, v_a_2107_);
return v___x_2119_;
}
else
{
lean_object* v___f_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; uint8_t v___x_2123_; lean_object* v___y_2125_; lean_object* v___y_2126_; lean_object* v_a_2127_; lean_object* v___y_2140_; lean_object* v___y_2141_; lean_object* v_a_2142_; 
v___f_2120_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___boxed), 7, 1);
lean_closure_set(v___f_2120_, 0, v_name_2116_);
v___x_2121_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0));
v___x_2122_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3);
v___x_2123_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2114_, v_options_2111_, v___x_2122_);
if (v___x_2123_ == 0)
{
lean_object* v___x_2192_; uint8_t v___x_2193_; 
v___x_2192_ = l_Lean_trace_profiler;
v___x_2193_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_2111_, v___x_2192_);
if (v___x_2193_ == 0)
{
lean_object* v___x_2194_; 
lean_dec_ref(v___f_2120_);
v___x_2194_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_2101_, v___f_2118_, v_a_2104_, v_a_2105_, v_a_2106_, v_a_2107_);
return v___x_2194_;
}
else
{
goto v___jp_2151_;
}
}
else
{
goto v___jp_2151_;
}
v___jp_2124_:
{
lean_object* v___x_2128_; double v___x_2129_; double v___x_2130_; double v___x_2131_; double v___x_2132_; double v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; 
v___x_2128_ = lean_io_mono_nanos_now();
v___x_2129_ = lean_float_of_nat(v___y_2125_);
lean_dec(v___y_2125_);
v___x_2130_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2131_ = lean_float_div(v___x_2129_, v___x_2130_);
v___x_2132_ = lean_float_of_nat(v___x_2128_);
lean_dec(v___x_2128_);
v___x_2133_ = lean_float_div(v___x_2132_, v___x_2130_);
v___x_2134_ = lean_box_float(v___x_2131_);
v___x_2135_ = lean_box_float(v___x_2133_);
v___x_2136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2136_, 0, v___x_2134_);
lean_ctor_set(v___x_2136_, 1, v___x_2135_);
v___x_2137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2137_, 0, v_a_2127_);
lean_ctor_set(v___x_2137_, 1, v___x_2136_);
v___x_2138_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_2117_, v_hasTrace_2115_, v___x_2121_, v_options_2111_, v___x_2123_, v___y_2126_, v___f_2120_, v___x_2137_, v_a_2104_, v_a_2105_, v_a_2106_, v_a_2107_);
return v___x_2138_;
}
v___jp_2139_:
{
lean_object* v___x_2143_; double v___x_2144_; double v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; 
v___x_2143_ = lean_io_get_num_heartbeats();
v___x_2144_ = lean_float_of_nat(v___y_2141_);
lean_dec(v___y_2141_);
v___x_2145_ = lean_float_of_nat(v___x_2143_);
lean_dec(v___x_2143_);
v___x_2146_ = lean_box_float(v___x_2144_);
v___x_2147_ = lean_box_float(v___x_2145_);
v___x_2148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2148_, 0, v___x_2146_);
lean_ctor_set(v___x_2148_, 1, v___x_2147_);
v___x_2149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2149_, 0, v_a_2142_);
lean_ctor_set(v___x_2149_, 1, v___x_2148_);
v___x_2150_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_2117_, v_hasTrace_2115_, v___x_2121_, v_options_2111_, v___x_2123_, v___y_2140_, v___f_2120_, v___x_2149_, v_a_2104_, v_a_2105_, v_a_2106_, v_a_2107_);
return v___x_2150_;
}
v___jp_2151_:
{
lean_object* v___x_2152_; lean_object* v_a_2153_; lean_object* v___x_2154_; uint8_t v___x_2155_; 
v___x_2152_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v_a_2107_);
v_a_2153_ = lean_ctor_get(v___x_2152_, 0);
lean_inc(v_a_2153_);
lean_dec_ref(v___x_2152_);
v___x_2154_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2155_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_2111_, v___x_2154_);
if (v___x_2155_ == 0)
{
lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2156_ = lean_io_mono_nanos_now();
v___x_2157_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_2101_, v___f_2118_, v_a_2104_, v_a_2105_, v_a_2106_, v_a_2107_);
if (lean_ptr_tag(v___x_2157_) == 0)
{
lean_object* v_a_2158_; lean_object* v___x_2160_; uint8_t v_isShared_2161_; uint8_t v_isSharedCheck_2165_; 
v_a_2158_ = lean_ctor_get(v___x_2157_, 0);
v_isSharedCheck_2165_ = !lean_is_exclusive(v___x_2157_);
if (v_isSharedCheck_2165_ == 0)
{
v___x_2160_ = v___x_2157_;
v_isShared_2161_ = v_isSharedCheck_2165_;
goto v_resetjp_2159_;
}
else
{
lean_inc(v_a_2158_);
lean_dec(v___x_2157_);
v___x_2160_ = lean_box(0);
v_isShared_2161_ = v_isSharedCheck_2165_;
goto v_resetjp_2159_;
}
v_resetjp_2159_:
{
lean_object* v___x_2163_; 
if (v_isShared_2161_ == 0)
{
lean_ctor_set_tag(v___x_2160_, 1);
v___x_2163_ = v___x_2160_;
goto v_reusejp_2162_;
}
else
{
lean_object* v_reuseFailAlloc_2164_; 
v_reuseFailAlloc_2164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2164_, 0, v_a_2158_);
v___x_2163_ = v_reuseFailAlloc_2164_;
goto v_reusejp_2162_;
}
v_reusejp_2162_:
{
v___y_2125_ = v___x_2156_;
v___y_2126_ = v_a_2153_;
v_a_2127_ = v___x_2163_;
goto v___jp_2124_;
}
}
}
else
{
lean_object* v_a_2166_; lean_object* v___x_2168_; uint8_t v_isShared_2169_; uint8_t v_isSharedCheck_2173_; 
v_a_2166_ = lean_ctor_get(v___x_2157_, 0);
v_isSharedCheck_2173_ = !lean_is_exclusive(v___x_2157_);
if (v_isSharedCheck_2173_ == 0)
{
v___x_2168_ = v___x_2157_;
v_isShared_2169_ = v_isSharedCheck_2173_;
goto v_resetjp_2167_;
}
else
{
lean_inc(v_a_2166_);
lean_dec(v___x_2157_);
v___x_2168_ = lean_box(0);
v_isShared_2169_ = v_isSharedCheck_2173_;
goto v_resetjp_2167_;
}
v_resetjp_2167_:
{
lean_object* v___x_2171_; 
if (v_isShared_2169_ == 0)
{
lean_ctor_set_tag(v___x_2168_, 0);
v___x_2171_ = v___x_2168_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2172_; 
v_reuseFailAlloc_2172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2172_, 0, v_a_2166_);
v___x_2171_ = v_reuseFailAlloc_2172_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
v___y_2125_ = v___x_2156_;
v___y_2126_ = v_a_2153_;
v_a_2127_ = v___x_2171_;
goto v___jp_2124_;
}
}
}
}
else
{
lean_object* v___x_2174_; lean_object* v___x_2175_; 
v___x_2174_ = lean_io_get_num_heartbeats();
v___x_2175_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_xs_2101_, v___f_2118_, v_a_2104_, v_a_2105_, v_a_2106_, v_a_2107_);
if (lean_ptr_tag(v___x_2175_) == 0)
{
lean_object* v_a_2176_; lean_object* v___x_2178_; uint8_t v_isShared_2179_; uint8_t v_isSharedCheck_2183_; 
v_a_2176_ = lean_ctor_get(v___x_2175_, 0);
v_isSharedCheck_2183_ = !lean_is_exclusive(v___x_2175_);
if (v_isSharedCheck_2183_ == 0)
{
v___x_2178_ = v___x_2175_;
v_isShared_2179_ = v_isSharedCheck_2183_;
goto v_resetjp_2177_;
}
else
{
lean_inc(v_a_2176_);
lean_dec(v___x_2175_);
v___x_2178_ = lean_box(0);
v_isShared_2179_ = v_isSharedCheck_2183_;
goto v_resetjp_2177_;
}
v_resetjp_2177_:
{
lean_object* v___x_2181_; 
if (v_isShared_2179_ == 0)
{
lean_ctor_set_tag(v___x_2178_, 1);
v___x_2181_ = v___x_2178_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2182_; 
v_reuseFailAlloc_2182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2182_, 0, v_a_2176_);
v___x_2181_ = v_reuseFailAlloc_2182_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
v___y_2140_ = v_a_2153_;
v___y_2141_ = v___x_2174_;
v_a_2142_ = v___x_2181_;
goto v___jp_2139_;
}
}
}
else
{
lean_object* v_a_2184_; lean_object* v___x_2186_; uint8_t v_isShared_2187_; uint8_t v_isSharedCheck_2191_; 
v_a_2184_ = lean_ctor_get(v___x_2175_, 0);
v_isSharedCheck_2191_ = !lean_is_exclusive(v___x_2175_);
if (v_isSharedCheck_2191_ == 0)
{
v___x_2186_ = v___x_2175_;
v_isShared_2187_ = v_isSharedCheck_2191_;
goto v_resetjp_2185_;
}
else
{
lean_inc(v_a_2184_);
lean_dec(v___x_2175_);
v___x_2186_ = lean_box(0);
v_isShared_2187_ = v_isSharedCheck_2191_;
goto v_resetjp_2185_;
}
v_resetjp_2185_:
{
lean_object* v___x_2189_; 
if (v_isShared_2187_ == 0)
{
lean_ctor_set_tag(v___x_2186_, 0);
v___x_2189_ = v___x_2186_;
goto v_reusejp_2188_;
}
else
{
lean_object* v_reuseFailAlloc_2190_; 
v_reuseFailAlloc_2190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2190_, 0, v_a_2184_);
v___x_2189_ = v_reuseFailAlloc_2190_;
goto v_reusejp_2188_;
}
v_reusejp_2188_:
{
v___y_2140_ = v_a_2153_;
v___y_2141_ = v___x_2174_;
v_a_2142_ = v___x_2189_;
goto v___jp_2139_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___boxed(lean_object* v_ctorVal_2195_, lean_object* v_xs_2196_, lean_object* v_eq_2197_, lean_object* v_andEqs_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_){
_start:
{
lean_object* v_res_2204_; 
v_res_2204_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem(v_ctorVal_2195_, v_xs_2196_, v_eq_2197_, v_andEqs_2198_, v_a_2199_, v_a_2200_, v_a_2201_, v_a_2202_);
lean_dec(v_a_2202_);
lean_dec_ref(v_a_2201_);
lean_dec(v_a_2200_);
lean_dec_ref(v_a_2199_);
return v_res_2204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2(lean_object* v_00_u03b1_2205_, lean_object* v_name_2206_, uint8_t v_bi_2207_, lean_object* v_type_2208_, lean_object* v_k_2209_, uint8_t v_kind_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
lean_object* v___x_2216_; 
v___x_2216_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___redArg(v_name_2206_, v_bi_2207_, v_type_2208_, v_k_2209_, v_kind_2210_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___boxed(lean_object* v_00_u03b1_2217_, lean_object* v_name_2218_, lean_object* v_bi_2219_, lean_object* v_type_2220_, lean_object* v_k_2221_, lean_object* v_kind_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_){
_start:
{
uint8_t v_bi_boxed_2228_; uint8_t v_kind_boxed_2229_; lean_object* v_res_2230_; 
v_bi_boxed_2228_ = lean_unbox(v_bi_2219_);
v_kind_boxed_2229_ = lean_unbox(v_kind_2222_);
v_res_2230_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2(v_00_u03b1_2217_, v_name_2218_, v_bi_boxed_2228_, v_type_2220_, v_k_2221_, v_kind_boxed_2229_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_);
lean_dec(v___y_2226_);
lean_dec_ref(v___y_2225_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
return v_res_2230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2(lean_object* v_00_u03b1_2231_, lean_object* v_name_2232_, lean_object* v_type_2233_, lean_object* v_k_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_){
_start:
{
lean_object* v___x_2240_; 
v___x_2240_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v_name_2232_, v_type_2233_, v_k_2234_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_);
return v___x_2240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___boxed(lean_object* v_00_u03b1_2241_, lean_object* v_name_2242_, lean_object* v_type_2243_, lean_object* v_k_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_){
_start:
{
lean_object* v_res_2250_; 
v_res_2250_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2(v_00_u03b1_2241_, v_name_2242_, v_type_2243_, v_k_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
lean_dec(v___y_2246_);
lean_dec_ref(v___y_2245_);
return v_res_2250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6(lean_object* v_00_u03b1_2251_, lean_object* v_bs_2252_, lean_object* v_k_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_){
_start:
{
lean_object* v___x_2259_; 
v___x_2259_ = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___redArg(v_bs_2252_, v_k_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_);
return v___x_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6___boxed(lean_object* v_00_u03b1_2260_, lean_object* v_bs_2261_, lean_object* v_k_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_){
_start:
{
lean_object* v_res_2268_; 
v_res_2268_ = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4_spec__6(v_00_u03b1_2260_, v_bs_2261_, v_k_2262_, v___y_2263_, v___y_2264_, v___y_2265_, v___y_2266_);
lean_dec(v___y_2266_);
lean_dec_ref(v___y_2265_);
lean_dec(v___y_2264_);
lean_dec_ref(v___y_2263_);
lean_dec_ref(v_bs_2261_);
return v_res_2268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4(lean_object* v_00_u03b1_2269_, lean_object* v_bs_2270_, lean_object* v_k_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_){
_start:
{
lean_object* v___x_2277_; 
v___x_2277_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_bs_2270_, v_k_2271_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_);
return v___x_2277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___boxed(lean_object* v_00_u03b1_2278_, lean_object* v_bs_2279_, lean_object* v_k_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_){
_start:
{
lean_object* v_res_2286_; 
v_res_2286_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4(v_00_u03b1_2278_, v_bs_2279_, v_k_2280_, v___y_2281_, v___y_2282_, v___y_2283_, v___y_2284_);
lean_dec(v___y_2284_);
lean_dec_ref(v___y_2283_);
lean_dec(v___y_2282_);
lean_dec_ref(v___y_2281_);
return v_res_2286_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11(lean_object* v_00_u03b1_2287_, lean_object* v_x_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_){
_start:
{
lean_object* v___x_2294_; 
v___x_2294_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___redArg(v_x_2288_);
return v___x_2294_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11___boxed(lean_object* v_00_u03b1_2295_, lean_object* v_x_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_){
_start:
{
lean_object* v_res_2302_; 
v_res_2302_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7_spec__11(v_00_u03b1_2295_, v_x_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_);
lean_dec(v___y_2300_);
lean_dec_ref(v___y_2299_);
lean_dec(v___y_2298_);
lean_dec_ref(v___y_2297_);
return v_res_2302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(lean_object* v_range_2303_, lean_object* v_b_2304_, lean_object* v_i_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_){
_start:
{
lean_object* v_stop_2311_; lean_object* v_step_2312_; uint8_t v___x_2313_; 
v_stop_2311_ = lean_ctor_get(v_range_2303_, 1);
v_step_2312_ = lean_ctor_get(v_range_2303_, 2);
v___x_2313_ = lean_nat_dec_lt(v_i_2305_, v_stop_2311_);
if (v___x_2313_ == 0)
{
lean_object* v___x_2314_; 
lean_dec(v_i_2305_);
v___x_2314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2314_, 0, v_b_2304_);
return v___x_2314_;
}
else
{
lean_object* v_fst_2315_; lean_object* v_snd_2316_; lean_object* v___x_2318_; uint8_t v_isShared_2319_; uint8_t v_isSharedCheck_2340_; 
v_fst_2315_ = lean_ctor_get(v_b_2304_, 0);
v_snd_2316_ = lean_ctor_get(v_b_2304_, 1);
v_isSharedCheck_2340_ = !lean_is_exclusive(v_b_2304_);
if (v_isSharedCheck_2340_ == 0)
{
v___x_2318_ = v_b_2304_;
v_isShared_2319_ = v_isSharedCheck_2340_;
goto v_resetjp_2317_;
}
else
{
lean_inc(v_snd_2316_);
lean_inc(v_fst_2315_);
lean_dec(v_b_2304_);
v___x_2318_ = lean_box(0);
v_isShared_2319_ = v_isSharedCheck_2340_;
goto v_resetjp_2317_;
}
v_resetjp_2317_:
{
lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; 
v___x_2320_ = lean_unsigned_to_nat(0u);
v___x_2321_ = lean_unsigned_to_nat(1u);
v___x_2322_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__1));
lean_inc(v_snd_2316_);
v___x_2323_ = l_Lean_mkProj(v___x_2322_, v___x_2320_, v_snd_2316_);
v___x_2324_ = l_Lean_Meta_mkCongr(v_fst_2315_, v___x_2323_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
if (lean_ptr_tag(v___x_2324_) == 0)
{
lean_object* v_a_2325_; lean_object* v___x_2326_; lean_object* v___x_2328_; 
v_a_2325_ = lean_ctor_get(v___x_2324_, 0);
lean_inc(v_a_2325_);
lean_dec_ref_known(v___x_2324_, 1);
v___x_2326_ = l_Lean_mkProj(v___x_2322_, v___x_2321_, v_snd_2316_);
if (v_isShared_2319_ == 0)
{
lean_ctor_set(v___x_2318_, 1, v___x_2326_);
lean_ctor_set(v___x_2318_, 0, v_a_2325_);
v___x_2328_ = v___x_2318_;
goto v_reusejp_2327_;
}
else
{
lean_object* v_reuseFailAlloc_2331_; 
v_reuseFailAlloc_2331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2331_, 0, v_a_2325_);
lean_ctor_set(v_reuseFailAlloc_2331_, 1, v___x_2326_);
v___x_2328_ = v_reuseFailAlloc_2331_;
goto v_reusejp_2327_;
}
v_reusejp_2327_:
{
lean_object* v___x_2329_; 
v___x_2329_ = lean_nat_add(v_i_2305_, v_step_2312_);
lean_dec(v_i_2305_);
v_b_2304_ = v___x_2328_;
v_i_2305_ = v___x_2329_;
goto _start;
}
}
else
{
lean_object* v_a_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2339_; 
lean_del_object(v___x_2318_);
lean_dec(v_snd_2316_);
lean_dec(v_i_2305_);
v_a_2332_ = lean_ctor_get(v___x_2324_, 0);
v_isSharedCheck_2339_ = !lean_is_exclusive(v___x_2324_);
if (v_isSharedCheck_2339_ == 0)
{
v___x_2334_ = v___x_2324_;
v_isShared_2335_ = v_isSharedCheck_2339_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_a_2332_);
lean_dec(v___x_2324_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2339_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v___x_2337_; 
if (v_isShared_2335_ == 0)
{
v___x_2337_ = v___x_2334_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2338_; 
v_reuseFailAlloc_2338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2338_, 0, v_a_2332_);
v___x_2337_ = v_reuseFailAlloc_2338_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
return v___x_2337_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg___boxed(lean_object* v_range_2341_, lean_object* v_b_2342_, lean_object* v_i_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_){
_start:
{
lean_object* v_res_2349_; 
v_res_2349_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(v_range_2341_, v_b_2342_, v_i_2343_, v___y_2344_, v___y_2345_, v___y_2346_, v___y_2347_);
lean_dec(v___y_2347_);
lean_dec_ref(v___y_2346_);
lean_dec(v___y_2345_);
lean_dec_ref(v___y_2344_);
lean_dec_ref(v_range_2341_);
return v_res_2349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0(lean_object* v_ctor_2350_, lean_object* v_numFields_2351_, lean_object* v_h_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_){
_start:
{
lean_object* v___x_2358_; 
v___x_2358_ = l_Lean_Meta_mkEqRefl(v_ctor_2350_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_);
if (lean_ptr_tag(v___x_2358_) == 0)
{
lean_object* v_a_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; 
v_a_2359_ = lean_ctor_get(v___x_2358_, 0);
lean_inc(v_a_2359_);
lean_dec_ref_known(v___x_2358_, 1);
v___x_2360_ = lean_unsigned_to_nat(0u);
v___x_2361_ = lean_unsigned_to_nat(1u);
v___x_2362_ = lean_nat_sub(v_numFields_2351_, v___x_2361_);
v___x_2363_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2363_, 0, v___x_2360_);
lean_ctor_set(v___x_2363_, 1, v___x_2362_);
lean_ctor_set(v___x_2363_, 2, v___x_2361_);
lean_inc_ref(v_h_2352_);
v___x_2364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2364_, 0, v_a_2359_);
lean_ctor_set(v___x_2364_, 1, v_h_2352_);
v___x_2365_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(v___x_2363_, v___x_2364_, v___x_2360_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_);
lean_dec_ref_known(v___x_2363_, 3);
if (lean_ptr_tag(v___x_2365_) == 0)
{
lean_object* v_a_2366_; lean_object* v_fst_2367_; lean_object* v_snd_2368_; lean_object* v___x_2369_; 
v_a_2366_ = lean_ctor_get(v___x_2365_, 0);
lean_inc(v_a_2366_);
lean_dec_ref_known(v___x_2365_, 1);
v_fst_2367_ = lean_ctor_get(v_a_2366_, 0);
lean_inc(v_fst_2367_);
v_snd_2368_ = lean_ctor_get(v_a_2366_, 1);
lean_inc(v_snd_2368_);
lean_dec(v_a_2366_);
v___x_2369_ = l_Lean_Meta_mkCongr(v_fst_2367_, v_snd_2368_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_);
if (lean_ptr_tag(v___x_2369_) == 0)
{
lean_object* v_a_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; uint8_t v___x_2373_; uint8_t v___x_2374_; uint8_t v___x_2375_; lean_object* v___x_2376_; 
v_a_2370_ = lean_ctor_get(v___x_2369_, 0);
lean_inc(v_a_2370_);
lean_dec_ref_known(v___x_2369_, 1);
v___x_2371_ = lean_mk_empty_array_with_capacity(v___x_2361_);
v___x_2372_ = lean_array_push(v___x_2371_, v_h_2352_);
v___x_2373_ = 0;
v___x_2374_ = 1;
v___x_2375_ = 1;
v___x_2376_ = l_Lean_Meta_mkLambdaFVars(v___x_2372_, v_a_2370_, v___x_2373_, v___x_2374_, v___x_2373_, v___x_2374_, v___x_2375_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_);
lean_dec_ref(v___x_2372_);
return v___x_2376_;
}
else
{
lean_dec_ref(v_h_2352_);
return v___x_2369_;
}
}
else
{
lean_object* v_a_2377_; lean_object* v___x_2379_; uint8_t v_isShared_2380_; uint8_t v_isSharedCheck_2384_; 
lean_dec_ref(v_h_2352_);
v_a_2377_ = lean_ctor_get(v___x_2365_, 0);
v_isSharedCheck_2384_ = !lean_is_exclusive(v___x_2365_);
if (v_isSharedCheck_2384_ == 0)
{
v___x_2379_ = v___x_2365_;
v_isShared_2380_ = v_isSharedCheck_2384_;
goto v_resetjp_2378_;
}
else
{
lean_inc(v_a_2377_);
lean_dec(v___x_2365_);
v___x_2379_ = lean_box(0);
v_isShared_2380_ = v_isSharedCheck_2384_;
goto v_resetjp_2378_;
}
v_resetjp_2378_:
{
lean_object* v___x_2382_; 
if (v_isShared_2380_ == 0)
{
v___x_2382_ = v___x_2379_;
goto v_reusejp_2381_;
}
else
{
lean_object* v_reuseFailAlloc_2383_; 
v_reuseFailAlloc_2383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2383_, 0, v_a_2377_);
v___x_2382_ = v_reuseFailAlloc_2383_;
goto v_reusejp_2381_;
}
v_reusejp_2381_:
{
return v___x_2382_;
}
}
}
}
else
{
lean_dec_ref(v_h_2352_);
return v___x_2358_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0___boxed(lean_object* v_ctor_2385_, lean_object* v_numFields_2386_, lean_object* v_h_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_){
_start:
{
lean_object* v_res_2393_; 
v_res_2393_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0(v_ctor_2385_, v_numFields_2386_, v_h_2387_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_);
lean_dec(v___y_2391_);
lean_dec_ref(v___y_2390_);
lean_dec(v___y_2389_);
lean_dec_ref(v___y_2388_);
lean_dec(v_numFields_2386_);
return v_res_2393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(lean_object* v_ctor_2397_, lean_object* v_andEqs_2398_, lean_object* v_numFields_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_){
_start:
{
lean_object* v___f_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; 
v___f_2405_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2405_, 0, v_ctor_2397_);
lean_closure_set(v___f_2405_, 1, v_numFields_2399_);
v___x_2406_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___closed__1));
v___x_2407_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v___x_2406_, v_andEqs_2398_, v___f_2405_, v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_);
return v___x_2407_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr___boxed(lean_object* v_ctor_2408_, lean_object* v_andEqs_2409_, lean_object* v_numFields_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_){
_start:
{
lean_object* v_res_2416_; 
v_res_2416_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2408_, v_andEqs_2409_, v_numFields_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_);
lean_dec(v_a_2414_);
lean_dec_ref(v_a_2413_);
lean_dec(v_a_2412_);
lean_dec_ref(v_a_2411_);
return v_res_2416_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0(lean_object* v_range_2417_, lean_object* v_b_2418_, lean_object* v_i_2419_, lean_object* v_hs_2420_, lean_object* v_hl_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_){
_start:
{
lean_object* v___x_2427_; 
v___x_2427_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___redArg(v_range_2417_, v_b_2418_, v_i_2419_, v___y_2422_, v___y_2423_, v___y_2424_, v___y_2425_);
return v___x_2427_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0___boxed(lean_object* v_range_2428_, lean_object* v_b_2429_, lean_object* v_i_2430_, lean_object* v_hs_2431_, lean_object* v_hl_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_){
_start:
{
lean_object* v_res_2438_; 
v_res_2438_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr_spec__0(v_range_2428_, v_b_2429_, v_i_2430_, v_hs_2431_, v_hl_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_);
lean_dec(v___y_2436_);
lean_dec_ref(v___y_2435_);
lean_dec(v___y_2434_);
lean_dec_ref(v___y_2433_);
lean_dec_ref(v_range_2428_);
return v_res_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(lean_object* v_e_2439_, lean_object* v___y_2440_){
_start:
{
uint8_t v___x_2442_; 
v___x_2442_ = l_Lean_Expr_hasMVar(v_e_2439_);
if (v___x_2442_ == 0)
{
lean_object* v___x_2443_; 
v___x_2443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2443_, 0, v_e_2439_);
return v___x_2443_;
}
else
{
lean_object* v___x_2444_; lean_object* v_mctx_2445_; lean_object* v___x_2446_; lean_object* v_fst_2447_; lean_object* v_snd_2448_; lean_object* v___x_2449_; lean_object* v_cache_2450_; lean_object* v_zetaDeltaFVarIds_2451_; lean_object* v_postponed_2452_; lean_object* v_diag_2453_; lean_object* v___x_2455_; uint8_t v_isShared_2456_; uint8_t v_isSharedCheck_2462_; 
v___x_2444_ = lean_st_ref_get(v___y_2440_);
v_mctx_2445_ = lean_ctor_get(v___x_2444_, 0);
lean_inc_ref(v_mctx_2445_);
lean_dec(v___x_2444_);
v___x_2446_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2439_, v_mctx_2445_);
v_fst_2447_ = lean_ctor_get(v___x_2446_, 0);
lean_inc(v_fst_2447_);
v_snd_2448_ = lean_ctor_get(v___x_2446_, 1);
lean_inc(v_snd_2448_);
lean_dec_ref(v___x_2446_);
v___x_2449_ = lean_st_ref_take(v___y_2440_);
v_cache_2450_ = lean_ctor_get(v___x_2449_, 1);
v_zetaDeltaFVarIds_2451_ = lean_ctor_get(v___x_2449_, 2);
v_postponed_2452_ = lean_ctor_get(v___x_2449_, 3);
v_diag_2453_ = lean_ctor_get(v___x_2449_, 4);
v_isSharedCheck_2462_ = !lean_is_exclusive(v___x_2449_);
if (v_isSharedCheck_2462_ == 0)
{
lean_object* v_unused_2463_; 
v_unused_2463_ = lean_ctor_get(v___x_2449_, 0);
lean_dec(v_unused_2463_);
v___x_2455_ = v___x_2449_;
v_isShared_2456_ = v_isSharedCheck_2462_;
goto v_resetjp_2454_;
}
else
{
lean_inc(v_diag_2453_);
lean_inc(v_postponed_2452_);
lean_inc(v_zetaDeltaFVarIds_2451_);
lean_inc(v_cache_2450_);
lean_dec(v___x_2449_);
v___x_2455_ = lean_box(0);
v_isShared_2456_ = v_isSharedCheck_2462_;
goto v_resetjp_2454_;
}
v_resetjp_2454_:
{
lean_object* v___x_2458_; 
if (v_isShared_2456_ == 0)
{
lean_ctor_set(v___x_2455_, 0, v_snd_2448_);
v___x_2458_ = v___x_2455_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2461_; 
v_reuseFailAlloc_2461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2461_, 0, v_snd_2448_);
lean_ctor_set(v_reuseFailAlloc_2461_, 1, v_cache_2450_);
lean_ctor_set(v_reuseFailAlloc_2461_, 2, v_zetaDeltaFVarIds_2451_);
lean_ctor_set(v_reuseFailAlloc_2461_, 3, v_postponed_2452_);
lean_ctor_set(v_reuseFailAlloc_2461_, 4, v_diag_2453_);
v___x_2458_ = v_reuseFailAlloc_2461_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
lean_object* v___x_2459_; lean_object* v___x_2460_; 
v___x_2459_ = lean_st_ref_put(v___y_2440_, v___x_2458_);
v___x_2460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2460_, 0, v_fst_2447_);
return v___x_2460_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg___boxed(lean_object* v_e_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_){
_start:
{
lean_object* v_res_2467_; 
v_res_2467_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v_e_2464_, v___y_2465_);
lean_dec(v___y_2465_);
return v_res_2467_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1(lean_object* v_e_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_){
_start:
{
lean_object* v___x_2474_; 
v___x_2474_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v_e_2468_, v___y_2470_);
return v___x_2474_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___boxed(lean_object* v_e_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_){
_start:
{
lean_object* v_res_2481_; 
v_res_2481_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1(v_e_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
lean_dec(v___y_2479_);
lean_dec_ref(v___y_2478_);
lean_dec(v___y_2477_);
lean_dec_ref(v___y_2476_);
return v_res_2481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0(uint8_t v___x_2482_, lean_object* v_____r_2483_, lean_object* v_goal_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_){
_start:
{
lean_object* v___x_2490_; 
v___x_2490_ = l_Lean_Meta_introSubstEq(v_goal_2484_, v___x_2482_, v___y_2485_, v___y_2486_, v___y_2487_, v___y_2488_);
if (lean_ptr_tag(v___x_2490_) == 0)
{
lean_object* v_a_2491_; lean_object* v___x_2493_; uint8_t v_isShared_2494_; uint8_t v_isSharedCheck_2500_; 
v_a_2491_ = lean_ctor_get(v___x_2490_, 0);
v_isSharedCheck_2500_ = !lean_is_exclusive(v___x_2490_);
if (v_isSharedCheck_2500_ == 0)
{
v___x_2493_ = v___x_2490_;
v_isShared_2494_ = v_isSharedCheck_2500_;
goto v_resetjp_2492_;
}
else
{
lean_inc(v_a_2491_);
lean_dec(v___x_2490_);
v___x_2493_ = lean_box(0);
v_isShared_2494_ = v_isSharedCheck_2500_;
goto v_resetjp_2492_;
}
v_resetjp_2492_:
{
lean_object* v_snd_2495_; lean_object* v___x_2496_; lean_object* v___x_2498_; 
v_snd_2495_ = lean_ctor_get(v_a_2491_, 1);
lean_inc(v_snd_2495_);
lean_dec(v_a_2491_);
v___x_2496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2496_, 0, v_snd_2495_);
if (v_isShared_2494_ == 0)
{
lean_ctor_set(v___x_2493_, 0, v___x_2496_);
v___x_2498_ = v___x_2493_;
goto v_reusejp_2497_;
}
else
{
lean_object* v_reuseFailAlloc_2499_; 
v_reuseFailAlloc_2499_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2499_, 0, v___x_2496_);
v___x_2498_ = v_reuseFailAlloc_2499_;
goto v_reusejp_2497_;
}
v_reusejp_2497_:
{
return v___x_2498_;
}
}
}
else
{
lean_object* v_a_2501_; lean_object* v___x_2503_; uint8_t v_isShared_2504_; uint8_t v_isSharedCheck_2508_; 
v_a_2501_ = lean_ctor_get(v___x_2490_, 0);
v_isSharedCheck_2508_ = !lean_is_exclusive(v___x_2490_);
if (v_isSharedCheck_2508_ == 0)
{
v___x_2503_ = v___x_2490_;
v_isShared_2504_ = v_isSharedCheck_2508_;
goto v_resetjp_2502_;
}
else
{
lean_inc(v_a_2501_);
lean_dec(v___x_2490_);
v___x_2503_ = lean_box(0);
v_isShared_2504_ = v_isSharedCheck_2508_;
goto v_resetjp_2502_;
}
v_resetjp_2502_:
{
lean_object* v___x_2506_; 
if (v_isShared_2504_ == 0)
{
v___x_2506_ = v___x_2503_;
goto v_reusejp_2505_;
}
else
{
lean_object* v_reuseFailAlloc_2507_; 
v_reuseFailAlloc_2507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2507_, 0, v_a_2501_);
v___x_2506_ = v_reuseFailAlloc_2507_;
goto v_reusejp_2505_;
}
v_reusejp_2505_:
{
return v___x_2506_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0___boxed(lean_object* v___x_2509_, lean_object* v_____r_2510_, lean_object* v_goal_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_){
_start:
{
uint8_t v___x_3621__boxed_2517_; lean_object* v_res_2518_; 
v___x_3621__boxed_2517_ = lean_unbox(v___x_2509_);
v_res_2518_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0(v___x_3621__boxed_2517_, v_____r_2510_, v_goal_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_);
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec(v___y_2513_);
lean_dec_ref(v___y_2512_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(lean_object* v_ctorName_2519_, lean_object* v___f_2520_, lean_object* v_a_2521_, lean_object* v_x_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_, lean_object* v___y_2525_, lean_object* v___y_2526_){
_start:
{
lean_object* v___x_2528_; lean_object* v___x_2529_; 
v___x_2528_ = l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(v_ctorName_2519_);
v___x_2529_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_2528_, v___y_2523_, v___y_2524_, v___y_2525_, v___y_2526_);
if (lean_ptr_tag(v___x_2529_) == 0)
{
lean_object* v_a_2530_; lean_object* v___x_2531_; 
v_a_2530_ = lean_ctor_get(v___x_2529_, 0);
lean_inc(v_a_2530_);
lean_dec_ref_known(v___x_2529_, 1);
lean_inc(v___y_2526_);
lean_inc_ref(v___y_2525_);
lean_inc(v___y_2524_);
lean_inc_ref(v___y_2523_);
v___x_2531_ = lean_apply_7(v___f_2520_, v_a_2530_, v_a_2521_, v___y_2523_, v___y_2524_, v___y_2525_, v___y_2526_, lean_box(0));
return v___x_2531_;
}
else
{
lean_object* v_a_2532_; lean_object* v___x_2534_; uint8_t v_isShared_2535_; uint8_t v_isSharedCheck_2539_; 
lean_dec(v_a_2521_);
lean_dec_ref(v___f_2520_);
v_a_2532_ = lean_ctor_get(v___x_2529_, 0);
v_isSharedCheck_2539_ = !lean_is_exclusive(v___x_2529_);
if (v_isSharedCheck_2539_ == 0)
{
v___x_2534_ = v___x_2529_;
v_isShared_2535_ = v_isSharedCheck_2539_;
goto v_resetjp_2533_;
}
else
{
lean_inc(v_a_2532_);
lean_dec(v___x_2529_);
v___x_2534_ = lean_box(0);
v_isShared_2535_ = v_isSharedCheck_2539_;
goto v_resetjp_2533_;
}
v_resetjp_2533_:
{
lean_object* v___x_2537_; 
if (v_isShared_2535_ == 0)
{
v___x_2537_ = v___x_2534_;
goto v_reusejp_2536_;
}
else
{
lean_object* v_reuseFailAlloc_2538_; 
v_reuseFailAlloc_2538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2538_, 0, v_a_2532_);
v___x_2537_ = v_reuseFailAlloc_2538_;
goto v_reusejp_2536_;
}
v_reusejp_2536_:
{
return v___x_2537_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2___boxed(lean_object* v_ctorName_2540_, lean_object* v___f_2541_, lean_object* v_a_2542_, lean_object* v_x_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_){
_start:
{
lean_object* v_res_2549_; 
v_res_2549_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(v_ctorName_2540_, v___f_2541_, v_a_2542_, v_x_2543_, v___y_2544_, v___y_2545_, v___y_2546_, v___y_2547_);
lean_dec(v___y_2547_);
lean_dec_ref(v___y_2546_);
lean_dec(v___y_2545_);
lean_dec_ref(v___y_2544_);
lean_dec(v_x_2543_);
return v_res_2549_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(lean_object* v___f_2550_, lean_object* v_a_2551_, lean_object* v_x_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_){
_start:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; 
v___x_2558_ = lean_box(0);
lean_inc(v___y_2556_);
lean_inc_ref(v___y_2555_);
lean_inc(v___y_2554_);
lean_inc_ref(v___y_2553_);
v___x_2559_ = lean_apply_7(v___f_2550_, v___x_2558_, v_a_2551_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_, lean_box(0));
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1___boxed(lean_object* v___f_2560_, lean_object* v_a_2561_, lean_object* v_x_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_){
_start:
{
lean_object* v_res_2568_; 
v_res_2568_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2560_, v_a_2561_, v_x_2562_, v___y_2563_, v___y_2564_, v___y_2565_, v___y_2566_);
lean_dec(v___y_2566_);
lean_dec_ref(v___y_2565_);
lean_dec(v___y_2564_);
lean_dec_ref(v___y_2563_);
return v_res_2568_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; 
v___x_2574_ = lean_box(0);
v___x_2575_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__2));
v___x_2576_ = l_Lean_mkConst(v___x_2575_, v___x_2574_);
return v___x_2576_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(lean_object* v_ctorName_2577_, lean_object* v_a_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_, lean_object* v___y_2582_){
_start:
{
lean_object* v___y_2585_; uint8_t v___x_2605_; lean_object* v___x_2606_; 
v___x_2605_ = 1;
lean_inc(v_a_2578_);
v___x_2606_ = l_Lean_MVarId_getType(v_a_2578_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_);
if (lean_ptr_tag(v___x_2606_) == 0)
{
lean_object* v_a_2607_; lean_object* v___x_2609_; uint8_t v_isShared_2610_; uint8_t v_isSharedCheck_2666_; 
v_a_2607_ = lean_ctor_get(v___x_2606_, 0);
v_isSharedCheck_2666_ = !lean_is_exclusive(v___x_2606_);
if (v_isSharedCheck_2666_ == 0)
{
v___x_2609_ = v___x_2606_;
v_isShared_2610_ = v_isSharedCheck_2666_;
goto v_resetjp_2608_;
}
else
{
lean_inc(v_a_2607_);
lean_dec(v___x_2606_);
v___x_2609_ = lean_box(0);
v_isShared_2610_ = v_isSharedCheck_2666_;
goto v_resetjp_2608_;
}
v_resetjp_2608_:
{
if (lean_obj_tag(v_a_2607_) == 7)
{
lean_object* v_binderType_2611_; lean_object* v_body_2612_; uint8_t v___x_2613_; 
v_binderType_2611_ = lean_ctor_get(v_a_2607_, 1);
lean_inc_ref(v_binderType_2611_);
v_body_2612_ = lean_ctor_get(v_a_2607_, 2);
lean_inc_ref(v_body_2612_);
lean_dec_ref_known(v_a_2607_, 3);
v___x_2613_ = l_Lean_Expr_hasLooseBVars(v_body_2612_);
if (v___x_2613_ == 0)
{
lean_object* v___x_2614_; lean_object* v___f_2615_; lean_object* v___x_2616_; 
lean_del_object(v___x_2609_);
v___x_2614_ = lean_box(v___x_2613_);
v___f_2615_ = lean_alloc_closure((void*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2615_, 0, v___x_2614_);
v___x_2616_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_binderType_2611_, v___y_2580_);
if (lean_ptr_tag(v___x_2616_) == 0)
{
lean_object* v_a_2617_; lean_object* v___x_2618_; uint8_t v___x_2619_; 
v_a_2617_ = lean_ctor_get(v___x_2616_, 0);
lean_inc(v_a_2617_);
lean_dec_ref_known(v___x_2616_, 1);
v___x_2618_ = l_Lean_Expr_cleanupAnnotations(v_a_2617_);
lean_dec(v_a_2617_);
v___x_2619_ = l_Lean_Expr_isApp(v___x_2618_);
if (v___x_2619_ == 0)
{
lean_object* v___x_2620_; lean_object* v___x_2621_; 
lean_dec_ref(v___x_2618_);
lean_dec_ref(v_body_2612_);
v___x_2620_ = lean_box(0);
v___x_2621_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2615_, v_a_2578_, v___x_2620_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_);
v___y_2585_ = v___x_2621_;
goto v___jp_2584_;
}
else
{
lean_object* v___x_2622_; uint8_t v___x_2623_; 
v___x_2622_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2618_);
v___x_2623_ = l_Lean_Expr_isApp(v___x_2622_);
if (v___x_2623_ == 0)
{
lean_object* v___x_2624_; lean_object* v___x_2625_; 
lean_dec_ref(v___x_2622_);
lean_dec_ref(v___x_2618_);
lean_dec_ref(v_body_2612_);
v___x_2624_ = lean_box(0);
v___x_2625_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2615_, v_a_2578_, v___x_2624_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_);
v___y_2585_ = v___x_2625_;
goto v___jp_2584_;
}
else
{
lean_object* v___x_2626_; lean_object* v___x_2627_; uint8_t v___x_2628_; 
v___x_2626_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2622_);
v___x_2627_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f_spec__0___redArg___closed__1));
v___x_2628_ = l_Lean_Expr_isConstOf(v___x_2626_, v___x_2627_);
lean_dec_ref(v___x_2626_);
if (v___x_2628_ == 0)
{
lean_object* v___x_2629_; lean_object* v___x_2630_; 
lean_dec_ref(v___x_2622_);
lean_dec_ref(v___x_2618_);
lean_dec_ref(v_body_2612_);
v___x_2629_ = lean_box(0);
v___x_2630_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__1(v___f_2615_, v_a_2578_, v___x_2629_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_);
v___y_2585_ = v___x_2630_;
goto v___jp_2584_;
}
else
{
lean_object* v_arg_2631_; lean_object* v_arg_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; 
v_arg_2631_ = lean_ctor_get(v___x_2618_, 1);
lean_inc_ref(v_arg_2631_);
lean_dec_ref(v___x_2618_);
v_arg_2632_ = lean_ctor_get(v___x_2622_, 1);
lean_inc_ref(v_arg_2632_);
lean_dec_ref(v___x_2622_);
v___x_2633_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___closed__3);
v___x_2634_ = l_Lean_mkApp3(v___x_2633_, v_arg_2632_, v_arg_2631_, v_body_2612_);
v___x_2635_ = lean_unsigned_to_nat(1u);
lean_inc(v_a_2578_);
v___x_2636_ = l_Lean_MVarId_applyN(v_a_2578_, v___x_2634_, v___x_2635_, v___x_2605_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_);
if (lean_ptr_tag(v___x_2636_) == 0)
{
lean_object* v_a_2637_; 
v_a_2637_ = lean_ctor_get(v___x_2636_, 0);
lean_inc(v_a_2637_);
lean_dec_ref_known(v___x_2636_, 1);
if (lean_obj_tag(v_a_2637_) == 1)
{
lean_object* v_tail_2638_; 
v_tail_2638_ = lean_ctor_get(v_a_2637_, 1);
if (lean_obj_tag(v_tail_2638_) == 0)
{
lean_object* v_head_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; 
lean_dec_ref(v___f_2615_);
lean_dec(v_a_2578_);
v_head_2639_ = lean_ctor_get(v_a_2637_, 0);
lean_inc(v_head_2639_);
lean_dec_ref_known(v_a_2637_, 2);
v___x_2640_ = lean_box(0);
v___x_2641_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__0(v___x_2613_, v___x_2640_, v_head_2639_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_);
v___y_2585_ = v___x_2641_;
goto v___jp_2584_;
}
else
{
lean_object* v___x_2642_; 
lean_inc(v_ctorName_2577_);
v___x_2642_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(v_ctorName_2577_, v___f_2615_, v_a_2578_, v_a_2637_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_);
lean_dec_ref_known(v_a_2637_, 2);
v___y_2585_ = v___x_2642_;
goto v___jp_2584_;
}
}
else
{
lean_object* v___x_2643_; 
lean_inc(v_ctorName_2577_);
v___x_2643_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___lam__2(v_ctorName_2577_, v___f_2615_, v_a_2578_, v_a_2637_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_);
lean_dec(v_a_2637_);
v___y_2585_ = v___x_2643_;
goto v___jp_2584_;
}
}
else
{
lean_object* v_a_2644_; lean_object* v___x_2646_; uint8_t v_isShared_2647_; uint8_t v_isSharedCheck_2651_; 
lean_dec_ref(v___f_2615_);
lean_dec(v_a_2578_);
lean_dec(v_ctorName_2577_);
v_a_2644_ = lean_ctor_get(v___x_2636_, 0);
v_isSharedCheck_2651_ = !lean_is_exclusive(v___x_2636_);
if (v_isSharedCheck_2651_ == 0)
{
v___x_2646_ = v___x_2636_;
v_isShared_2647_ = v_isSharedCheck_2651_;
goto v_resetjp_2645_;
}
else
{
lean_inc(v_a_2644_);
lean_dec(v___x_2636_);
v___x_2646_ = lean_box(0);
v_isShared_2647_ = v_isSharedCheck_2651_;
goto v_resetjp_2645_;
}
v_resetjp_2645_:
{
lean_object* v___x_2649_; 
if (v_isShared_2647_ == 0)
{
v___x_2649_ = v___x_2646_;
goto v_reusejp_2648_;
}
else
{
lean_object* v_reuseFailAlloc_2650_; 
v_reuseFailAlloc_2650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2650_, 0, v_a_2644_);
v___x_2649_ = v_reuseFailAlloc_2650_;
goto v_reusejp_2648_;
}
v_reusejp_2648_:
{
return v___x_2649_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2652_; lean_object* v___x_2654_; uint8_t v_isShared_2655_; uint8_t v_isSharedCheck_2659_; 
lean_dec_ref(v___f_2615_);
lean_dec_ref(v_body_2612_);
lean_dec(v_a_2578_);
lean_dec(v_ctorName_2577_);
v_a_2652_ = lean_ctor_get(v___x_2616_, 0);
v_isSharedCheck_2659_ = !lean_is_exclusive(v___x_2616_);
if (v_isSharedCheck_2659_ == 0)
{
v___x_2654_ = v___x_2616_;
v_isShared_2655_ = v_isSharedCheck_2659_;
goto v_resetjp_2653_;
}
else
{
lean_inc(v_a_2652_);
lean_dec(v___x_2616_);
v___x_2654_ = lean_box(0);
v_isShared_2655_ = v_isSharedCheck_2659_;
goto v_resetjp_2653_;
}
v_resetjp_2653_:
{
lean_object* v___x_2657_; 
if (v_isShared_2655_ == 0)
{
v___x_2657_ = v___x_2654_;
goto v_reusejp_2656_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v_a_2652_);
v___x_2657_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2656_;
}
v_reusejp_2656_:
{
return v___x_2657_;
}
}
}
}
else
{
lean_object* v___x_2661_; 
lean_dec_ref(v_body_2612_);
lean_dec_ref(v_binderType_2611_);
lean_dec(v_ctorName_2577_);
if (v_isShared_2610_ == 0)
{
lean_ctor_set(v___x_2609_, 0, v_a_2578_);
v___x_2661_ = v___x_2609_;
goto v_reusejp_2660_;
}
else
{
lean_object* v_reuseFailAlloc_2662_; 
v_reuseFailAlloc_2662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2662_, 0, v_a_2578_);
v___x_2661_ = v_reuseFailAlloc_2662_;
goto v_reusejp_2660_;
}
v_reusejp_2660_:
{
return v___x_2661_;
}
}
}
else
{
lean_object* v___x_2664_; 
lean_dec(v_a_2607_);
lean_dec(v_ctorName_2577_);
if (v_isShared_2610_ == 0)
{
lean_ctor_set(v___x_2609_, 0, v_a_2578_);
v___x_2664_ = v___x_2609_;
goto v_reusejp_2663_;
}
else
{
lean_object* v_reuseFailAlloc_2665_; 
v_reuseFailAlloc_2665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2665_, 0, v_a_2578_);
v___x_2664_ = v_reuseFailAlloc_2665_;
goto v_reusejp_2663_;
}
v_reusejp_2663_:
{
return v___x_2664_;
}
}
}
}
else
{
lean_object* v_a_2667_; lean_object* v___x_2669_; uint8_t v_isShared_2670_; uint8_t v_isSharedCheck_2674_; 
lean_dec(v_a_2578_);
lean_dec(v_ctorName_2577_);
v_a_2667_ = lean_ctor_get(v___x_2606_, 0);
v_isSharedCheck_2674_ = !lean_is_exclusive(v___x_2606_);
if (v_isSharedCheck_2674_ == 0)
{
v___x_2669_ = v___x_2606_;
v_isShared_2670_ = v_isSharedCheck_2674_;
goto v_resetjp_2668_;
}
else
{
lean_inc(v_a_2667_);
lean_dec(v___x_2606_);
v___x_2669_ = lean_box(0);
v_isShared_2670_ = v_isSharedCheck_2674_;
goto v_resetjp_2668_;
}
v_resetjp_2668_:
{
lean_object* v___x_2672_; 
if (v_isShared_2670_ == 0)
{
v___x_2672_ = v___x_2669_;
goto v_reusejp_2671_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v_a_2667_);
v___x_2672_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2671_;
}
v_reusejp_2671_:
{
return v___x_2672_;
}
}
}
v___jp_2584_:
{
if (lean_ptr_tag(v___y_2585_) == 0)
{
lean_object* v_a_2586_; lean_object* v___x_2588_; uint8_t v_isShared_2589_; uint8_t v_isSharedCheck_2596_; 
v_a_2586_ = lean_ctor_get(v___y_2585_, 0);
v_isSharedCheck_2596_ = !lean_is_exclusive(v___y_2585_);
if (v_isSharedCheck_2596_ == 0)
{
v___x_2588_ = v___y_2585_;
v_isShared_2589_ = v_isSharedCheck_2596_;
goto v_resetjp_2587_;
}
else
{
lean_inc(v_a_2586_);
lean_dec(v___y_2585_);
v___x_2588_ = lean_box(0);
v_isShared_2589_ = v_isSharedCheck_2596_;
goto v_resetjp_2587_;
}
v_resetjp_2587_:
{
if (lean_obj_tag(v_a_2586_) == 0)
{
lean_object* v_a_2590_; lean_object* v___x_2592_; 
lean_dec(v_ctorName_2577_);
v_a_2590_ = lean_ctor_get(v_a_2586_, 0);
lean_inc(v_a_2590_);
lean_dec_ref_known(v_a_2586_, 1);
if (v_isShared_2589_ == 0)
{
lean_ctor_set(v___x_2588_, 0, v_a_2590_);
v___x_2592_ = v___x_2588_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_a_2590_);
v___x_2592_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
return v___x_2592_;
}
}
else
{
lean_object* v_a_2594_; 
lean_del_object(v___x_2588_);
v_a_2594_ = lean_ctor_get(v_a_2586_, 0);
lean_inc(v_a_2594_);
lean_dec_ref_known(v_a_2586_, 1);
v_a_2578_ = v_a_2594_;
goto _start;
}
}
}
else
{
lean_object* v_a_2597_; lean_object* v___x_2599_; uint8_t v_isShared_2600_; uint8_t v_isSharedCheck_2604_; 
lean_dec(v_ctorName_2577_);
v_a_2597_ = lean_ctor_get(v___y_2585_, 0);
v_isSharedCheck_2604_ = !lean_is_exclusive(v___y_2585_);
if (v_isSharedCheck_2604_ == 0)
{
v___x_2599_ = v___y_2585_;
v_isShared_2600_ = v_isSharedCheck_2604_;
goto v_resetjp_2598_;
}
else
{
lean_inc(v_a_2597_);
lean_dec(v___y_2585_);
v___x_2599_ = lean_box(0);
v_isShared_2600_ = v_isSharedCheck_2604_;
goto v_resetjp_2598_;
}
v_resetjp_2598_:
{
lean_object* v___x_2602_; 
if (v_isShared_2600_ == 0)
{
v___x_2602_ = v___x_2599_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v_a_2597_);
v___x_2602_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
return v___x_2602_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg___boxed(lean_object* v_ctorName_2675_, lean_object* v_a_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_){
_start:
{
lean_object* v_res_2682_; 
v_res_2682_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(v_ctorName_2675_, v_a_2676_, v___y_2677_, v___y_2678_, v___y_2679_, v___y_2680_);
lean_dec(v___y_2680_);
lean_dec_ref(v___y_2679_);
lean_dec(v___y_2678_);
lean_dec_ref(v___y_2677_);
return v_res_2682_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(lean_object* v_ctorName_2683_, lean_object* v_eq_2684_, lean_object* v_andEqs_2685_, lean_object* v_a_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_){
_start:
{
lean_object* v___x_2691_; 
v___x_2691_ = l_Lean_mkArrow(v_andEqs_2685_, v_eq_2684_, v_a_2688_, v_a_2689_);
if (lean_ptr_tag(v___x_2691_) == 0)
{
lean_object* v_a_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; 
v_a_2692_ = lean_ctor_get(v___x_2691_, 0);
lean_inc(v_a_2692_);
lean_dec_ref_known(v___x_2691_, 1);
v___x_2693_ = lean_box(0);
v___x_2694_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_2692_, v___x_2693_, v_a_2686_, v_a_2687_, v_a_2688_, v_a_2689_);
if (lean_ptr_tag(v___x_2694_) == 0)
{
lean_object* v_a_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; 
v_a_2695_ = lean_ctor_get(v___x_2694_, 0);
lean_inc(v_a_2695_);
lean_dec_ref_known(v___x_2694_, 1);
v___x_2696_ = l_Lean_Expr_mvarId_x21(v_a_2695_);
lean_inc(v_ctorName_2683_);
v___x_2697_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(v_ctorName_2683_, v___x_2696_, v_a_2686_, v_a_2687_, v_a_2688_, v_a_2689_);
if (lean_ptr_tag(v___x_2697_) == 0)
{
lean_object* v_a_2698_; uint8_t v___x_2699_; lean_object* v___x_2700_; 
v_a_2698_ = lean_ctor_get(v___x_2697_, 0);
lean_inc(v_a_2698_);
lean_dec_ref_known(v___x_2697_, 1);
v___x_2699_ = 1;
v___x_2700_ = l_Lean_MVarId_refl(v_a_2698_, v___x_2699_, v_a_2686_, v_a_2687_, v_a_2688_, v_a_2689_);
if (lean_ptr_tag(v___x_2700_) == 0)
{
lean_object* v___x_2701_; 
lean_dec_ref_known(v___x_2700_, 1);
lean_dec(v_ctorName_2683_);
v___x_2701_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v_a_2695_, v_a_2687_);
return v___x_2701_;
}
else
{
lean_object* v_a_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2724_; 
lean_dec(v_a_2695_);
v_a_2702_ = lean_ctor_get(v___x_2700_, 0);
v_isSharedCheck_2724_ = !lean_is_exclusive(v___x_2700_);
if (v_isSharedCheck_2724_ == 0)
{
v___x_2704_ = v___x_2700_;
v_isShared_2705_ = v_isSharedCheck_2724_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_a_2702_);
lean_dec(v___x_2700_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2724_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
uint8_t v___x_2706_; 
v___x_2706_ = l_Lean_Exception_isInterrupt(v_a_2702_);
if (v___x_2706_ == 0)
{
uint8_t v___x_2707_; 
lean_inc(v_a_2702_);
v___x_2707_ = l_Lean_Exception_isRuntime(v_a_2702_);
if (v___x_2707_ == 0)
{
lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v_a_2710_; lean_object* v___x_2712_; uint8_t v_isShared_2713_; uint8_t v_isSharedCheck_2717_; 
lean_del_object(v___x_2704_);
lean_dec(v_a_2702_);
v___x_2708_ = l___private_Lean_Meta_Injective_0__Lean_Meta_injTheoremFailureHeader(v_ctorName_2683_);
v___x_2709_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_2708_, v_a_2686_, v_a_2687_, v_a_2688_, v_a_2689_);
v_a_2710_ = lean_ctor_get(v___x_2709_, 0);
v_isSharedCheck_2717_ = !lean_is_exclusive(v___x_2709_);
if (v_isSharedCheck_2717_ == 0)
{
v___x_2712_ = v___x_2709_;
v_isShared_2713_ = v_isSharedCheck_2717_;
goto v_resetjp_2711_;
}
else
{
lean_inc(v_a_2710_);
lean_dec(v___x_2709_);
v___x_2712_ = lean_box(0);
v_isShared_2713_ = v_isSharedCheck_2717_;
goto v_resetjp_2711_;
}
v_resetjp_2711_:
{
lean_object* v___x_2715_; 
if (v_isShared_2713_ == 0)
{
v___x_2715_ = v___x_2712_;
goto v_reusejp_2714_;
}
else
{
lean_object* v_reuseFailAlloc_2716_; 
v_reuseFailAlloc_2716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2716_, 0, v_a_2710_);
v___x_2715_ = v_reuseFailAlloc_2716_;
goto v_reusejp_2714_;
}
v_reusejp_2714_:
{
return v___x_2715_;
}
}
}
else
{
lean_object* v___x_2719_; 
lean_dec(v_ctorName_2683_);
if (v_isShared_2705_ == 0)
{
v___x_2719_ = v___x_2704_;
goto v_reusejp_2718_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v_a_2702_);
v___x_2719_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2718_;
}
v_reusejp_2718_:
{
return v___x_2719_;
}
}
}
else
{
lean_object* v___x_2722_; 
lean_dec(v_ctorName_2683_);
if (v_isShared_2705_ == 0)
{
v___x_2722_ = v___x_2704_;
goto v_reusejp_2721_;
}
else
{
lean_object* v_reuseFailAlloc_2723_; 
v_reuseFailAlloc_2723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2723_, 0, v_a_2702_);
v___x_2722_ = v_reuseFailAlloc_2723_;
goto v_reusejp_2721_;
}
v_reusejp_2721_:
{
return v___x_2722_;
}
}
}
}
}
else
{
lean_object* v_a_2725_; lean_object* v___x_2727_; uint8_t v_isShared_2728_; uint8_t v_isSharedCheck_2732_; 
lean_dec(v_a_2695_);
lean_dec(v_ctorName_2683_);
v_a_2725_ = lean_ctor_get(v___x_2697_, 0);
v_isSharedCheck_2732_ = !lean_is_exclusive(v___x_2697_);
if (v_isSharedCheck_2732_ == 0)
{
v___x_2727_ = v___x_2697_;
v_isShared_2728_ = v_isSharedCheck_2732_;
goto v_resetjp_2726_;
}
else
{
lean_inc(v_a_2725_);
lean_dec(v___x_2697_);
v___x_2727_ = lean_box(0);
v_isShared_2728_ = v_isSharedCheck_2732_;
goto v_resetjp_2726_;
}
v_resetjp_2726_:
{
lean_object* v___x_2730_; 
if (v_isShared_2728_ == 0)
{
v___x_2730_ = v___x_2727_;
goto v_reusejp_2729_;
}
else
{
lean_object* v_reuseFailAlloc_2731_; 
v_reuseFailAlloc_2731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2731_, 0, v_a_2725_);
v___x_2730_ = v_reuseFailAlloc_2731_;
goto v_reusejp_2729_;
}
v_reusejp_2729_:
{
return v___x_2730_;
}
}
}
}
else
{
lean_dec(v_ctorName_2683_);
return v___x_2694_;
}
}
else
{
lean_dec(v_ctorName_2683_);
return v___x_2691_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst___boxed(lean_object* v_ctorName_2733_, lean_object* v_eq_2734_, lean_object* v_andEqs_2735_, lean_object* v_a_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_){
_start:
{
lean_object* v_res_2741_; 
v_res_2741_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_ctorName_2733_, v_eq_2734_, v_andEqs_2735_, v_a_2736_, v_a_2737_, v_a_2738_, v_a_2739_);
lean_dec(v_a_2739_);
lean_dec_ref(v_a_2738_);
lean_dec(v_a_2737_);
lean_dec_ref(v_a_2736_);
return v_res_2741_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0(lean_object* v_ctorName_2742_, lean_object* v_inst_2743_, lean_object* v_a_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_){
_start:
{
lean_object* v___x_2750_; 
v___x_2750_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___redArg(v_ctorName_2742_, v_a_2744_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0___boxed(lean_object* v_ctorName_2751_, lean_object* v_inst_2752_, lean_object* v_a_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_){
_start:
{
lean_object* v_res_2759_; 
v_res_2759_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__0(v_ctorName_2751_, v_inst_2752_, v_a_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_);
lean_dec(v___y_2757_);
lean_dec_ref(v___y_2756_);
lean_dec(v___y_2755_);
lean_dec_ref(v___y_2754_);
return v_res_2759_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(lean_object* v_a_2760_, lean_object* v_a_2761_){
_start:
{
if (!lean_is_scalar(v_a_2760_))
{
lean_object* v_head_2763_; lean_object* v_tail_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2773_; 
v_head_2763_ = lean_ctor_get(v_a_2760_, 0);
v_tail_2764_ = lean_ctor_get(v_a_2760_, 1);
v_isSharedCheck_2773_ = !lean_is_exclusive(v_a_2760_);
if (v_isSharedCheck_2773_ == 0)
{
v___x_2766_ = v_a_2760_;
v_isShared_2767_ = v_isSharedCheck_2773_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_tail_2764_);
lean_inc(v_head_2763_);
lean_dec(v_a_2760_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2773_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v___x_2768_; lean_object* v___x_2770_; 
v___x_2768_ = l_Lean_mkLevelParam(v_head_2763_);
if (v_isShared_2767_ == 0)
{
lean_ctor_set(v___x_2766_, 1, v_a_2761_);
lean_ctor_set(v___x_2766_, 0, v___x_2768_);
v___x_2770_ = v___x_2766_;
goto v_reusejp_2769_;
}
else
{
lean_object* v_reuseFailAlloc_2772_; 
v_reuseFailAlloc_2772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2772_, 0, v___x_2768_);
lean_ctor_set(v_reuseFailAlloc_2772_, 1, v_a_2761_);
v___x_2770_ = v_reuseFailAlloc_2772_;
goto v_reusejp_2769_;
}
v_reusejp_2769_:
{
v_a_2760_ = v_tail_2764_;
v_a_2761_ = v___x_2770_;
goto _start;
}
}
}
else
{
lean_object* v___x_2762_; 
v___x_2762_ = l_List_reverse___redArg(v_a_2761_);
return v___x_2762_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2(void){
_start:
{
lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; 
v___x_2778_ = lean_box(0);
v___x_2779_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1));
v___x_2780_ = l_Lean_mkConst(v___x_2779_, v___x_2778_);
return v___x_2780_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(lean_object* v_name_2781_, lean_object* v_levelParams_2782_, lean_object* v_xs_2783_, lean_object* v_eq_2784_, lean_object* v_andEqs_2785_, uint8_t v___x_2786_, uint8_t v_hasTrace_2787_, uint8_t v___x_2788_, lean_object* v_name_2789_, lean_object* v_a_2790_, uint8_t v_useCongr_2791_, lean_object* v_ctor_2792_, lean_object* v_numFields_2793_, lean_object* v_____r_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_){
_start:
{
lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v_rev_2805_; 
lean_inc(v_name_2781_);
v___x_2800_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2781_);
v___x_2801_ = lean_box(0);
lean_inc(v_levelParams_2782_);
v___x_2802_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2782_, v___x_2801_);
v___x_2803_ = l_Lean_mkConst(v___x_2800_, v___x_2802_);
if (v_useCongr_2791_ == 0)
{
lean_object* v___x_2828_; 
lean_dec(v_numFields_2793_);
lean_dec_ref(v_ctor_2792_);
lean_inc_ref(v_andEqs_2785_);
lean_inc_ref(v_eq_2784_);
v___x_2828_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2781_, v_eq_2784_, v_andEqs_2785_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
if (lean_ptr_tag(v___x_2828_) == 0)
{
lean_object* v_a_2829_; 
v_a_2829_ = lean_ctor_get(v___x_2828_, 0);
lean_inc(v_a_2829_);
lean_dec_ref_known(v___x_2828_, 1);
v_rev_2805_ = v_a_2829_;
goto v___jp_2804_;
}
else
{
lean_object* v_a_2830_; lean_object* v___x_2832_; uint8_t v_isShared_2833_; uint8_t v_isSharedCheck_2837_; 
lean_dec_ref(v___x_2803_);
lean_dec_ref(v_a_2790_);
lean_dec(v_name_2789_);
lean_dec_ref(v_andEqs_2785_);
lean_dec_ref(v_eq_2784_);
lean_dec(v_levelParams_2782_);
v_a_2830_ = lean_ctor_get(v___x_2828_, 0);
v_isSharedCheck_2837_ = !lean_is_exclusive(v___x_2828_);
if (v_isSharedCheck_2837_ == 0)
{
v___x_2832_ = v___x_2828_;
v_isShared_2833_ = v_isSharedCheck_2837_;
goto v_resetjp_2831_;
}
else
{
lean_inc(v_a_2830_);
lean_dec(v___x_2828_);
v___x_2832_ = lean_box(0);
v_isShared_2833_ = v_isSharedCheck_2837_;
goto v_resetjp_2831_;
}
v_resetjp_2831_:
{
lean_object* v___x_2835_; 
if (v_isShared_2833_ == 0)
{
v___x_2835_ = v___x_2832_;
goto v_reusejp_2834_;
}
else
{
lean_object* v_reuseFailAlloc_2836_; 
v_reuseFailAlloc_2836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2836_, 0, v_a_2830_);
v___x_2835_ = v_reuseFailAlloc_2836_;
goto v_reusejp_2834_;
}
v_reusejp_2834_:
{
return v___x_2835_;
}
}
}
}
else
{
lean_object* v___x_2838_; 
lean_dec(v_name_2781_);
lean_inc_ref(v_andEqs_2785_);
v___x_2838_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2792_, v_andEqs_2785_, v_numFields_2793_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
if (lean_ptr_tag(v___x_2838_) == 0)
{
lean_object* v_a_2839_; 
v_a_2839_ = lean_ctor_get(v___x_2838_, 0);
lean_inc(v_a_2839_);
lean_dec_ref_known(v___x_2838_, 1);
v_rev_2805_ = v_a_2839_;
goto v___jp_2804_;
}
else
{
lean_object* v_a_2840_; lean_object* v___x_2842_; uint8_t v_isShared_2843_; uint8_t v_isSharedCheck_2847_; 
lean_dec_ref(v___x_2803_);
lean_dec_ref(v_a_2790_);
lean_dec(v_name_2789_);
lean_dec_ref(v_andEqs_2785_);
lean_dec_ref(v_eq_2784_);
lean_dec(v_levelParams_2782_);
v_a_2840_ = lean_ctor_get(v___x_2838_, 0);
v_isSharedCheck_2847_ = !lean_is_exclusive(v___x_2838_);
if (v_isSharedCheck_2847_ == 0)
{
v___x_2842_ = v___x_2838_;
v_isShared_2843_ = v_isSharedCheck_2847_;
goto v_resetjp_2841_;
}
else
{
lean_inc(v_a_2840_);
lean_dec(v___x_2838_);
v___x_2842_ = lean_box(0);
v_isShared_2843_ = v_isSharedCheck_2847_;
goto v_resetjp_2841_;
}
v_resetjp_2841_:
{
lean_object* v___x_2845_; 
if (v_isShared_2843_ == 0)
{
v___x_2845_ = v___x_2842_;
goto v_reusejp_2844_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v_a_2840_);
v___x_2845_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2844_;
}
v_reusejp_2844_:
{
return v___x_2845_;
}
}
}
}
v___jp_2804_:
{
lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2806_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2);
v___x_2807_ = l_Lean_mkAppN(v___x_2803_, v_xs_2783_);
v___x_2808_ = l_Lean_mkApp4(v___x_2806_, v_eq_2784_, v_andEqs_2785_, v___x_2807_, v_rev_2805_);
v___x_2809_ = l_Lean_Meta_mkLambdaFVars(v_xs_2783_, v___x_2808_, v___x_2786_, v_hasTrace_2787_, v___x_2786_, v_hasTrace_2787_, v___x_2788_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
if (lean_ptr_tag(v___x_2809_) == 0)
{
lean_object* v_a_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; 
v_a_2810_ = lean_ctor_get(v___x_2809_, 0);
lean_inc(v_a_2810_);
lean_dec_ref_known(v___x_2809_, 1);
lean_inc_n(v_name_2789_, 2);
v___x_2811_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2811_, 0, v_name_2789_);
lean_ctor_set(v___x_2811_, 1, v_levelParams_2782_);
lean_ctor_set(v___x_2811_, 2, v_a_2790_);
v___x_2812_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2812_, 0, v_name_2789_);
lean_ctor_set(v___x_2812_, 1, v___x_2801_);
v___x_2813_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2813_, 0, v___x_2811_);
lean_ctor_set(v___x_2813_, 1, v_a_2810_);
lean_ctor_set(v___x_2813_, 2, v___x_2812_);
v___x_2814_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2814_, 0, v___x_2813_);
v___x_2815_ = l_Lean_addDecl(v___x_2814_, v___x_2786_, v___y_2797_, v___y_2798_);
if (lean_ptr_tag(v___x_2815_) == 0)
{
lean_object* v___x_2816_; uint8_t v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; 
lean_dec_ref_known(v___x_2815_, 1);
v___x_2816_ = l_Lean_Meta_simpExtension;
v___x_2817_ = 0;
v___x_2818_ = lean_unsigned_to_nat(1000u);
v___x_2819_ = l_Lean_Meta_addSimpTheorem(v___x_2816_, v_name_2789_, v_hasTrace_2787_, v___x_2786_, v___x_2817_, v___x_2818_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
return v___x_2819_;
}
else
{
lean_dec(v_name_2789_);
return v___x_2815_;
}
}
else
{
lean_object* v_a_2820_; lean_object* v___x_2822_; uint8_t v_isShared_2823_; uint8_t v_isSharedCheck_2827_; 
lean_dec_ref(v_a_2790_);
lean_dec(v_name_2789_);
lean_dec(v_levelParams_2782_);
v_a_2820_ = lean_ctor_get(v___x_2809_, 0);
v_isSharedCheck_2827_ = !lean_is_exclusive(v___x_2809_);
if (v_isSharedCheck_2827_ == 0)
{
v___x_2822_ = v___x_2809_;
v_isShared_2823_ = v_isSharedCheck_2827_;
goto v_resetjp_2821_;
}
else
{
lean_inc(v_a_2820_);
lean_dec(v___x_2809_);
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___boxed(lean_object** _args){
lean_object* v_name_2848_ = _args[0];
lean_object* v_levelParams_2849_ = _args[1];
lean_object* v_xs_2850_ = _args[2];
lean_object* v_eq_2851_ = _args[3];
lean_object* v_andEqs_2852_ = _args[4];
lean_object* v___x_2853_ = _args[5];
lean_object* v_hasTrace_2854_ = _args[6];
lean_object* v___x_2855_ = _args[7];
lean_object* v_name_2856_ = _args[8];
lean_object* v_a_2857_ = _args[9];
lean_object* v_useCongr_2858_ = _args[10];
lean_object* v_ctor_2859_ = _args[11];
lean_object* v_numFields_2860_ = _args[12];
lean_object* v_____r_2861_ = _args[13];
lean_object* v___y_2862_ = _args[14];
lean_object* v___y_2863_ = _args[15];
lean_object* v___y_2864_ = _args[16];
lean_object* v___y_2865_ = _args[17];
lean_object* v___y_2866_ = _args[18];
_start:
{
uint8_t v___x_9346__boxed_2867_; uint8_t v_hasTrace_boxed_2868_; uint8_t v___x_9347__boxed_2869_; uint8_t v_useCongr_boxed_2870_; lean_object* v_res_2871_; 
v___x_9346__boxed_2867_ = lean_unbox(v___x_2853_);
v_hasTrace_boxed_2868_ = lean_unbox(v_hasTrace_2854_);
v___x_9347__boxed_2869_ = lean_unbox(v___x_2855_);
v_useCongr_boxed_2870_ = lean_unbox(v_useCongr_2858_);
v_res_2871_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(v_name_2848_, v_levelParams_2849_, v_xs_2850_, v_eq_2851_, v_andEqs_2852_, v___x_9346__boxed_2867_, v_hasTrace_boxed_2868_, v___x_9347__boxed_2869_, v_name_2856_, v_a_2857_, v_useCongr_boxed_2870_, v_ctor_2859_, v_numFields_2860_, v_____r_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_);
lean_dec(v___y_2865_);
lean_dec_ref(v___y_2864_);
lean_dec(v___y_2863_);
lean_dec_ref(v___y_2862_);
lean_dec_ref(v_xs_2850_);
return v_res_2871_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(lean_object* v_name_2872_, lean_object* v_levelParams_2873_, lean_object* v_xs_2874_, lean_object* v_eq_2875_, lean_object* v_andEqs_2876_, uint8_t v___x_2877_, uint8_t v___x_2878_, uint8_t v___x_2879_, lean_object* v_name_2880_, lean_object* v_a_2881_, uint8_t v_useCongr_2882_, lean_object* v_ctor_2883_, lean_object* v_numFields_2884_, lean_object* v_____r_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_){
_start:
{
lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v_rev_2896_; 
lean_inc(v_name_2872_);
v___x_2891_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2872_);
v___x_2892_ = lean_box(0);
lean_inc(v_levelParams_2873_);
v___x_2893_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2873_, v___x_2892_);
v___x_2894_ = l_Lean_mkConst(v___x_2891_, v___x_2893_);
if (v_useCongr_2882_ == 0)
{
lean_object* v___x_2919_; 
lean_dec(v_numFields_2884_);
lean_dec_ref(v_ctor_2883_);
lean_inc_ref(v_andEqs_2876_);
lean_inc_ref(v_eq_2875_);
v___x_2919_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2872_, v_eq_2875_, v_andEqs_2876_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_);
if (lean_ptr_tag(v___x_2919_) == 0)
{
lean_object* v_a_2920_; 
v_a_2920_ = lean_ctor_get(v___x_2919_, 0);
lean_inc(v_a_2920_);
lean_dec_ref_known(v___x_2919_, 1);
v_rev_2896_ = v_a_2920_;
goto v___jp_2895_;
}
else
{
lean_object* v_a_2921_; lean_object* v___x_2923_; uint8_t v_isShared_2924_; uint8_t v_isSharedCheck_2928_; 
lean_dec_ref(v___x_2894_);
lean_dec_ref(v_a_2881_);
lean_dec(v_name_2880_);
lean_dec_ref(v_andEqs_2876_);
lean_dec_ref(v_eq_2875_);
lean_dec(v_levelParams_2873_);
v_a_2921_ = lean_ctor_get(v___x_2919_, 0);
v_isSharedCheck_2928_ = !lean_is_exclusive(v___x_2919_);
if (v_isSharedCheck_2928_ == 0)
{
v___x_2923_ = v___x_2919_;
v_isShared_2924_ = v_isSharedCheck_2928_;
goto v_resetjp_2922_;
}
else
{
lean_inc(v_a_2921_);
lean_dec(v___x_2919_);
v___x_2923_ = lean_box(0);
v_isShared_2924_ = v_isSharedCheck_2928_;
goto v_resetjp_2922_;
}
v_resetjp_2922_:
{
lean_object* v___x_2926_; 
if (v_isShared_2924_ == 0)
{
v___x_2926_ = v___x_2923_;
goto v_reusejp_2925_;
}
else
{
lean_object* v_reuseFailAlloc_2927_; 
v_reuseFailAlloc_2927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2927_, 0, v_a_2921_);
v___x_2926_ = v_reuseFailAlloc_2927_;
goto v_reusejp_2925_;
}
v_reusejp_2925_:
{
return v___x_2926_;
}
}
}
}
else
{
lean_object* v___x_2929_; 
lean_dec(v_name_2872_);
lean_inc_ref(v_andEqs_2876_);
v___x_2929_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2883_, v_andEqs_2876_, v_numFields_2884_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_);
if (lean_ptr_tag(v___x_2929_) == 0)
{
lean_object* v_a_2930_; 
v_a_2930_ = lean_ctor_get(v___x_2929_, 0);
lean_inc(v_a_2930_);
lean_dec_ref_known(v___x_2929_, 1);
v_rev_2896_ = v_a_2930_;
goto v___jp_2895_;
}
else
{
lean_object* v_a_2931_; lean_object* v___x_2933_; uint8_t v_isShared_2934_; uint8_t v_isSharedCheck_2938_; 
lean_dec_ref(v___x_2894_);
lean_dec_ref(v_a_2881_);
lean_dec(v_name_2880_);
lean_dec_ref(v_andEqs_2876_);
lean_dec_ref(v_eq_2875_);
lean_dec(v_levelParams_2873_);
v_a_2931_ = lean_ctor_get(v___x_2929_, 0);
v_isSharedCheck_2938_ = !lean_is_exclusive(v___x_2929_);
if (v_isSharedCheck_2938_ == 0)
{
v___x_2933_ = v___x_2929_;
v_isShared_2934_ = v_isSharedCheck_2938_;
goto v_resetjp_2932_;
}
else
{
lean_inc(v_a_2931_);
lean_dec(v___x_2929_);
v___x_2933_ = lean_box(0);
v_isShared_2934_ = v_isSharedCheck_2938_;
goto v_resetjp_2932_;
}
v_resetjp_2932_:
{
lean_object* v___x_2936_; 
if (v_isShared_2934_ == 0)
{
v___x_2936_ = v___x_2933_;
goto v_reusejp_2935_;
}
else
{
lean_object* v_reuseFailAlloc_2937_; 
v_reuseFailAlloc_2937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2937_, 0, v_a_2931_);
v___x_2936_ = v_reuseFailAlloc_2937_;
goto v_reusejp_2935_;
}
v_reusejp_2935_:
{
return v___x_2936_;
}
}
}
}
v___jp_2895_:
{
lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; 
v___x_2897_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2);
v___x_2898_ = l_Lean_mkAppN(v___x_2894_, v_xs_2874_);
v___x_2899_ = l_Lean_mkApp4(v___x_2897_, v_eq_2875_, v_andEqs_2876_, v___x_2898_, v_rev_2896_);
v___x_2900_ = l_Lean_Meta_mkLambdaFVars(v_xs_2874_, v___x_2899_, v___x_2877_, v___x_2878_, v___x_2877_, v___x_2878_, v___x_2879_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_);
if (lean_ptr_tag(v___x_2900_) == 0)
{
lean_object* v_a_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; 
v_a_2901_ = lean_ctor_get(v___x_2900_, 0);
lean_inc(v_a_2901_);
lean_dec_ref_known(v___x_2900_, 1);
lean_inc_n(v_name_2880_, 2);
v___x_2902_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2902_, 0, v_name_2880_);
lean_ctor_set(v___x_2902_, 1, v_levelParams_2873_);
lean_ctor_set(v___x_2902_, 2, v_a_2881_);
v___x_2903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2903_, 0, v_name_2880_);
lean_ctor_set(v___x_2903_, 1, v___x_2892_);
v___x_2904_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2904_, 0, v___x_2902_);
lean_ctor_set(v___x_2904_, 1, v_a_2901_);
lean_ctor_set(v___x_2904_, 2, v___x_2903_);
v___x_2905_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2905_, 0, v___x_2904_);
v___x_2906_ = l_Lean_addDecl(v___x_2905_, v___x_2877_, v___y_2888_, v___y_2889_);
if (lean_ptr_tag(v___x_2906_) == 0)
{
lean_object* v___x_2907_; uint8_t v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; 
lean_dec_ref_known(v___x_2906_, 1);
v___x_2907_ = l_Lean_Meta_simpExtension;
v___x_2908_ = 0;
v___x_2909_ = lean_unsigned_to_nat(1000u);
v___x_2910_ = l_Lean_Meta_addSimpTheorem(v___x_2907_, v_name_2880_, v___x_2878_, v___x_2877_, v___x_2908_, v___x_2909_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_);
return v___x_2910_;
}
else
{
lean_dec(v_name_2880_);
return v___x_2906_;
}
}
else
{
lean_object* v_a_2911_; lean_object* v___x_2913_; uint8_t v_isShared_2914_; uint8_t v_isSharedCheck_2918_; 
lean_dec_ref(v_a_2881_);
lean_dec(v_name_2880_);
lean_dec(v_levelParams_2873_);
v_a_2911_ = lean_ctor_get(v___x_2900_, 0);
v_isSharedCheck_2918_ = !lean_is_exclusive(v___x_2900_);
if (v_isSharedCheck_2918_ == 0)
{
v___x_2913_ = v___x_2900_;
v_isShared_2914_ = v_isSharedCheck_2918_;
goto v_resetjp_2912_;
}
else
{
lean_inc(v_a_2911_);
lean_dec(v___x_2900_);
v___x_2913_ = lean_box(0);
v_isShared_2914_ = v_isSharedCheck_2918_;
goto v_resetjp_2912_;
}
v_resetjp_2912_:
{
lean_object* v___x_2916_; 
if (v_isShared_2914_ == 0)
{
v___x_2916_ = v___x_2913_;
goto v_reusejp_2915_;
}
else
{
lean_object* v_reuseFailAlloc_2917_; 
v_reuseFailAlloc_2917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2917_, 0, v_a_2911_);
v___x_2916_ = v_reuseFailAlloc_2917_;
goto v_reusejp_2915_;
}
v_reusejp_2915_:
{
return v___x_2916_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0___boxed(lean_object** _args){
lean_object* v_name_2939_ = _args[0];
lean_object* v_levelParams_2940_ = _args[1];
lean_object* v_xs_2941_ = _args[2];
lean_object* v_eq_2942_ = _args[3];
lean_object* v_andEqs_2943_ = _args[4];
lean_object* v___x_2944_ = _args[5];
lean_object* v___x_2945_ = _args[6];
lean_object* v___x_2946_ = _args[7];
lean_object* v_name_2947_ = _args[8];
lean_object* v_a_2948_ = _args[9];
lean_object* v_useCongr_2949_ = _args[10];
lean_object* v_ctor_2950_ = _args[11];
lean_object* v_numFields_2951_ = _args[12];
lean_object* v_____r_2952_ = _args[13];
lean_object* v___y_2953_ = _args[14];
lean_object* v___y_2954_ = _args[15];
lean_object* v___y_2955_ = _args[16];
lean_object* v___y_2956_ = _args[17];
lean_object* v___y_2957_ = _args[18];
_start:
{
uint8_t v___x_9484__boxed_2958_; uint8_t v___x_9485__boxed_2959_; uint8_t v___x_9486__boxed_2960_; uint8_t v_useCongr_boxed_2961_; lean_object* v_res_2962_; 
v___x_9484__boxed_2958_ = lean_unbox(v___x_2944_);
v___x_9485__boxed_2959_ = lean_unbox(v___x_2945_);
v___x_9486__boxed_2960_ = lean_unbox(v___x_2946_);
v_useCongr_boxed_2961_ = lean_unbox(v_useCongr_2949_);
v_res_2962_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(v_name_2939_, v_levelParams_2940_, v_xs_2941_, v_eq_2942_, v_andEqs_2943_, v___x_9484__boxed_2958_, v___x_9485__boxed_2959_, v___x_9486__boxed_2960_, v_name_2947_, v_a_2948_, v_useCongr_boxed_2961_, v_ctor_2950_, v_numFields_2951_, v_____r_2952_, v___y_2953_, v___y_2954_, v___y_2955_, v___y_2956_);
lean_dec(v___y_2956_);
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2954_);
lean_dec_ref(v___y_2953_);
lean_dec_ref(v_xs_2941_);
return v_res_2962_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(lean_object* v_ctorVal_2963_, lean_object* v_xs_2964_, lean_object* v_ctor_2965_, lean_object* v_eq_2966_, lean_object* v_andEqs_2967_, uint8_t v_useCongr_2968_, lean_object* v_a_2969_, lean_object* v_a_2970_, lean_object* v_a_2971_, lean_object* v_a_2972_){
_start:
{
lean_object* v_toConstantVal_2974_; lean_object* v_toCold_2975_; lean_object* v_options_2976_; lean_object* v_numFields_2977_; lean_object* v_name_2978_; lean_object* v_levelParams_2979_; lean_object* v___x_2981_; uint8_t v_isShared_2982_; uint8_t v_isSharedCheck_3262_; 
v_toConstantVal_2974_ = lean_ctor_get(v_ctorVal_2963_, 0);
lean_inc_ref(v_toConstantVal_2974_);
v_toCold_2975_ = lean_ctor_get(v_a_2971_, 0);
v_options_2976_ = lean_ctor_get(v_toCold_2975_, 2);
v_numFields_2977_ = lean_ctor_get(v_ctorVal_2963_, 4);
lean_inc(v_numFields_2977_);
lean_dec_ref(v_ctorVal_2963_);
v_name_2978_ = lean_ctor_get(v_toConstantVal_2974_, 0);
v_levelParams_2979_ = lean_ctor_get(v_toConstantVal_2974_, 1);
v_isSharedCheck_3262_ = !lean_is_exclusive(v_toConstantVal_2974_);
if (v_isSharedCheck_3262_ == 0)
{
lean_object* v_unused_3263_; 
v_unused_3263_ = lean_ctor_get(v_toConstantVal_2974_, 2);
lean_dec(v_unused_3263_);
v___x_2981_ = v_toConstantVal_2974_;
v_isShared_2982_ = v_isSharedCheck_3262_;
goto v_resetjp_2980_;
}
else
{
lean_inc(v_levelParams_2979_);
lean_inc(v_name_2978_);
lean_dec(v_toConstantVal_2974_);
v___x_2981_ = lean_box(0);
v_isShared_2982_ = v_isSharedCheck_3262_;
goto v_resetjp_2980_;
}
v_resetjp_2980_:
{
lean_object* v_inheritedTraceOptions_2983_; uint8_t v_hasTrace_2984_; lean_object* v_name_2985_; 
v_inheritedTraceOptions_2983_ = lean_ctor_get(v_toCold_2975_, 11);
v_hasTrace_2984_ = lean_ctor_get_uint8(v_options_2976_, sizeof(void*)*1);
lean_inc(v_name_2978_);
v_name_2985_ = l_Lean_Meta_mkInjectiveEqTheoremNameFor(v_name_2978_);
if (v_hasTrace_2984_ == 0)
{
lean_object* v___x_2986_; 
lean_inc_ref(v_andEqs_2967_);
lean_inc_ref(v_eq_2966_);
v___x_2986_ = l_Lean_Meta_mkEq(v_eq_2966_, v_andEqs_2967_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_2986_) == 0)
{
lean_object* v_a_2987_; uint8_t v___x_2988_; uint8_t v___x_2989_; lean_object* v___x_2990_; 
v_a_2987_ = lean_ctor_get(v___x_2986_, 0);
lean_inc(v_a_2987_);
lean_dec_ref_known(v___x_2986_, 1);
v___x_2988_ = 1;
v___x_2989_ = 1;
v___x_2990_ = l_Lean_Meta_mkForallFVars(v_xs_2964_, v_a_2987_, v_hasTrace_2984_, v___x_2988_, v___x_2988_, v___x_2989_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_2990_) == 0)
{
lean_object* v_a_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v_rev_2997_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; 
v_a_2991_ = lean_ctor_get(v___x_2990_, 0);
lean_inc(v_a_2991_);
lean_dec_ref_known(v___x_2990_, 1);
lean_inc(v_name_2978_);
v___x_2992_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2978_);
v___x_2993_ = lean_box(0);
lean_inc(v_levelParams_2979_);
v___x_2994_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2979_, v___x_2993_);
v___x_2995_ = l_Lean_mkConst(v___x_2992_, v___x_2994_);
if (v_useCongr_2968_ == 0)
{
lean_object* v___x_3026_; 
lean_dec(v_numFields_2977_);
lean_dec_ref(v_ctor_2965_);
lean_inc_ref(v_andEqs_2967_);
lean_inc_ref(v_eq_2966_);
v___x_3026_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2978_, v_eq_2966_, v_andEqs_2967_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_3026_) == 0)
{
lean_object* v_a_3027_; 
v_a_3027_ = lean_ctor_get(v___x_3026_, 0);
lean_inc(v_a_3027_);
lean_dec_ref_known(v___x_3026_, 1);
v_rev_2997_ = v_a_3027_;
v___y_2998_ = v_a_2969_;
v___y_2999_ = v_a_2970_;
v___y_3000_ = v_a_2971_;
v___y_3001_ = v_a_2972_;
goto v___jp_2996_;
}
else
{
lean_object* v_a_3028_; lean_object* v___x_3030_; uint8_t v_isShared_3031_; uint8_t v_isSharedCheck_3035_; 
lean_dec_ref(v___x_2995_);
lean_dec(v_a_2991_);
lean_dec(v_name_2985_);
lean_del_object(v___x_2981_);
lean_dec(v_levelParams_2979_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
v_a_3028_ = lean_ctor_get(v___x_3026_, 0);
v_isSharedCheck_3035_ = !lean_is_exclusive(v___x_3026_);
if (v_isSharedCheck_3035_ == 0)
{
v___x_3030_ = v___x_3026_;
v_isShared_3031_ = v_isSharedCheck_3035_;
goto v_resetjp_3029_;
}
else
{
lean_inc(v_a_3028_);
lean_dec(v___x_3026_);
v___x_3030_ = lean_box(0);
v_isShared_3031_ = v_isSharedCheck_3035_;
goto v_resetjp_3029_;
}
v_resetjp_3029_:
{
lean_object* v___x_3033_; 
if (v_isShared_3031_ == 0)
{
v___x_3033_ = v___x_3030_;
goto v_reusejp_3032_;
}
else
{
lean_object* v_reuseFailAlloc_3034_; 
v_reuseFailAlloc_3034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3034_, 0, v_a_3028_);
v___x_3033_ = v_reuseFailAlloc_3034_;
goto v_reusejp_3032_;
}
v_reusejp_3032_:
{
return v___x_3033_;
}
}
}
}
else
{
lean_object* v___x_3036_; 
lean_dec(v_name_2978_);
lean_inc_ref(v_andEqs_2967_);
v___x_3036_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2965_, v_andEqs_2967_, v_numFields_2977_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_3036_) == 0)
{
lean_object* v_a_3037_; 
v_a_3037_ = lean_ctor_get(v___x_3036_, 0);
lean_inc(v_a_3037_);
lean_dec_ref_known(v___x_3036_, 1);
v_rev_2997_ = v_a_3037_;
v___y_2998_ = v_a_2969_;
v___y_2999_ = v_a_2970_;
v___y_3000_ = v_a_2971_;
v___y_3001_ = v_a_2972_;
goto v___jp_2996_;
}
else
{
lean_object* v_a_3038_; lean_object* v___x_3040_; uint8_t v_isShared_3041_; uint8_t v_isSharedCheck_3045_; 
lean_dec_ref(v___x_2995_);
lean_dec(v_a_2991_);
lean_dec(v_name_2985_);
lean_del_object(v___x_2981_);
lean_dec(v_levelParams_2979_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
v_a_3038_ = lean_ctor_get(v___x_3036_, 0);
v_isSharedCheck_3045_ = !lean_is_exclusive(v___x_3036_);
if (v_isSharedCheck_3045_ == 0)
{
v___x_3040_ = v___x_3036_;
v_isShared_3041_ = v_isSharedCheck_3045_;
goto v_resetjp_3039_;
}
else
{
lean_inc(v_a_3038_);
lean_dec(v___x_3036_);
v___x_3040_ = lean_box(0);
v_isShared_3041_ = v_isSharedCheck_3045_;
goto v_resetjp_3039_;
}
v_resetjp_3039_:
{
lean_object* v___x_3043_; 
if (v_isShared_3041_ == 0)
{
v___x_3043_ = v___x_3040_;
goto v_reusejp_3042_;
}
else
{
lean_object* v_reuseFailAlloc_3044_; 
v_reuseFailAlloc_3044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3044_, 0, v_a_3038_);
v___x_3043_ = v_reuseFailAlloc_3044_;
goto v_reusejp_3042_;
}
v_reusejp_3042_:
{
return v___x_3043_;
}
}
}
}
v___jp_2996_:
{
lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; 
v___x_3002_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__2);
v___x_3003_ = l_Lean_mkAppN(v___x_2995_, v_xs_2964_);
v___x_3004_ = l_Lean_mkApp4(v___x_3002_, v_eq_2966_, v_andEqs_2967_, v___x_3003_, v_rev_2997_);
v___x_3005_ = l_Lean_Meta_mkLambdaFVars(v_xs_2964_, v___x_3004_, v_hasTrace_2984_, v___x_2988_, v_hasTrace_2984_, v___x_2988_, v___x_2989_, v___y_2998_, v___y_2999_, v___y_3000_, v___y_3001_);
if (lean_ptr_tag(v___x_3005_) == 0)
{
lean_object* v_a_3006_; lean_object* v___x_3008_; 
v_a_3006_ = lean_ctor_get(v___x_3005_, 0);
lean_inc(v_a_3006_);
lean_dec_ref_known(v___x_3005_, 1);
lean_inc(v_name_2985_);
if (v_isShared_2982_ == 0)
{
lean_ctor_set(v___x_2981_, 2, v_a_2991_);
lean_ctor_set(v___x_2981_, 0, v_name_2985_);
v___x_3008_ = v___x_2981_;
goto v_reusejp_3007_;
}
else
{
lean_object* v_reuseFailAlloc_3017_; 
v_reuseFailAlloc_3017_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3017_, 0, v_name_2985_);
lean_ctor_set(v_reuseFailAlloc_3017_, 1, v_levelParams_2979_);
lean_ctor_set(v_reuseFailAlloc_3017_, 2, v_a_2991_);
v___x_3008_ = v_reuseFailAlloc_3017_;
goto v_reusejp_3007_;
}
v_reusejp_3007_:
{
lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; 
lean_inc(v_name_2985_);
v___x_3009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3009_, 0, v_name_2985_);
lean_ctor_set(v___x_3009_, 1, v___x_2993_);
v___x_3010_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3010_, 0, v___x_3008_);
lean_ctor_set(v___x_3010_, 1, v_a_3006_);
lean_ctor_set(v___x_3010_, 2, v___x_3009_);
v___x_3011_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3011_, 0, v___x_3010_);
v___x_3012_ = l_Lean_addDecl(v___x_3011_, v_hasTrace_2984_, v___y_3000_, v___y_3001_);
if (lean_ptr_tag(v___x_3012_) == 0)
{
lean_object* v___x_3013_; uint8_t v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; 
lean_dec_ref_known(v___x_3012_, 1);
v___x_3013_ = l_Lean_Meta_simpExtension;
v___x_3014_ = 0;
v___x_3015_ = lean_unsigned_to_nat(1000u);
v___x_3016_ = l_Lean_Meta_addSimpTheorem(v___x_3013_, v_name_2985_, v___x_2988_, v_hasTrace_2984_, v___x_3014_, v___x_3015_, v___y_2998_, v___y_2999_, v___y_3000_, v___y_3001_);
return v___x_3016_;
}
else
{
lean_dec(v_name_2985_);
return v___x_3012_;
}
}
}
else
{
lean_object* v_a_3018_; lean_object* v___x_3020_; uint8_t v_isShared_3021_; uint8_t v_isSharedCheck_3025_; 
lean_dec(v_a_2991_);
lean_dec(v_name_2985_);
lean_del_object(v___x_2981_);
lean_dec(v_levelParams_2979_);
v_a_3018_ = lean_ctor_get(v___x_3005_, 0);
v_isSharedCheck_3025_ = !lean_is_exclusive(v___x_3005_);
if (v_isSharedCheck_3025_ == 0)
{
v___x_3020_ = v___x_3005_;
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
else
{
lean_inc(v_a_3018_);
lean_dec(v___x_3005_);
v___x_3020_ = lean_box(0);
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
v_resetjp_3019_:
{
lean_object* v___x_3023_; 
if (v_isShared_3021_ == 0)
{
v___x_3023_ = v___x_3020_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v_a_3018_);
v___x_3023_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
return v___x_3023_;
}
}
}
}
}
else
{
lean_object* v_a_3046_; lean_object* v___x_3048_; uint8_t v_isShared_3049_; uint8_t v_isSharedCheck_3053_; 
lean_dec(v_name_2985_);
lean_del_object(v___x_2981_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_dec(v_numFields_2977_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
lean_dec_ref(v_ctor_2965_);
v_a_3046_ = lean_ctor_get(v___x_2990_, 0);
v_isSharedCheck_3053_ = !lean_is_exclusive(v___x_2990_);
if (v_isSharedCheck_3053_ == 0)
{
v___x_3048_ = v___x_2990_;
v_isShared_3049_ = v_isSharedCheck_3053_;
goto v_resetjp_3047_;
}
else
{
lean_inc(v_a_3046_);
lean_dec(v___x_2990_);
v___x_3048_ = lean_box(0);
v_isShared_3049_ = v_isSharedCheck_3053_;
goto v_resetjp_3047_;
}
v_resetjp_3047_:
{
lean_object* v___x_3051_; 
if (v_isShared_3049_ == 0)
{
v___x_3051_ = v___x_3048_;
goto v_reusejp_3050_;
}
else
{
lean_object* v_reuseFailAlloc_3052_; 
v_reuseFailAlloc_3052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3052_, 0, v_a_3046_);
v___x_3051_ = v_reuseFailAlloc_3052_;
goto v_reusejp_3050_;
}
v_reusejp_3050_:
{
return v___x_3051_;
}
}
}
}
else
{
lean_object* v_a_3054_; lean_object* v___x_3056_; uint8_t v_isShared_3057_; uint8_t v_isSharedCheck_3061_; 
lean_dec(v_name_2985_);
lean_del_object(v___x_2981_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_dec(v_numFields_2977_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
lean_dec_ref(v_ctor_2965_);
v_a_3054_ = lean_ctor_get(v___x_2986_, 0);
v_isSharedCheck_3061_ = !lean_is_exclusive(v___x_2986_);
if (v_isSharedCheck_3061_ == 0)
{
v___x_3056_ = v___x_2986_;
v_isShared_3057_ = v_isSharedCheck_3061_;
goto v_resetjp_3055_;
}
else
{
lean_inc(v_a_3054_);
lean_dec(v___x_2986_);
v___x_3056_ = lean_box(0);
v_isShared_3057_ = v_isSharedCheck_3061_;
goto v_resetjp_3055_;
}
v_resetjp_3055_:
{
lean_object* v___x_3059_; 
if (v_isShared_3057_ == 0)
{
v___x_3059_ = v___x_3056_;
goto v_reusejp_3058_;
}
else
{
lean_object* v_reuseFailAlloc_3060_; 
v_reuseFailAlloc_3060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3060_, 0, v_a_3054_);
v___x_3059_ = v_reuseFailAlloc_3060_;
goto v_reusejp_3058_;
}
v_reusejp_3058_:
{
return v___x_3059_;
}
}
}
}
else
{
lean_object* v___f_3062_; lean_object* v_cls_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; uint8_t v___x_3066_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v_a_3070_; lean_object* v___y_3080_; lean_object* v___y_3081_; lean_object* v_a_3082_; lean_object* v___y_3085_; lean_object* v___y_3086_; lean_object* v___y_3087_; lean_object* v___y_3098_; lean_object* v___y_3099_; lean_object* v_a_3100_; lean_object* v___y_3113_; lean_object* v___y_3114_; lean_object* v_a_3115_; lean_object* v___y_3118_; lean_object* v___y_3119_; lean_object* v___y_3120_; 
lean_inc(v_name_2985_);
v___f_3062_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___boxed), 7, 1);
lean_closure_set(v___f_3062_, 0, v_name_2985_);
v_cls_3063_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_3064_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0));
v___x_3065_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3);
v___x_3066_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2983_, v_options_2976_, v___x_3065_);
if (v___x_3066_ == 0)
{
lean_object* v___x_3172_; uint8_t v___x_3173_; 
v___x_3172_ = l_Lean_trace_profiler;
v___x_3173_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_2976_, v___x_3172_);
if (v___x_3173_ == 0)
{
lean_object* v___x_3174_; 
lean_dec_ref(v___f_3062_);
lean_inc_ref(v_andEqs_2967_);
lean_inc_ref(v_eq_2966_);
v___x_3174_ = l_Lean_Meta_mkEq(v_eq_2966_, v_andEqs_2967_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_3174_) == 0)
{
lean_object* v_a_3175_; uint8_t v___x_3176_; lean_object* v___x_3177_; 
v_a_3175_ = lean_ctor_get(v___x_3174_, 0);
lean_inc(v_a_3175_);
lean_dec_ref_known(v___x_3174_, 1);
v___x_3176_ = 1;
v___x_3177_ = l_Lean_Meta_mkForallFVars(v_xs_2964_, v_a_3175_, v___x_3173_, v_hasTrace_2984_, v_hasTrace_2984_, v___x_3176_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_3177_) == 0)
{
lean_object* v_a_3178_; lean_object* v___y_3180_; lean_object* v___y_3181_; lean_object* v_rev_3182_; lean_object* v___y_3183_; lean_object* v___y_3184_; lean_object* v___y_3185_; lean_object* v___y_3186_; lean_object* v___y_3214_; lean_object* v___y_3215_; lean_object* v___y_3216_; lean_object* v___y_3217_; 
v_a_3178_ = lean_ctor_get(v___x_3177_, 0);
lean_inc(v_a_3178_);
lean_dec_ref_known(v___x_3177_, 1);
if (v___x_3066_ == 0)
{
v___y_3214_ = v_a_2969_;
v___y_3215_ = v_a_2970_;
v___y_3216_ = v_a_2971_;
v___y_3217_ = v_a_2972_;
goto v___jp_3213_;
}
else
{
lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; 
v___x_3242_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
lean_inc(v_a_3178_);
v___x_3243_ = l_Lean_MessageData_ofExpr(v_a_3178_);
v___x_3244_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3244_, 0, v___x_3242_);
lean_ctor_set(v___x_3244_, 1, v___x_3243_);
v___x_3245_ = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_3063_, v___x_3244_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_3245_) == 0)
{
lean_dec_ref_known(v___x_3245_, 1);
v___y_3214_ = v_a_2969_;
v___y_3215_ = v_a_2970_;
v___y_3216_ = v_a_2971_;
v___y_3217_ = v_a_2972_;
goto v___jp_3213_;
}
else
{
lean_dec(v_a_3178_);
lean_dec(v_name_2985_);
lean_del_object(v___x_2981_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_dec(v_numFields_2977_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
lean_dec_ref(v_ctor_2965_);
return v___x_3245_;
}
}
v___jp_3179_:
{
lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; 
v___x_3187_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1));
v___x_3188_ = l_Lean_mkConst(v___x_3187_, v___y_3180_);
v___x_3189_ = l_Lean_mkAppN(v___y_3181_, v_xs_2964_);
v___x_3190_ = l_Lean_mkApp4(v___x_3188_, v_eq_2966_, v_andEqs_2967_, v___x_3189_, v_rev_3182_);
v___x_3191_ = l_Lean_Meta_mkLambdaFVars(v_xs_2964_, v___x_3190_, v___x_3173_, v_hasTrace_2984_, v___x_3173_, v_hasTrace_2984_, v___x_3176_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_);
if (lean_ptr_tag(v___x_3191_) == 0)
{
lean_object* v_a_3192_; lean_object* v___x_3194_; 
v_a_3192_ = lean_ctor_get(v___x_3191_, 0);
lean_inc(v_a_3192_);
lean_dec_ref_known(v___x_3191_, 1);
lean_inc(v_name_2985_);
if (v_isShared_2982_ == 0)
{
lean_ctor_set(v___x_2981_, 2, v_a_3178_);
lean_ctor_set(v___x_2981_, 0, v_name_2985_);
v___x_3194_ = v___x_2981_;
goto v_reusejp_3193_;
}
else
{
lean_object* v_reuseFailAlloc_3204_; 
v_reuseFailAlloc_3204_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3204_, 0, v_name_2985_);
lean_ctor_set(v_reuseFailAlloc_3204_, 1, v_levelParams_2979_);
lean_ctor_set(v_reuseFailAlloc_3204_, 2, v_a_3178_);
v___x_3194_ = v_reuseFailAlloc_3204_;
goto v_reusejp_3193_;
}
v_reusejp_3193_:
{
lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; 
v___x_3195_ = lean_box(0);
lean_inc(v_name_2985_);
v___x_3196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3196_, 0, v_name_2985_);
lean_ctor_set(v___x_3196_, 1, v___x_3195_);
v___x_3197_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3197_, 0, v___x_3194_);
lean_ctor_set(v___x_3197_, 1, v_a_3192_);
lean_ctor_set(v___x_3197_, 2, v___x_3196_);
v___x_3198_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3198_, 0, v___x_3197_);
v___x_3199_ = l_Lean_addDecl(v___x_3198_, v___x_3173_, v___y_3185_, v___y_3186_);
if (lean_ptr_tag(v___x_3199_) == 0)
{
lean_object* v___x_3200_; uint8_t v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; 
lean_dec_ref_known(v___x_3199_, 1);
v___x_3200_ = l_Lean_Meta_simpExtension;
v___x_3201_ = 0;
v___x_3202_ = lean_unsigned_to_nat(1000u);
v___x_3203_ = l_Lean_Meta_addSimpTheorem(v___x_3200_, v_name_2985_, v_hasTrace_2984_, v___x_3173_, v___x_3201_, v___x_3202_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_);
return v___x_3203_;
}
else
{
lean_dec(v_name_2985_);
return v___x_3199_;
}
}
}
else
{
lean_object* v_a_3205_; lean_object* v___x_3207_; uint8_t v_isShared_3208_; uint8_t v_isSharedCheck_3212_; 
lean_dec(v_a_3178_);
lean_dec(v_name_2985_);
lean_del_object(v___x_2981_);
lean_dec(v_levelParams_2979_);
v_a_3205_ = lean_ctor_get(v___x_3191_, 0);
v_isSharedCheck_3212_ = !lean_is_exclusive(v___x_3191_);
if (v_isSharedCheck_3212_ == 0)
{
v___x_3207_ = v___x_3191_;
v_isShared_3208_ = v_isSharedCheck_3212_;
goto v_resetjp_3206_;
}
else
{
lean_inc(v_a_3205_);
lean_dec(v___x_3191_);
v___x_3207_ = lean_box(0);
v_isShared_3208_ = v_isSharedCheck_3212_;
goto v_resetjp_3206_;
}
v_resetjp_3206_:
{
lean_object* v___x_3210_; 
if (v_isShared_3208_ == 0)
{
v___x_3210_ = v___x_3207_;
goto v_reusejp_3209_;
}
else
{
lean_object* v_reuseFailAlloc_3211_; 
v_reuseFailAlloc_3211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3211_, 0, v_a_3205_);
v___x_3210_ = v_reuseFailAlloc_3211_;
goto v_reusejp_3209_;
}
v_reusejp_3209_:
{
return v___x_3210_;
}
}
}
}
v___jp_3213_:
{
lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; 
lean_inc(v_name_2978_);
v___x_3218_ = l_Lean_Meta_mkInjectiveTheoremNameFor(v_name_2978_);
v___x_3219_ = lean_box(0);
lean_inc(v_levelParams_2979_);
v___x_3220_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_2979_, v___x_3219_);
v___x_3221_ = l_Lean_mkConst(v___x_3218_, v___x_3220_);
if (v_useCongr_2968_ == 0)
{
lean_object* v___x_3222_; 
lean_dec(v_numFields_2977_);
lean_dec_ref(v_ctor_2965_);
lean_inc_ref(v_andEqs_2967_);
lean_inc_ref(v_eq_2966_);
v___x_3222_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst(v_name_2978_, v_eq_2966_, v_andEqs_2967_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_);
if (lean_ptr_tag(v___x_3222_) == 0)
{
lean_object* v_a_3223_; 
v_a_3223_ = lean_ctor_get(v___x_3222_, 0);
lean_inc(v_a_3223_);
lean_dec_ref_known(v___x_3222_, 1);
v___y_3180_ = v___x_3219_;
v___y_3181_ = v___x_3221_;
v_rev_3182_ = v_a_3223_;
v___y_3183_ = v___y_3214_;
v___y_3184_ = v___y_3215_;
v___y_3185_ = v___y_3216_;
v___y_3186_ = v___y_3217_;
goto v___jp_3179_;
}
else
{
lean_object* v_a_3224_; lean_object* v___x_3226_; uint8_t v_isShared_3227_; uint8_t v_isSharedCheck_3231_; 
lean_dec_ref(v___x_3221_);
lean_dec(v_a_3178_);
lean_dec(v_name_2985_);
lean_del_object(v___x_2981_);
lean_dec(v_levelParams_2979_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
v_a_3224_ = lean_ctor_get(v___x_3222_, 0);
v_isSharedCheck_3231_ = !lean_is_exclusive(v___x_3222_);
if (v_isSharedCheck_3231_ == 0)
{
v___x_3226_ = v___x_3222_;
v_isShared_3227_ = v_isSharedCheck_3231_;
goto v_resetjp_3225_;
}
else
{
lean_inc(v_a_3224_);
lean_dec(v___x_3222_);
v___x_3226_ = lean_box(0);
v_isShared_3227_ = v_isSharedCheck_3231_;
goto v_resetjp_3225_;
}
v_resetjp_3225_:
{
lean_object* v___x_3229_; 
if (v_isShared_3227_ == 0)
{
v___x_3229_ = v___x_3226_;
goto v_reusejp_3228_;
}
else
{
lean_object* v_reuseFailAlloc_3230_; 
v_reuseFailAlloc_3230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3230_, 0, v_a_3224_);
v___x_3229_ = v_reuseFailAlloc_3230_;
goto v_reusejp_3228_;
}
v_reusejp_3228_:
{
return v___x_3229_;
}
}
}
}
else
{
lean_object* v___x_3232_; 
lean_dec(v_name_2978_);
lean_inc_ref(v_andEqs_2967_);
v___x_3232_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkCtorCongr(v_ctor_2965_, v_andEqs_2967_, v_numFields_2977_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_);
if (lean_ptr_tag(v___x_3232_) == 0)
{
lean_object* v_a_3233_; 
v_a_3233_ = lean_ctor_get(v___x_3232_, 0);
lean_inc(v_a_3233_);
lean_dec_ref_known(v___x_3232_, 1);
v___y_3180_ = v___x_3219_;
v___y_3181_ = v___x_3221_;
v_rev_3182_ = v_a_3233_;
v___y_3183_ = v___y_3214_;
v___y_3184_ = v___y_3215_;
v___y_3185_ = v___y_3216_;
v___y_3186_ = v___y_3217_;
goto v___jp_3179_;
}
else
{
lean_object* v_a_3234_; lean_object* v___x_3236_; uint8_t v_isShared_3237_; uint8_t v_isSharedCheck_3241_; 
lean_dec_ref(v___x_3221_);
lean_dec(v_a_3178_);
lean_dec(v_name_2985_);
lean_del_object(v___x_2981_);
lean_dec(v_levelParams_2979_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
v_a_3234_ = lean_ctor_get(v___x_3232_, 0);
v_isSharedCheck_3241_ = !lean_is_exclusive(v___x_3232_);
if (v_isSharedCheck_3241_ == 0)
{
v___x_3236_ = v___x_3232_;
v_isShared_3237_ = v_isSharedCheck_3241_;
goto v_resetjp_3235_;
}
else
{
lean_inc(v_a_3234_);
lean_dec(v___x_3232_);
v___x_3236_ = lean_box(0);
v_isShared_3237_ = v_isSharedCheck_3241_;
goto v_resetjp_3235_;
}
v_resetjp_3235_:
{
lean_object* v___x_3239_; 
if (v_isShared_3237_ == 0)
{
v___x_3239_ = v___x_3236_;
goto v_reusejp_3238_;
}
else
{
lean_object* v_reuseFailAlloc_3240_; 
v_reuseFailAlloc_3240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3240_, 0, v_a_3234_);
v___x_3239_ = v_reuseFailAlloc_3240_;
goto v_reusejp_3238_;
}
v_reusejp_3238_:
{
return v___x_3239_;
}
}
}
}
}
}
else
{
lean_object* v_a_3246_; lean_object* v___x_3248_; uint8_t v_isShared_3249_; uint8_t v_isSharedCheck_3253_; 
lean_dec(v_name_2985_);
lean_del_object(v___x_2981_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_dec(v_numFields_2977_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
lean_dec_ref(v_ctor_2965_);
v_a_3246_ = lean_ctor_get(v___x_3177_, 0);
v_isSharedCheck_3253_ = !lean_is_exclusive(v___x_3177_);
if (v_isSharedCheck_3253_ == 0)
{
v___x_3248_ = v___x_3177_;
v_isShared_3249_ = v_isSharedCheck_3253_;
goto v_resetjp_3247_;
}
else
{
lean_inc(v_a_3246_);
lean_dec(v___x_3177_);
v___x_3248_ = lean_box(0);
v_isShared_3249_ = v_isSharedCheck_3253_;
goto v_resetjp_3247_;
}
v_resetjp_3247_:
{
lean_object* v___x_3251_; 
if (v_isShared_3249_ == 0)
{
v___x_3251_ = v___x_3248_;
goto v_reusejp_3250_;
}
else
{
lean_object* v_reuseFailAlloc_3252_; 
v_reuseFailAlloc_3252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3252_, 0, v_a_3246_);
v___x_3251_ = v_reuseFailAlloc_3252_;
goto v_reusejp_3250_;
}
v_reusejp_3250_:
{
return v___x_3251_;
}
}
}
}
else
{
lean_object* v_a_3254_; lean_object* v___x_3256_; uint8_t v_isShared_3257_; uint8_t v_isSharedCheck_3261_; 
lean_dec(v_name_2985_);
lean_del_object(v___x_2981_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_dec(v_numFields_2977_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
lean_dec_ref(v_ctor_2965_);
v_a_3254_ = lean_ctor_get(v___x_3174_, 0);
v_isSharedCheck_3261_ = !lean_is_exclusive(v___x_3174_);
if (v_isSharedCheck_3261_ == 0)
{
v___x_3256_ = v___x_3174_;
v_isShared_3257_ = v_isSharedCheck_3261_;
goto v_resetjp_3255_;
}
else
{
lean_inc(v_a_3254_);
lean_dec(v___x_3174_);
v___x_3256_ = lean_box(0);
v_isShared_3257_ = v_isSharedCheck_3261_;
goto v_resetjp_3255_;
}
v_resetjp_3255_:
{
lean_object* v___x_3259_; 
if (v_isShared_3257_ == 0)
{
v___x_3259_ = v___x_3256_;
goto v_reusejp_3258_;
}
else
{
lean_object* v_reuseFailAlloc_3260_; 
v_reuseFailAlloc_3260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3260_, 0, v_a_3254_);
v___x_3259_ = v_reuseFailAlloc_3260_;
goto v_reusejp_3258_;
}
v_reusejp_3258_:
{
return v___x_3259_;
}
}
}
}
else
{
lean_del_object(v___x_2981_);
goto v___jp_3130_;
}
}
else
{
lean_del_object(v___x_2981_);
goto v___jp_3130_;
}
v___jp_3067_:
{
lean_object* v___x_3071_; double v___x_3072_; double v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; 
v___x_3071_ = lean_io_get_num_heartbeats();
v___x_3072_ = lean_float_of_nat(v___y_3069_);
lean_dec(v___y_3069_);
v___x_3073_ = lean_float_of_nat(v___x_3071_);
lean_dec(v___x_3071_);
v___x_3074_ = lean_box_float(v___x_3072_);
v___x_3075_ = lean_box_float(v___x_3073_);
v___x_3076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3076_, 0, v___x_3074_);
lean_ctor_set(v___x_3076_, 1, v___x_3075_);
v___x_3077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3077_, 0, v_a_3070_);
lean_ctor_set(v___x_3077_, 1, v___x_3076_);
v___x_3078_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_3063_, v_hasTrace_2984_, v___x_3064_, v_options_2976_, v___x_3066_, v___y_3068_, v___f_3062_, v___x_3077_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
return v___x_3078_;
}
v___jp_3079_:
{
lean_object* v___x_3083_; 
v___x_3083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3083_, 0, v_a_3082_);
v___y_3068_ = v___y_3081_;
v___y_3069_ = v___y_3080_;
v_a_3070_ = v___x_3083_;
goto v___jp_3067_;
}
v___jp_3084_:
{
if (lean_ptr_tag(v___y_3087_) == 0)
{
lean_object* v_a_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3095_; 
v_a_3088_ = lean_ctor_get(v___y_3087_, 0);
v_isSharedCheck_3095_ = !lean_is_exclusive(v___y_3087_);
if (v_isSharedCheck_3095_ == 0)
{
v___x_3090_ = v___y_3087_;
v_isShared_3091_ = v_isSharedCheck_3095_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_a_3088_);
lean_dec(v___y_3087_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3095_;
goto v_resetjp_3089_;
}
v_resetjp_3089_:
{
lean_object* v___x_3093_; 
if (v_isShared_3091_ == 0)
{
lean_ctor_set_tag(v___x_3090_, 1);
v___x_3093_ = v___x_3090_;
goto v_reusejp_3092_;
}
else
{
lean_object* v_reuseFailAlloc_3094_; 
v_reuseFailAlloc_3094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3094_, 0, v_a_3088_);
v___x_3093_ = v_reuseFailAlloc_3094_;
goto v_reusejp_3092_;
}
v_reusejp_3092_:
{
v___y_3068_ = v___y_3086_;
v___y_3069_ = v___y_3085_;
v_a_3070_ = v___x_3093_;
goto v___jp_3067_;
}
}
}
else
{
lean_object* v_a_3096_; 
v_a_3096_ = lean_ctor_get(v___y_3087_, 0);
lean_inc(v_a_3096_);
lean_dec_ref_known(v___y_3087_, 1);
v___y_3080_ = v___y_3085_;
v___y_3081_ = v___y_3086_;
v_a_3082_ = v_a_3096_;
goto v___jp_3079_;
}
}
v___jp_3097_:
{
lean_object* v___x_3101_; double v___x_3102_; double v___x_3103_; double v___x_3104_; double v___x_3105_; double v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; 
v___x_3101_ = lean_io_mono_nanos_now();
v___x_3102_ = lean_float_of_nat(v___y_3098_);
lean_dec(v___y_3098_);
v___x_3103_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3104_ = lean_float_div(v___x_3102_, v___x_3103_);
v___x_3105_ = lean_float_of_nat(v___x_3101_);
lean_dec(v___x_3101_);
v___x_3106_ = lean_float_div(v___x_3105_, v___x_3103_);
v___x_3107_ = lean_box_float(v___x_3104_);
v___x_3108_ = lean_box_float(v___x_3106_);
v___x_3109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3109_, 0, v___x_3107_);
lean_ctor_set(v___x_3109_, 1, v___x_3108_);
v___x_3110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3110_, 0, v_a_3100_);
lean_ctor_set(v___x_3110_, 1, v___x_3109_);
v___x_3111_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v_cls_3063_, v_hasTrace_2984_, v___x_3064_, v_options_2976_, v___x_3066_, v___y_3099_, v___f_3062_, v___x_3110_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
return v___x_3111_;
}
v___jp_3112_:
{
lean_object* v___x_3116_; 
v___x_3116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3116_, 0, v_a_3115_);
v___y_3098_ = v___y_3113_;
v___y_3099_ = v___y_3114_;
v_a_3100_ = v___x_3116_;
goto v___jp_3097_;
}
v___jp_3117_:
{
if (lean_ptr_tag(v___y_3120_) == 0)
{
lean_object* v_a_3121_; lean_object* v___x_3123_; uint8_t v_isShared_3124_; uint8_t v_isSharedCheck_3128_; 
v_a_3121_ = lean_ctor_get(v___y_3120_, 0);
v_isSharedCheck_3128_ = !lean_is_exclusive(v___y_3120_);
if (v_isSharedCheck_3128_ == 0)
{
v___x_3123_ = v___y_3120_;
v_isShared_3124_ = v_isSharedCheck_3128_;
goto v_resetjp_3122_;
}
else
{
lean_inc(v_a_3121_);
lean_dec(v___y_3120_);
v___x_3123_ = lean_box(0);
v_isShared_3124_ = v_isSharedCheck_3128_;
goto v_resetjp_3122_;
}
v_resetjp_3122_:
{
lean_object* v___x_3126_; 
if (v_isShared_3124_ == 0)
{
lean_ctor_set_tag(v___x_3123_, 1);
v___x_3126_ = v___x_3123_;
goto v_reusejp_3125_;
}
else
{
lean_object* v_reuseFailAlloc_3127_; 
v_reuseFailAlloc_3127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3127_, 0, v_a_3121_);
v___x_3126_ = v_reuseFailAlloc_3127_;
goto v_reusejp_3125_;
}
v_reusejp_3125_:
{
v___y_3098_ = v___y_3118_;
v___y_3099_ = v___y_3119_;
v_a_3100_ = v___x_3126_;
goto v___jp_3097_;
}
}
}
else
{
lean_object* v_a_3129_; 
v_a_3129_ = lean_ctor_get(v___y_3120_, 0);
lean_inc(v_a_3129_);
lean_dec_ref_known(v___y_3120_, 1);
v___y_3113_ = v___y_3118_;
v___y_3114_ = v___y_3119_;
v_a_3115_ = v_a_3129_;
goto v___jp_3112_;
}
}
v___jp_3130_:
{
lean_object* v___x_3131_; lean_object* v_a_3132_; lean_object* v___x_3133_; uint8_t v___x_3134_; 
v___x_3131_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v_a_2972_);
v_a_3132_ = lean_ctor_get(v___x_3131_, 0);
lean_inc(v_a_3132_);
lean_dec_ref(v___x_3131_);
v___x_3133_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3134_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_2976_, v___x_3133_);
if (v___x_3134_ == 0)
{
lean_object* v___x_3135_; lean_object* v___x_3136_; 
v___x_3135_ = lean_io_mono_nanos_now();
lean_inc_ref(v_andEqs_2967_);
lean_inc_ref(v_eq_2966_);
v___x_3136_ = l_Lean_Meta_mkEq(v_eq_2966_, v_andEqs_2967_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_3136_) == 0)
{
lean_object* v_a_3137_; uint8_t v___x_3138_; lean_object* v___x_3139_; 
v_a_3137_ = lean_ctor_get(v___x_3136_, 0);
lean_inc(v_a_3137_);
lean_dec_ref_known(v___x_3136_, 1);
v___x_3138_ = 1;
v___x_3139_ = l_Lean_Meta_mkForallFVars(v_xs_2964_, v_a_3137_, v___x_3134_, v_hasTrace_2984_, v_hasTrace_2984_, v___x_3138_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_3139_) == 0)
{
if (v___x_3066_ == 0)
{
lean_object* v_a_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; 
v_a_3140_ = lean_ctor_get(v___x_3139_, 0);
lean_inc(v_a_3140_);
lean_dec_ref_known(v___x_3139_, 1);
v___x_3141_ = lean_box(0);
v___x_3142_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(v_name_2978_, v_levelParams_2979_, v_xs_2964_, v_eq_2966_, v_andEqs_2967_, v___x_3134_, v_hasTrace_2984_, v___x_3138_, v_name_2985_, v_a_3140_, v_useCongr_2968_, v_ctor_2965_, v_numFields_2977_, v___x_3141_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
v___y_3118_ = v___x_3135_;
v___y_3119_ = v_a_3132_;
v___y_3120_ = v___x_3142_;
goto v___jp_3117_;
}
else
{
lean_object* v_a_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; 
v_a_3143_ = lean_ctor_get(v___x_3139_, 0);
lean_inc_n(v_a_3143_, 2);
lean_dec_ref_known(v___x_3139_, 1);
v___x_3144_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
v___x_3145_ = l_Lean_MessageData_ofExpr(v_a_3143_);
v___x_3146_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3146_, 0, v___x_3144_);
lean_ctor_set(v___x_3146_, 1, v___x_3145_);
v___x_3147_ = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_3063_, v___x_3146_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_3147_) == 0)
{
lean_object* v_a_3148_; lean_object* v___x_3149_; 
v_a_3148_ = lean_ctor_get(v___x_3147_, 0);
lean_inc(v_a_3148_);
lean_dec_ref_known(v___x_3147_, 1);
v___x_3149_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1(v_name_2978_, v_levelParams_2979_, v_xs_2964_, v_eq_2966_, v_andEqs_2967_, v___x_3134_, v_hasTrace_2984_, v___x_3138_, v_name_2985_, v_a_3143_, v_useCongr_2968_, v_ctor_2965_, v_numFields_2977_, v_a_3148_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
v___y_3118_ = v___x_3135_;
v___y_3119_ = v_a_3132_;
v___y_3120_ = v___x_3149_;
goto v___jp_3117_;
}
else
{
lean_object* v_a_3150_; 
lean_dec(v_a_3143_);
lean_dec(v_name_2985_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_dec(v_numFields_2977_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
lean_dec_ref(v_ctor_2965_);
v_a_3150_ = lean_ctor_get(v___x_3147_, 0);
lean_inc(v_a_3150_);
lean_dec_ref_known(v___x_3147_, 1);
v___y_3113_ = v___x_3135_;
v___y_3114_ = v_a_3132_;
v_a_3115_ = v_a_3150_;
goto v___jp_3112_;
}
}
}
else
{
lean_object* v_a_3151_; 
lean_dec(v_name_2985_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_dec(v_numFields_2977_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
lean_dec_ref(v_ctor_2965_);
v_a_3151_ = lean_ctor_get(v___x_3139_, 0);
lean_inc(v_a_3151_);
lean_dec_ref_known(v___x_3139_, 1);
v___y_3113_ = v___x_3135_;
v___y_3114_ = v_a_3132_;
v_a_3115_ = v_a_3151_;
goto v___jp_3112_;
}
}
else
{
lean_object* v_a_3152_; 
lean_dec(v_name_2985_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_dec(v_numFields_2977_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
lean_dec_ref(v_ctor_2965_);
v_a_3152_ = lean_ctor_get(v___x_3136_, 0);
lean_inc(v_a_3152_);
lean_dec_ref_known(v___x_3136_, 1);
v___y_3113_ = v___x_3135_;
v___y_3114_ = v_a_3132_;
v_a_3115_ = v_a_3152_;
goto v___jp_3112_;
}
}
else
{
lean_object* v___x_3153_; lean_object* v___x_3154_; 
v___x_3153_ = lean_io_get_num_heartbeats();
lean_inc_ref(v_andEqs_2967_);
lean_inc_ref(v_eq_2966_);
v___x_3154_ = l_Lean_Meta_mkEq(v_eq_2966_, v_andEqs_2967_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_3154_) == 0)
{
lean_object* v_a_3155_; uint8_t v___x_3156_; uint8_t v___x_3157_; lean_object* v___x_3158_; 
v_a_3155_ = lean_ctor_get(v___x_3154_, 0);
lean_inc(v_a_3155_);
lean_dec_ref_known(v___x_3154_, 1);
v___x_3156_ = 0;
v___x_3157_ = 1;
v___x_3158_ = l_Lean_Meta_mkForallFVars(v_xs_2964_, v_a_3155_, v___x_3156_, v___x_3134_, v___x_3134_, v___x_3157_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_3158_) == 0)
{
if (v___x_3066_ == 0)
{
lean_object* v_a_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; 
v_a_3159_ = lean_ctor_get(v___x_3158_, 0);
lean_inc(v_a_3159_);
lean_dec_ref_known(v___x_3158_, 1);
v___x_3160_ = lean_box(0);
v___x_3161_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(v_name_2978_, v_levelParams_2979_, v_xs_2964_, v_eq_2966_, v_andEqs_2967_, v___x_3156_, v___x_3134_, v___x_3157_, v_name_2985_, v_a_3159_, v_useCongr_2968_, v_ctor_2965_, v_numFields_2977_, v___x_3160_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
v___y_3085_ = v___x_3153_;
v___y_3086_ = v_a_3132_;
v___y_3087_ = v___x_3161_;
goto v___jp_3084_;
}
else
{
lean_object* v_a_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
v_a_3162_ = lean_ctor_get(v___x_3158_, 0);
lean_inc_n(v_a_3162_, 2);
lean_dec_ref_known(v___x_3158_, 1);
v___x_3163_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__2___closed__5);
v___x_3164_ = l_Lean_MessageData_ofExpr(v_a_3162_);
v___x_3165_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3165_, 0, v___x_3163_);
lean_ctor_set(v___x_3165_, 1, v___x_3164_);
v___x_3166_ = l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3(v_cls_3063_, v___x_3165_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
if (lean_ptr_tag(v___x_3166_) == 0)
{
lean_object* v_a_3167_; lean_object* v___x_3168_; 
v_a_3167_ = lean_ctor_get(v___x_3166_, 0);
lean_inc(v_a_3167_);
lean_dec_ref_known(v___x_3166_, 1);
v___x_3168_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__0(v_name_2978_, v_levelParams_2979_, v_xs_2964_, v_eq_2966_, v_andEqs_2967_, v___x_3156_, v___x_3134_, v___x_3157_, v_name_2985_, v_a_3162_, v_useCongr_2968_, v_ctor_2965_, v_numFields_2977_, v_a_3167_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_);
v___y_3085_ = v___x_3153_;
v___y_3086_ = v_a_3132_;
v___y_3087_ = v___x_3168_;
goto v___jp_3084_;
}
else
{
lean_object* v_a_3169_; 
lean_dec(v_a_3162_);
lean_dec(v_name_2985_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_dec(v_numFields_2977_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
lean_dec_ref(v_ctor_2965_);
v_a_3169_ = lean_ctor_get(v___x_3166_, 0);
lean_inc(v_a_3169_);
lean_dec_ref_known(v___x_3166_, 1);
v___y_3080_ = v___x_3153_;
v___y_3081_ = v_a_3132_;
v_a_3082_ = v_a_3169_;
goto v___jp_3079_;
}
}
}
else
{
lean_object* v_a_3170_; 
lean_dec(v_name_2985_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_dec(v_numFields_2977_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
lean_dec_ref(v_ctor_2965_);
v_a_3170_ = lean_ctor_get(v___x_3158_, 0);
lean_inc(v_a_3170_);
lean_dec_ref_known(v___x_3158_, 1);
v___y_3080_ = v___x_3153_;
v___y_3081_ = v_a_3132_;
v_a_3082_ = v_a_3170_;
goto v___jp_3079_;
}
}
else
{
lean_object* v_a_3171_; 
lean_dec(v_name_2985_);
lean_dec(v_levelParams_2979_);
lean_dec(v_name_2978_);
lean_dec(v_numFields_2977_);
lean_dec_ref(v_andEqs_2967_);
lean_dec_ref(v_eq_2966_);
lean_dec_ref(v_ctor_2965_);
v_a_3171_ = lean_ctor_get(v___x_3154_, 0);
lean_inc(v_a_3171_);
lean_dec_ref_known(v___x_3154_, 1);
v___y_3080_ = v___x_3153_;
v___y_3081_ = v_a_3132_;
v_a_3082_ = v_a_3171_;
goto v___jp_3079_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___boxed(lean_object* v_ctorVal_3264_, lean_object* v_xs_3265_, lean_object* v_ctor_3266_, lean_object* v_eq_3267_, lean_object* v_andEqs_3268_, lean_object* v_useCongr_3269_, lean_object* v_a_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_, lean_object* v_a_3274_){
_start:
{
uint8_t v_useCongr_boxed_3275_; lean_object* v_res_3276_; 
v_useCongr_boxed_3275_ = lean_unbox(v_useCongr_3269_);
v_res_3276_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(v_ctorVal_3264_, v_xs_3265_, v_ctor_3266_, v_eq_3267_, v_andEqs_3268_, v_useCongr_boxed_3275_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_);
lean_dec(v_a_3273_);
lean_dec_ref(v_a_3272_);
lean_dec(v_a_3271_);
lean_dec_ref(v_a_3270_);
lean_dec_ref(v_xs_3265_);
return v_res_3276_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0___boxed(lean_object** _args){
lean_object* v_i_3277_ = _args[0];
lean_object* v_body_3278_ = _args[1];
lean_object* v_args2_3279_ = _args[2];
lean_object* v_args2New_3280_ = _args[3];
lean_object* v_nondep_3281_ = _args[4];
lean_object* v_ctorVal_3282_ = _args[5];
lean_object* v_us_3283_ = _args[6];
lean_object* v_params_3284_ = _args[7];
lean_object* v_args1_3285_ = _args[8];
lean_object* v_resultType_3286_ = _args[9];
lean_object* v___x_3287_ = _args[10];
lean_object* v_type_3288_ = _args[11];
lean_object* v_arg2_3289_ = _args[12];
lean_object* v___y_3290_ = _args[13];
lean_object* v___y_3291_ = _args[14];
lean_object* v___y_3292_ = _args[15];
lean_object* v___y_3293_ = _args[16];
lean_object* v___y_3294_ = _args[17];
_start:
{
uint8_t v_nondep_boxed_3295_; uint8_t v___x_1047__boxed_3296_; lean_object* v_res_3297_; 
v_nondep_boxed_3295_ = lean_unbox(v_nondep_3281_);
v___x_1047__boxed_3296_ = lean_unbox(v___x_3287_);
v_res_3297_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0(v_i_3277_, v_body_3278_, v_args2_3279_, v_args2New_3280_, v_nondep_boxed_3295_, v_ctorVal_3282_, v_us_3283_, v_params_3284_, v_args1_3285_, v_resultType_3286_, v___x_1047__boxed_3296_, v_type_3288_, v_arg2_3289_, v___y_3290_, v___y_3291_, v___y_3292_, v___y_3293_);
lean_dec(v___y_3293_);
lean_dec_ref(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec_ref(v___y_3290_);
lean_dec_ref(v_type_3288_);
lean_dec_ref(v_body_3278_);
lean_dec(v_i_3277_);
return v_res_3297_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1(void){
_start:
{
lean_object* v___x_3299_; lean_object* v___x_3300_; 
v___x_3299_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__0));
v___x_3300_ = l_Lean_stringToMessageData(v___x_3299_);
return v___x_3300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(lean_object* v_ctorVal_3301_, lean_object* v_us_3302_, lean_object* v_params_3303_, lean_object* v_args1_3304_, lean_object* v_resultType_3305_, lean_object* v_i_3306_, lean_object* v_type_3307_, lean_object* v_args2_3308_, lean_object* v_args2New_3309_, uint8_t v_nondep_3310_, lean_object* v_a_3311_, lean_object* v_a_3312_, lean_object* v_a_3313_, lean_object* v_a_3314_){
_start:
{
lean_object* v___x_3316_; uint8_t v___x_3317_; 
v___x_3316_ = lean_array_get_size(v_args1_3304_);
v___x_3317_ = lean_nat_dec_lt(v_i_3306_, v___x_3316_);
if (v___x_3317_ == 0)
{
uint8_t v___x_3318_; lean_object* v___x_3319_; 
lean_dec_ref(v_type_3307_);
lean_dec(v_i_3306_);
lean_dec_ref(v_resultType_3305_);
v___x_3318_ = 1;
lean_inc_ref(v_args2_3308_);
v___x_3319_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v_args1_3304_, v_args2_3308_, v___x_3318_, v_a_3311_, v_a_3312_, v_a_3313_, v_a_3314_);
if (lean_ptr_tag(v___x_3319_) == 0)
{
lean_object* v_a_3320_; lean_object* v___x_3322_; uint8_t v_isShared_3323_; uint8_t v_isSharedCheck_3354_; 
v_a_3320_ = lean_ctor_get(v___x_3319_, 0);
v_isSharedCheck_3354_ = !lean_is_exclusive(v___x_3319_);
if (v_isSharedCheck_3354_ == 0)
{
v___x_3322_ = v___x_3319_;
v_isShared_3323_ = v_isSharedCheck_3354_;
goto v_resetjp_3321_;
}
else
{
lean_inc(v_a_3320_);
lean_dec(v___x_3319_);
v___x_3322_ = lean_box(0);
v_isShared_3323_ = v_isSharedCheck_3354_;
goto v_resetjp_3321_;
}
v_resetjp_3321_:
{
lean_object* v___x_3324_; 
lean_inc(v_a_3320_);
v___x_3324_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f(v_a_3320_);
if (lean_obj_tag(v___x_3324_) == 1)
{
lean_object* v_toConstantVal_3325_; lean_object* v_val_3326_; lean_object* v_numFields_3327_; lean_object* v_name_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; 
lean_del_object(v___x_3322_);
v_toConstantVal_3325_ = lean_ctor_get(v_ctorVal_3301_, 0);
v_val_3326_ = lean_ctor_get(v___x_3324_, 0);
lean_inc(v_val_3326_);
lean_dec_ref_known(v___x_3324_, 1);
v_numFields_3327_ = lean_ctor_get(v_ctorVal_3301_, 4);
v_name_3328_ = lean_ctor_get(v_toConstantVal_3325_, 0);
lean_inc(v_name_3328_);
v___x_3329_ = l_Lean_mkConst(v_name_3328_, v_us_3302_);
v___x_3330_ = l_Lean_mkAppN(v___x_3329_, v_params_3303_);
lean_inc_ref_n(v___x_3330_, 2);
v___x_3331_ = l_Lean_mkAppN(v___x_3330_, v_args1_3304_);
v___x_3332_ = l_Lean_mkAppN(v___x_3330_, v_args2_3308_);
lean_dec_ref(v_args2_3308_);
v___x_3333_ = l_Lean_Meta_mkEq(v___x_3331_, v___x_3332_, v_a_3311_, v_a_3312_, v_a_3313_, v_a_3314_);
if (lean_ptr_tag(v___x_3333_) == 0)
{
lean_object* v_a_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; 
v_a_3334_ = lean_ctor_get(v___x_3333_, 0);
lean_inc_n(v_a_3334_, 2);
lean_dec_ref_known(v___x_3333_, 1);
v___x_3335_ = l_Array_append___redArg(v_params_3303_, v_args1_3304_);
lean_dec_ref(v_args1_3304_);
v___x_3336_ = l_Array_append___redArg(v___x_3335_, v_args2New_3309_);
lean_dec_ref(v_args2New_3309_);
lean_inc(v_val_3326_);
lean_inc_ref(v___x_3336_);
lean_inc_ref(v_ctorVal_3301_);
v___x_3337_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem(v_ctorVal_3301_, v___x_3336_, v_a_3334_, v_val_3326_, v_a_3311_, v_a_3312_, v_a_3313_, v_a_3314_);
if (lean_ptr_tag(v___x_3337_) == 0)
{
lean_dec_ref_known(v___x_3337_, 1);
if (v_nondep_3310_ == 0)
{
lean_object* v___x_3338_; 
lean_dec(v_a_3320_);
v___x_3338_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(v_ctorVal_3301_, v___x_3336_, v___x_3330_, v_a_3334_, v_val_3326_, v___x_3317_, v_a_3311_, v_a_3312_, v_a_3313_, v_a_3314_);
lean_dec_ref(v___x_3336_);
return v___x_3338_;
}
else
{
lean_object* v___x_3339_; uint8_t v___x_3340_; lean_object* v___x_3341_; 
v___x_3339_ = lean_array_get_size(v_a_3320_);
lean_dec(v_a_3320_);
v___x_3340_ = lean_nat_dec_eq(v___x_3339_, v_numFields_3327_);
v___x_3341_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem(v_ctorVal_3301_, v___x_3336_, v___x_3330_, v_a_3334_, v_val_3326_, v___x_3340_, v_a_3311_, v_a_3312_, v_a_3313_, v_a_3314_);
lean_dec_ref(v___x_3336_);
return v___x_3341_;
}
}
else
{
lean_dec_ref(v___x_3336_);
lean_dec(v_a_3334_);
lean_dec_ref(v___x_3330_);
lean_dec(v_val_3326_);
lean_dec(v_a_3320_);
lean_dec_ref(v_ctorVal_3301_);
return v___x_3337_;
}
}
else
{
lean_object* v_a_3342_; lean_object* v___x_3344_; uint8_t v_isShared_3345_; uint8_t v_isSharedCheck_3349_; 
lean_dec_ref(v___x_3330_);
lean_dec(v_val_3326_);
lean_dec(v_a_3320_);
lean_dec_ref(v_args2New_3309_);
lean_dec_ref(v_args1_3304_);
lean_dec_ref(v_params_3303_);
lean_dec_ref(v_ctorVal_3301_);
v_a_3342_ = lean_ctor_get(v___x_3333_, 0);
v_isSharedCheck_3349_ = !lean_is_exclusive(v___x_3333_);
if (v_isSharedCheck_3349_ == 0)
{
v___x_3344_ = v___x_3333_;
v_isShared_3345_ = v_isSharedCheck_3349_;
goto v_resetjp_3343_;
}
else
{
lean_inc(v_a_3342_);
lean_dec(v___x_3333_);
v___x_3344_ = lean_box(0);
v_isShared_3345_ = v_isSharedCheck_3349_;
goto v_resetjp_3343_;
}
v_resetjp_3343_:
{
lean_object* v___x_3347_; 
if (v_isShared_3345_ == 0)
{
v___x_3347_ = v___x_3344_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3348_; 
v_reuseFailAlloc_3348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3348_, 0, v_a_3342_);
v___x_3347_ = v_reuseFailAlloc_3348_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
return v___x_3347_;
}
}
}
}
else
{
lean_object* v___x_3350_; lean_object* v___x_3352_; 
lean_dec(v___x_3324_);
lean_dec(v_a_3320_);
lean_dec_ref(v_args2New_3309_);
lean_dec_ref(v_args2_3308_);
lean_dec_ref(v_args1_3304_);
lean_dec_ref(v_params_3303_);
lean_dec(v_us_3302_);
lean_dec_ref(v_ctorVal_3301_);
v___x_3350_ = lean_box(0);
if (v_isShared_3323_ == 0)
{
lean_ctor_set(v___x_3322_, 0, v___x_3350_);
v___x_3352_ = v___x_3322_;
goto v_reusejp_3351_;
}
else
{
lean_object* v_reuseFailAlloc_3353_; 
v_reuseFailAlloc_3353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3353_, 0, v___x_3350_);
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
lean_object* v_a_3355_; lean_object* v___x_3357_; uint8_t v_isShared_3358_; uint8_t v_isSharedCheck_3362_; 
lean_dec_ref(v_args2New_3309_);
lean_dec_ref(v_args2_3308_);
lean_dec_ref(v_args1_3304_);
lean_dec_ref(v_params_3303_);
lean_dec(v_us_3302_);
lean_dec_ref(v_ctorVal_3301_);
v_a_3355_ = lean_ctor_get(v___x_3319_, 0);
v_isSharedCheck_3362_ = !lean_is_exclusive(v___x_3319_);
if (v_isSharedCheck_3362_ == 0)
{
v___x_3357_ = v___x_3319_;
v_isShared_3358_ = v_isSharedCheck_3362_;
goto v_resetjp_3356_;
}
else
{
lean_inc(v_a_3355_);
lean_dec(v___x_3319_);
v___x_3357_ = lean_box(0);
v_isShared_3358_ = v_isSharedCheck_3362_;
goto v_resetjp_3356_;
}
v_resetjp_3356_:
{
lean_object* v___x_3360_; 
if (v_isShared_3358_ == 0)
{
v___x_3360_ = v___x_3357_;
goto v_reusejp_3359_;
}
else
{
lean_object* v_reuseFailAlloc_3361_; 
v_reuseFailAlloc_3361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3361_, 0, v_a_3355_);
v___x_3360_ = v_reuseFailAlloc_3361_;
goto v_reusejp_3359_;
}
v_reusejp_3359_:
{
return v___x_3360_;
}
}
}
}
else
{
lean_object* v___x_3363_; 
lean_inc_ref(v_type_3307_);
v___x_3363_ = lean_whnf(v_type_3307_, v_a_3311_, v_a_3312_, v_a_3313_, v_a_3314_);
if (lean_ptr_tag(v___x_3363_) == 0)
{
lean_object* v_a_3364_; 
v_a_3364_ = lean_ctor_get(v___x_3363_, 0);
lean_inc(v_a_3364_);
lean_dec_ref_known(v___x_3363_, 1);
if (lean_obj_tag(v_a_3364_) == 7)
{
lean_object* v_binderName_3365_; lean_object* v_binderType_3366_; lean_object* v_body_3367_; lean_object* v_lctx_3368_; lean_object* v___x_3369_; uint8_t v___x_3370_; 
v_binderName_3365_ = lean_ctor_get(v_a_3364_, 0);
lean_inc(v_binderName_3365_);
v_binderType_3366_ = lean_ctor_get(v_a_3364_, 1);
lean_inc_ref(v_binderType_3366_);
v_body_3367_ = lean_ctor_get(v_a_3364_, 2);
lean_inc_ref(v_body_3367_);
lean_dec_ref_known(v_a_3364_, 3);
v_lctx_3368_ = lean_ctor_get(v_a_3311_, 2);
v___x_3369_ = lean_array_fget_borrowed(v_args1_3304_, v_i_3306_);
lean_inc(v___x_3369_);
lean_inc_ref(v_lctx_3368_);
v___x_3370_ = l_Lean_Meta_occursOrInType(v_lctx_3368_, v___x_3369_, v_resultType_3305_);
if (v___x_3370_ == 0)
{
lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___f_3373_; lean_object* v___x_3374_; 
v___x_3371_ = lean_box(v_nondep_3310_);
v___x_3372_ = lean_box(v___x_3370_);
v___f_3373_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0___boxed), 18, 12);
lean_closure_set(v___f_3373_, 0, v_i_3306_);
lean_closure_set(v___f_3373_, 1, v_body_3367_);
lean_closure_set(v___f_3373_, 2, v_args2_3308_);
lean_closure_set(v___f_3373_, 3, v_args2New_3309_);
lean_closure_set(v___f_3373_, 4, v___x_3371_);
lean_closure_set(v___f_3373_, 5, v_ctorVal_3301_);
lean_closure_set(v___f_3373_, 6, v_us_3302_);
lean_closure_set(v___f_3373_, 7, v_params_3303_);
lean_closure_set(v___f_3373_, 8, v_args1_3304_);
lean_closure_set(v___f_3373_, 9, v_resultType_3305_);
lean_closure_set(v___f_3373_, 10, v___x_3372_);
lean_closure_set(v___f_3373_, 11, v_type_3307_);
v___x_3374_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2___redArg(v_binderName_3365_, v_binderType_3366_, v___f_3373_, v_a_3311_, v_a_3312_, v_a_3313_, v_a_3314_);
return v___x_3374_;
}
else
{
lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; uint8_t v___x_3379_; 
lean_dec_ref(v_binderType_3366_);
lean_dec(v_binderName_3365_);
lean_dec_ref(v_type_3307_);
v___x_3375_ = lean_unsigned_to_nat(1u);
v___x_3376_ = lean_nat_add(v_i_3306_, v___x_3375_);
lean_dec(v_i_3306_);
v___x_3377_ = lean_expr_instantiate1(v_body_3367_, v___x_3369_);
lean_dec_ref(v_body_3367_);
lean_inc(v___x_3369_);
v___x_3378_ = lean_array_push(v_args2_3308_, v___x_3369_);
v___x_3379_ = 0;
v_i_3306_ = v___x_3376_;
v_type_3307_ = v___x_3377_;
v_args2_3308_ = v___x_3378_;
v_nondep_3310_ = v___x_3379_;
goto _start;
}
}
else
{
lean_object* v_toConstantVal_3381_; lean_object* v_name_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; 
lean_dec(v_a_3364_);
lean_dec_ref(v_args2New_3309_);
lean_dec_ref(v_args2_3308_);
lean_dec_ref(v_type_3307_);
lean_dec(v_i_3306_);
lean_dec_ref(v_resultType_3305_);
lean_dec_ref(v_args1_3304_);
lean_dec_ref(v_params_3303_);
lean_dec(v_us_3302_);
v_toConstantVal_3381_ = lean_ctor_get(v_ctorVal_3301_, 0);
lean_inc_ref(v_toConstantVal_3381_);
lean_dec_ref(v_ctorVal_3301_);
v_name_3382_ = lean_ctor_get(v_toConstantVal_3381_, 0);
lean_inc(v_name_3382_);
lean_dec_ref(v_toConstantVal_3381_);
v___x_3383_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1);
v___x_3384_ = l_Lean_MessageData_ofName(v_name_3382_);
v___x_3385_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3385_, 0, v___x_3383_);
lean_ctor_set(v___x_3385_, 1, v___x_3384_);
v___x_3386_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_3387_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3387_, 0, v___x_3385_);
lean_ctor_set(v___x_3387_, 1, v___x_3386_);
v___x_3388_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_3387_, v_a_3311_, v_a_3312_, v_a_3313_, v_a_3314_);
return v___x_3388_;
}
}
else
{
lean_object* v_a_3389_; lean_object* v___x_3391_; uint8_t v_isShared_3392_; uint8_t v_isSharedCheck_3396_; 
lean_dec_ref(v_args2New_3309_);
lean_dec_ref(v_args2_3308_);
lean_dec_ref(v_type_3307_);
lean_dec(v_i_3306_);
lean_dec_ref(v_resultType_3305_);
lean_dec_ref(v_args1_3304_);
lean_dec_ref(v_params_3303_);
lean_dec(v_us_3302_);
lean_dec_ref(v_ctorVal_3301_);
v_a_3389_ = lean_ctor_get(v___x_3363_, 0);
v_isSharedCheck_3396_ = !lean_is_exclusive(v___x_3363_);
if (v_isSharedCheck_3396_ == 0)
{
v___x_3391_ = v___x_3363_;
v_isShared_3392_ = v_isSharedCheck_3396_;
goto v_resetjp_3390_;
}
else
{
lean_inc(v_a_3389_);
lean_dec(v___x_3363_);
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___lam__0(lean_object* v_i_3397_, lean_object* v_body_3398_, lean_object* v_args2_3399_, lean_object* v_args2New_3400_, uint8_t v_nondep_3401_, lean_object* v_ctorVal_3402_, lean_object* v_us_3403_, lean_object* v_params_3404_, lean_object* v_args1_3405_, lean_object* v_resultType_3406_, uint8_t v___x_3407_, lean_object* v_type_3408_, lean_object* v_arg2_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_){
_start:
{
lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; 
v___x_3415_ = lean_unsigned_to_nat(1u);
v___x_3416_ = lean_nat_add(v_i_3397_, v___x_3415_);
v___x_3417_ = lean_expr_instantiate1(v_body_3398_, v_arg2_3409_);
lean_inc_ref(v_arg2_3409_);
v___x_3418_ = lean_array_push(v_args2_3399_, v_arg2_3409_);
v___x_3419_ = lean_array_push(v_args2New_3400_, v_arg2_3409_);
if (v_nondep_3401_ == 0)
{
lean_object* v___x_3420_; 
v___x_3420_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_3402_, v_us_3403_, v_params_3404_, v_args1_3405_, v_resultType_3406_, v___x_3416_, v___x_3417_, v___x_3418_, v___x_3419_, v___x_3407_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_);
return v___x_3420_;
}
else
{
uint8_t v___x_3421_; lean_object* v___x_3422_; 
v___x_3421_ = l_Lean_Expr_isArrow(v_type_3408_);
v___x_3422_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_3402_, v_us_3403_, v_params_3404_, v_args1_3405_, v_resultType_3406_, v___x_3416_, v___x_3417_, v___x_3418_, v___x_3419_, v___x_3421_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_);
return v___x_3422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___boxed(lean_object* v_ctorVal_3423_, lean_object* v_us_3424_, lean_object* v_params_3425_, lean_object* v_args1_3426_, lean_object* v_resultType_3427_, lean_object* v_i_3428_, lean_object* v_type_3429_, lean_object* v_args2_3430_, lean_object* v_args2New_3431_, lean_object* v_nondep_3432_, lean_object* v_a_3433_, lean_object* v_a_3434_, lean_object* v_a_3435_, lean_object* v_a_3436_, lean_object* v_a_3437_){
_start:
{
uint8_t v_nondep_boxed_3438_; lean_object* v_res_3439_; 
v_nondep_boxed_3438_ = lean_unbox(v_nondep_3432_);
v_res_3439_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_3423_, v_us_3424_, v_params_3425_, v_args1_3426_, v_resultType_3427_, v_i_3428_, v_type_3429_, v_args2_3430_, v_args2New_3431_, v_nondep_boxed_3438_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
lean_dec(v_a_3436_);
lean_dec_ref(v_a_3435_);
lean_dec(v_a_3434_);
lean_dec_ref(v_a_3433_);
return v_res_3439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(lean_object* v_type_3440_, lean_object* v_maxFVars_x3f_3441_, lean_object* v_k_3442_, uint8_t v_cleanupAnnotations_3443_, uint8_t v_whnfType_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_){
_start:
{
lean_object* v___f_3450_; lean_object* v___x_3451_; 
v___f_3450_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_3450_, 0, v_k_3442_);
v___x_3451_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_3440_, v_maxFVars_x3f_3441_, v___f_3450_, v_cleanupAnnotations_3443_, v_whnfType_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_);
if (lean_ptr_tag(v___x_3451_) == 0)
{
lean_object* v_a_3452_; lean_object* v___x_3454_; uint8_t v_isShared_3455_; uint8_t v_isSharedCheck_3459_; 
v_a_3452_ = lean_ctor_get(v___x_3451_, 0);
v_isSharedCheck_3459_ = !lean_is_exclusive(v___x_3451_);
if (v_isSharedCheck_3459_ == 0)
{
v___x_3454_ = v___x_3451_;
v_isShared_3455_ = v_isSharedCheck_3459_;
goto v_resetjp_3453_;
}
else
{
lean_inc(v_a_3452_);
lean_dec(v___x_3451_);
v___x_3454_ = lean_box(0);
v_isShared_3455_ = v_isSharedCheck_3459_;
goto v_resetjp_3453_;
}
v_resetjp_3453_:
{
lean_object* v___x_3457_; 
if (v_isShared_3455_ == 0)
{
v___x_3457_ = v___x_3454_;
goto v_reusejp_3456_;
}
else
{
lean_object* v_reuseFailAlloc_3458_; 
v_reuseFailAlloc_3458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3458_, 0, v_a_3452_);
v___x_3457_ = v_reuseFailAlloc_3458_;
goto v_reusejp_3456_;
}
v_reusejp_3456_:
{
return v___x_3457_;
}
}
}
else
{
lean_object* v_a_3460_; lean_object* v___x_3462_; uint8_t v_isShared_3463_; uint8_t v_isSharedCheck_3467_; 
v_a_3460_ = lean_ctor_get(v___x_3451_, 0);
v_isSharedCheck_3467_ = !lean_is_exclusive(v___x_3451_);
if (v_isSharedCheck_3467_ == 0)
{
v___x_3462_ = v___x_3451_;
v_isShared_3463_ = v_isSharedCheck_3467_;
goto v_resetjp_3461_;
}
else
{
lean_inc(v_a_3460_);
lean_dec(v___x_3451_);
v___x_3462_ = lean_box(0);
v_isShared_3463_ = v_isSharedCheck_3467_;
goto v_resetjp_3461_;
}
v_resetjp_3461_:
{
lean_object* v___x_3465_; 
if (v_isShared_3463_ == 0)
{
v___x_3465_ = v___x_3462_;
goto v_reusejp_3464_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v_a_3460_);
v___x_3465_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3464_;
}
v_reusejp_3464_:
{
return v___x_3465_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg___boxed(lean_object* v_type_3468_, lean_object* v_maxFVars_x3f_3469_, lean_object* v_k_3470_, lean_object* v_cleanupAnnotations_3471_, lean_object* v_whnfType_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3478_; uint8_t v_whnfType_boxed_3479_; lean_object* v_res_3480_; 
v_cleanupAnnotations_boxed_3478_ = lean_unbox(v_cleanupAnnotations_3471_);
v_whnfType_boxed_3479_ = lean_unbox(v_whnfType_3472_);
v_res_3480_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(v_type_3468_, v_maxFVars_x3f_3469_, v_k_3470_, v_cleanupAnnotations_boxed_3478_, v_whnfType_boxed_3479_, v___y_3473_, v___y_3474_, v___y_3475_, v___y_3476_);
lean_dec(v___y_3476_);
lean_dec_ref(v___y_3475_);
lean_dec(v___y_3474_);
lean_dec_ref(v___y_3473_);
return v_res_3480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0(lean_object* v_00_u03b1_3481_, lean_object* v_type_3482_, lean_object* v_maxFVars_x3f_3483_, lean_object* v_k_3484_, uint8_t v_cleanupAnnotations_3485_, uint8_t v_whnfType_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_){
_start:
{
lean_object* v___x_3492_; 
v___x_3492_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(v_type_3482_, v_maxFVars_x3f_3483_, v_k_3484_, v_cleanupAnnotations_3485_, v_whnfType_3486_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_);
return v___x_3492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___boxed(lean_object* v_00_u03b1_3493_, lean_object* v_type_3494_, lean_object* v_maxFVars_x3f_3495_, lean_object* v_k_3496_, lean_object* v_cleanupAnnotations_3497_, lean_object* v_whnfType_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_3504_; uint8_t v_whnfType_boxed_3505_; lean_object* v_res_3506_; 
v_cleanupAnnotations_boxed_3504_ = lean_unbox(v_cleanupAnnotations_3497_);
v_whnfType_boxed_3505_ = lean_unbox(v_whnfType_3498_);
v_res_3506_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0(v_00_u03b1_3493_, v_type_3494_, v_maxFVars_x3f_3495_, v_k_3496_, v_cleanupAnnotations_boxed_3504_, v_whnfType_boxed_3505_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_);
lean_dec(v___y_3502_);
lean_dec_ref(v___y_3501_);
lean_dec(v___y_3500_);
lean_dec_ref(v___y_3499_);
return v_res_3506_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0(lean_object* v_a_3507_, lean_object* v_type_3508_, lean_object* v_ctorVal_3509_, lean_object* v_us_3510_, lean_object* v_params_3511_, lean_object* v_type_3512_, lean_object* v_args1_3513_, lean_object* v_resultType_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_){
_start:
{
lean_object* v___x_3520_; lean_object* v___x_3521_; uint8_t v___x_3522_; lean_object* v___x_3523_; 
v___x_3520_ = lean_unsigned_to_nat(0u);
v___x_3521_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_3522_ = lean_expr_eqv(v_a_3507_, v_type_3508_);
v___x_3523_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2(v_ctorVal_3509_, v_us_3510_, v_params_3511_, v_args1_3513_, v_resultType_3514_, v___x_3520_, v_type_3512_, v___x_3521_, v___x_3521_, v___x_3522_, v___y_3515_, v___y_3516_, v___y_3517_, v___y_3518_);
return v___x_3523_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0___boxed(lean_object* v_a_3524_, lean_object* v_type_3525_, lean_object* v_ctorVal_3526_, lean_object* v_us_3527_, lean_object* v_params_3528_, lean_object* v_type_3529_, lean_object* v_args1_3530_, lean_object* v_resultType_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_){
_start:
{
lean_object* v_res_3537_; 
v_res_3537_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0(v_a_3524_, v_type_3525_, v_ctorVal_3526_, v_us_3527_, v_params_3528_, v_type_3529_, v_args1_3530_, v_resultType_3531_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3534_);
lean_dec(v___y_3533_);
lean_dec_ref(v___y_3532_);
lean_dec_ref(v_type_3525_);
lean_dec_ref(v_a_3524_);
return v_res_3537_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1(lean_object* v_a_3538_, lean_object* v_type_3539_, lean_object* v_ctorVal_3540_, lean_object* v_us_3541_, lean_object* v_params_3542_, lean_object* v_type_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_){
_start:
{
lean_object* v___f_3549_; uint8_t v___x_3550_; lean_object* v___x_3551_; 
lean_inc_ref(v_type_3543_);
v___f_3549_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__0___boxed), 13, 6);
lean_closure_set(v___f_3549_, 0, v_a_3538_);
lean_closure_set(v___f_3549_, 1, v_type_3539_);
lean_closure_set(v___f_3549_, 2, v_ctorVal_3540_);
lean_closure_set(v___f_3549_, 3, v_us_3541_);
lean_closure_set(v___f_3549_, 4, v_params_3542_);
lean_closure_set(v___f_3549_, 5, v_type_3543_);
v___x_3550_ = 0;
v___x_3551_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v_type_3543_, v___f_3549_, v___x_3550_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_);
return v___x_3551_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1___boxed(lean_object* v_a_3552_, lean_object* v_type_3553_, lean_object* v_ctorVal_3554_, lean_object* v_us_3555_, lean_object* v_params_3556_, lean_object* v_type_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_){
_start:
{
lean_object* v_res_3563_; 
v_res_3563_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1(v_a_3552_, v_type_3553_, v_ctorVal_3554_, v_us_3555_, v_params_3556_, v_type_3557_, v___y_3558_, v___y_3559_, v___y_3560_, v___y_3561_);
lean_dec(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec(v___y_3559_);
lean_dec_ref(v___y_3558_);
return v_res_3563_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor(lean_object* v_ctorVal_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_){
_start:
{
lean_object* v_toConstantVal_3570_; lean_object* v_numParams_3571_; lean_object* v_levelParams_3572_; lean_object* v_type_3573_; lean_object* v___x_3574_; lean_object* v_us_3575_; lean_object* v___x_3576_; 
v_toConstantVal_3570_ = lean_ctor_get(v_ctorVal_3564_, 0);
v_numParams_3571_ = lean_ctor_get(v_ctorVal_3564_, 3);
lean_inc(v_numParams_3571_);
v_levelParams_3572_ = lean_ctor_get(v_toConstantVal_3570_, 1);
v_type_3573_ = lean_ctor_get(v_toConstantVal_3570_, 2);
lean_inc_ref_n(v_type_3573_, 2);
v___x_3574_ = lean_box(0);
lean_inc(v_levelParams_3572_);
v_us_3575_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_3572_, v___x_3574_);
v___x_3576_ = l_Lean_Meta_elimOptParam(v_type_3573_, v_a_3567_, v_a_3568_);
if (lean_ptr_tag(v___x_3576_) == 0)
{
lean_object* v_a_3577_; lean_object* v___f_3578_; lean_object* v___x_3579_; uint8_t v___x_3580_; lean_object* v___x_3581_; 
v_a_3577_ = lean_ctor_get(v___x_3576_, 0);
lean_inc_n(v_a_3577_, 2);
lean_dec_ref_known(v___x_3576_, 1);
v___f_3578_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___lam__1___boxed), 11, 4);
lean_closure_set(v___f_3578_, 0, v_a_3577_);
lean_closure_set(v___f_3578_, 1, v_type_3573_);
lean_closure_set(v___f_3578_, 2, v_ctorVal_3564_);
lean_closure_set(v___f_3578_, 3, v_us_3575_);
v___x_3579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3579_, 0, v_numParams_3571_);
v___x_3580_ = 0;
v___x_3581_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_spec__0___redArg(v_a_3577_, v___x_3579_, v___f_3578_, v___x_3580_, v___x_3580_, v_a_3565_, v_a_3566_, v_a_3567_, v_a_3568_);
return v___x_3581_;
}
else
{
lean_object* v_a_3582_; lean_object* v___x_3584_; uint8_t v_isShared_3585_; uint8_t v_isSharedCheck_3589_; 
lean_dec(v_us_3575_);
lean_dec_ref(v_type_3573_);
lean_dec(v_numParams_3571_);
lean_dec_ref(v_ctorVal_3564_);
v_a_3582_ = lean_ctor_get(v___x_3576_, 0);
v_isSharedCheck_3589_ = !lean_is_exclusive(v___x_3576_);
if (v_isSharedCheck_3589_ == 0)
{
v___x_3584_ = v___x_3576_;
v_isShared_3585_ = v_isSharedCheck_3589_;
goto v_resetjp_3583_;
}
else
{
lean_inc(v_a_3582_);
lean_dec(v___x_3576_);
v___x_3584_ = lean_box(0);
v_isShared_3585_ = v_isSharedCheck_3589_;
goto v_resetjp_3583_;
}
v_resetjp_3583_:
{
lean_object* v___x_3587_; 
if (v_isShared_3585_ == 0)
{
v___x_3587_ = v___x_3584_;
goto v_reusejp_3586_;
}
else
{
lean_object* v_reuseFailAlloc_3588_; 
v_reuseFailAlloc_3588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3588_, 0, v_a_3582_);
v___x_3587_ = v_reuseFailAlloc_3588_;
goto v_reusejp_3586_;
}
v_reusejp_3586_:
{
return v___x_3587_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor___boxed(lean_object* v_ctorVal_3590_, lean_object* v_a_3591_, lean_object* v_a_3592_, lean_object* v_a_3593_, lean_object* v_a_3594_, lean_object* v_a_3595_){
_start:
{
lean_object* v_res_3596_; 
v_res_3596_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor(v_ctorVal_3590_, v_a_3591_, v_a_3592_, v_a_3593_, v_a_3594_);
lean_dec(v_a_3594_);
lean_dec_ref(v_a_3593_);
lean_dec(v_a_3592_);
lean_dec_ref(v_a_3591_);
return v_res_3596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0(lean_object* v_name_3597_, lean_object* v_decl_3598_, lean_object* v_ref_3599_){
_start:
{
lean_object* v_defValue_3601_; lean_object* v_descr_3602_; lean_object* v_deprecation_x3f_3603_; lean_object* v___x_3604_; uint8_t v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; 
v_defValue_3601_ = lean_ctor_get(v_decl_3598_, 0);
v_descr_3602_ = lean_ctor_get(v_decl_3598_, 1);
v_deprecation_x3f_3603_ = lean_ctor_get(v_decl_3598_, 2);
v___x_3604_ = lean_alloc_ctor(1, 0, 1);
v___x_3605_ = lean_unbox(v_defValue_3601_);
lean_ctor_set_uint8(v___x_3604_, 0, v___x_3605_);
lean_inc(v_deprecation_x3f_3603_);
lean_inc_ref(v_descr_3602_);
lean_inc_n(v_name_3597_, 2);
v___x_3606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3606_, 0, v_name_3597_);
lean_ctor_set(v___x_3606_, 1, v_ref_3599_);
lean_ctor_set(v___x_3606_, 2, v___x_3604_);
lean_ctor_set(v___x_3606_, 3, v_descr_3602_);
lean_ctor_set(v___x_3606_, 4, v_deprecation_x3f_3603_);
v___x_3607_ = lean_register_option(v_name_3597_, v___x_3606_);
if (lean_ptr_tag(v___x_3607_) == 0)
{
lean_object* v___x_3609_; uint8_t v_isShared_3610_; uint8_t v_isSharedCheck_3615_; 
v_isSharedCheck_3615_ = !lean_is_exclusive(v___x_3607_);
if (v_isSharedCheck_3615_ == 0)
{
lean_object* v_unused_3616_; 
v_unused_3616_ = lean_ctor_get(v___x_3607_, 0);
lean_dec(v_unused_3616_);
v___x_3609_ = v___x_3607_;
v_isShared_3610_ = v_isSharedCheck_3615_;
goto v_resetjp_3608_;
}
else
{
lean_dec(v___x_3607_);
v___x_3609_ = lean_box(0);
v_isShared_3610_ = v_isSharedCheck_3615_;
goto v_resetjp_3608_;
}
v_resetjp_3608_:
{
lean_object* v___x_3611_; lean_object* v___x_3613_; 
lean_inc(v_defValue_3601_);
v___x_3611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3611_, 0, v_name_3597_);
lean_ctor_set(v___x_3611_, 1, v_defValue_3601_);
if (v_isShared_3610_ == 0)
{
lean_ctor_set(v___x_3609_, 0, v___x_3611_);
v___x_3613_ = v___x_3609_;
goto v_reusejp_3612_;
}
else
{
lean_object* v_reuseFailAlloc_3614_; 
v_reuseFailAlloc_3614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3614_, 0, v___x_3611_);
v___x_3613_ = v_reuseFailAlloc_3614_;
goto v_reusejp_3612_;
}
v_reusejp_3612_:
{
return v___x_3613_;
}
}
}
else
{
lean_object* v_a_3617_; lean_object* v___x_3619_; uint8_t v_isShared_3620_; uint8_t v_isSharedCheck_3624_; 
lean_dec(v_name_3597_);
v_a_3617_ = lean_ctor_get(v___x_3607_, 0);
v_isSharedCheck_3624_ = !lean_is_exclusive(v___x_3607_);
if (v_isSharedCheck_3624_ == 0)
{
v___x_3619_ = v___x_3607_;
v_isShared_3620_ = v_isSharedCheck_3624_;
goto v_resetjp_3618_;
}
else
{
lean_inc(v_a_3617_);
lean_dec(v___x_3607_);
v___x_3619_ = lean_box(0);
v_isShared_3620_ = v_isSharedCheck_3624_;
goto v_resetjp_3618_;
}
v_resetjp_3618_:
{
lean_object* v___x_3622_; 
if (v_isShared_3620_ == 0)
{
v___x_3622_ = v___x_3619_;
goto v_reusejp_3621_;
}
else
{
lean_object* v_reuseFailAlloc_3623_; 
v_reuseFailAlloc_3623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3623_, 0, v_a_3617_);
v___x_3622_ = v_reuseFailAlloc_3623_;
goto v_reusejp_3621_;
}
v_reusejp_3621_:
{
return v___x_3622_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_3625_, lean_object* v_decl_3626_, lean_object* v_ref_3627_, lean_object* v_a_3628_){
_start:
{
lean_object* v_res_3629_; 
v_res_3629_ = l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0(v_name_3625_, v_decl_3626_, v_ref_3627_);
lean_dec_ref(v_decl_3626_);
return v_res_3629_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; 
v___x_3644_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_));
v___x_3645_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_));
v___x_3646_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_));
v___x_3647_ = l_Lean_Option_register___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4__spec__0(v___x_3644_, v___x_3645_, v___x_3646_);
return v___x_3647_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4____boxed(lean_object* v_a_3648_){
_start:
{
lean_object* v_res_3649_; 
v_res_3649_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4151801446____hygCtx___hyg_4_();
return v_res_3649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(lean_object* v_lctx_3650_, lean_object* v_localInsts_3651_, lean_object* v_x_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_){
_start:
{
lean_object* v___x_3658_; 
v___x_3658_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_3650_, v_localInsts_3651_, v_x_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_);
if (lean_ptr_tag(v___x_3658_) == 0)
{
lean_object* v_a_3659_; lean_object* v___x_3661_; uint8_t v_isShared_3662_; uint8_t v_isSharedCheck_3666_; 
v_a_3659_ = lean_ctor_get(v___x_3658_, 0);
v_isSharedCheck_3666_ = !lean_is_exclusive(v___x_3658_);
if (v_isSharedCheck_3666_ == 0)
{
v___x_3661_ = v___x_3658_;
v_isShared_3662_ = v_isSharedCheck_3666_;
goto v_resetjp_3660_;
}
else
{
lean_inc(v_a_3659_);
lean_dec(v___x_3658_);
v___x_3661_ = lean_box(0);
v_isShared_3662_ = v_isSharedCheck_3666_;
goto v_resetjp_3660_;
}
v_resetjp_3660_:
{
lean_object* v___x_3664_; 
if (v_isShared_3662_ == 0)
{
v___x_3664_ = v___x_3661_;
goto v_reusejp_3663_;
}
else
{
lean_object* v_reuseFailAlloc_3665_; 
v_reuseFailAlloc_3665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3665_, 0, v_a_3659_);
v___x_3664_ = v_reuseFailAlloc_3665_;
goto v_reusejp_3663_;
}
v_reusejp_3663_:
{
return v___x_3664_;
}
}
}
else
{
lean_object* v_a_3667_; lean_object* v___x_3669_; uint8_t v_isShared_3670_; uint8_t v_isSharedCheck_3674_; 
v_a_3667_ = lean_ctor_get(v___x_3658_, 0);
v_isSharedCheck_3674_ = !lean_is_exclusive(v___x_3658_);
if (v_isSharedCheck_3674_ == 0)
{
v___x_3669_ = v___x_3658_;
v_isShared_3670_ = v_isSharedCheck_3674_;
goto v_resetjp_3668_;
}
else
{
lean_inc(v_a_3667_);
lean_dec(v___x_3658_);
v___x_3669_ = lean_box(0);
v_isShared_3670_ = v_isSharedCheck_3674_;
goto v_resetjp_3668_;
}
v_resetjp_3668_:
{
lean_object* v___x_3672_; 
if (v_isShared_3670_ == 0)
{
v___x_3672_ = v___x_3669_;
goto v_reusejp_3671_;
}
else
{
lean_object* v_reuseFailAlloc_3673_; 
v_reuseFailAlloc_3673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3673_, 0, v_a_3667_);
v___x_3672_ = v_reuseFailAlloc_3673_;
goto v_reusejp_3671_;
}
v_reusejp_3671_:
{
return v___x_3672_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg___boxed(lean_object* v_lctx_3675_, lean_object* v_localInsts_3676_, lean_object* v_x_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_, lean_object* v___y_3682_){
_start:
{
lean_object* v_res_3683_; 
v_res_3683_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v_lctx_3675_, v_localInsts_3676_, v_x_3677_, v___y_3678_, v___y_3679_, v___y_3680_, v___y_3681_);
lean_dec(v___y_3681_);
lean_dec_ref(v___y_3680_);
lean_dec(v___y_3679_);
lean_dec_ref(v___y_3678_);
return v_res_3683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5(lean_object* v_00_u03b1_3684_, lean_object* v_lctx_3685_, lean_object* v_localInsts_3686_, lean_object* v_x_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_){
_start:
{
lean_object* v___x_3693_; 
v___x_3693_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v_lctx_3685_, v_localInsts_3686_, v_x_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_);
return v___x_3693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___boxed(lean_object* v_00_u03b1_3694_, lean_object* v_lctx_3695_, lean_object* v_localInsts_3696_, lean_object* v_x_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_, lean_object* v___y_3700_, lean_object* v___y_3701_, lean_object* v___y_3702_){
_start:
{
lean_object* v_res_3703_; 
v_res_3703_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5(v_00_u03b1_3694_, v_lctx_3695_, v_localInsts_3696_, v_x_3697_, v___y_3698_, v___y_3699_, v___y_3700_, v___y_3701_);
lean_dec(v___y_3701_);
lean_dec_ref(v___y_3700_);
lean_dec(v___y_3699_);
lean_dec_ref(v___y_3698_);
return v_res_3703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__0(lean_object* v_declName_3704_, lean_object* v_x_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_){
_start:
{
lean_object* v___x_3711_; lean_object* v___x_3712_; 
v___x_3711_ = l_Lean_MessageData_ofName(v_declName_3704_);
v___x_3712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3712_, 0, v___x_3711_);
return v___x_3712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__0___boxed(lean_object* v_declName_3713_, lean_object* v_x_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_){
_start:
{
lean_object* v_res_3720_; 
v_res_3720_ = l_Lean_Meta_mkInjectiveTheorems___lam__0(v_declName_3713_, v_x_3714_, v___y_3715_, v___y_3716_, v___y_3717_, v___y_3718_);
lean_dec(v___y_3718_);
lean_dec_ref(v___y_3717_);
lean_dec(v___y_3716_);
lean_dec_ref(v___y_3715_);
lean_dec_ref(v_x_3714_);
return v_res_3720_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_3721_; 
v___x_3721_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_3721_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_3722_; lean_object* v___x_3723_; 
v___x_3722_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_3723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3723_, 0, v___x_3722_);
return v___x_3723_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg(){
_start:
{
lean_object* v___x_3725_; 
v___x_3725_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__1);
return v___x_3725_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___boxed(lean_object* v___dummy_3726_){
_start:
{
lean_object* v_res_3727_; 
v_res_3727_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg();
return v_res_3727_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_3728_; lean_object* v___x_3729_; 
v___x_3728_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_3729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3729_, 0, v___x_3728_);
return v___x_3729_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg(){
_start:
{
lean_object* v___x_3731_; 
v___x_3731_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___closed__0);
return v___x_3731_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg___boxed(lean_object* v___dummy_3732_){
_start:
{
lean_object* v_res_3733_; 
v_res_3733_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg();
return v_res_3733_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(lean_object* v___y_3734_, uint8_t v_isExporting_3735_, lean_object* v___x_3736_, lean_object* v___y_3737_, lean_object* v___x_3738_, lean_object* v_a_x3f_3739_){
_start:
{
lean_object* v___x_3741_; lean_object* v_env_3742_; lean_object* v_nextMacroScope_3743_; lean_object* v_ngen_3744_; lean_object* v_auxDeclNGen_3745_; lean_object* v_traceState_3746_; lean_object* v_recordedDeps_3747_; lean_object* v_messages_3748_; lean_object* v_infoState_3749_; lean_object* v_snapshotTasks_3750_; lean_object* v___x_3752_; uint8_t v_isShared_3753_; uint8_t v_isSharedCheck_3775_; 
v___x_3741_ = lean_st_ref_take(v___y_3734_);
v_env_3742_ = lean_ctor_get(v___x_3741_, 0);
v_nextMacroScope_3743_ = lean_ctor_get(v___x_3741_, 1);
v_ngen_3744_ = lean_ctor_get(v___x_3741_, 2);
v_auxDeclNGen_3745_ = lean_ctor_get(v___x_3741_, 3);
v_traceState_3746_ = lean_ctor_get(v___x_3741_, 4);
v_recordedDeps_3747_ = lean_ctor_get(v___x_3741_, 6);
v_messages_3748_ = lean_ctor_get(v___x_3741_, 7);
v_infoState_3749_ = lean_ctor_get(v___x_3741_, 8);
v_snapshotTasks_3750_ = lean_ctor_get(v___x_3741_, 9);
v_isSharedCheck_3775_ = !lean_is_exclusive(v___x_3741_);
if (v_isSharedCheck_3775_ == 0)
{
lean_object* v_unused_3776_; 
v_unused_3776_ = lean_ctor_get(v___x_3741_, 5);
lean_dec(v_unused_3776_);
v___x_3752_ = v___x_3741_;
v_isShared_3753_ = v_isSharedCheck_3775_;
goto v_resetjp_3751_;
}
else
{
lean_inc(v_snapshotTasks_3750_);
lean_inc(v_infoState_3749_);
lean_inc(v_messages_3748_);
lean_inc(v_recordedDeps_3747_);
lean_inc(v_traceState_3746_);
lean_inc(v_auxDeclNGen_3745_);
lean_inc(v_ngen_3744_);
lean_inc(v_nextMacroScope_3743_);
lean_inc(v_env_3742_);
lean_dec(v___x_3741_);
v___x_3752_ = lean_box(0);
v_isShared_3753_ = v_isSharedCheck_3775_;
goto v_resetjp_3751_;
}
v_resetjp_3751_:
{
lean_object* v___x_3754_; lean_object* v___x_3756_; 
v___x_3754_ = l_Lean_Environment_setExporting(v_env_3742_, v_isExporting_3735_);
if (v_isShared_3753_ == 0)
{
lean_ctor_set(v___x_3752_, 5, v___x_3736_);
lean_ctor_set(v___x_3752_, 0, v___x_3754_);
v___x_3756_ = v___x_3752_;
goto v_reusejp_3755_;
}
else
{
lean_object* v_reuseFailAlloc_3774_; 
v_reuseFailAlloc_3774_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3774_, 0, v___x_3754_);
lean_ctor_set(v_reuseFailAlloc_3774_, 1, v_nextMacroScope_3743_);
lean_ctor_set(v_reuseFailAlloc_3774_, 2, v_ngen_3744_);
lean_ctor_set(v_reuseFailAlloc_3774_, 3, v_auxDeclNGen_3745_);
lean_ctor_set(v_reuseFailAlloc_3774_, 4, v_traceState_3746_);
lean_ctor_set(v_reuseFailAlloc_3774_, 5, v___x_3736_);
lean_ctor_set(v_reuseFailAlloc_3774_, 6, v_recordedDeps_3747_);
lean_ctor_set(v_reuseFailAlloc_3774_, 7, v_messages_3748_);
lean_ctor_set(v_reuseFailAlloc_3774_, 8, v_infoState_3749_);
lean_ctor_set(v_reuseFailAlloc_3774_, 9, v_snapshotTasks_3750_);
v___x_3756_ = v_reuseFailAlloc_3774_;
goto v_reusejp_3755_;
}
v_reusejp_3755_:
{
lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v_mctx_3759_; lean_object* v_zetaDeltaFVarIds_3760_; lean_object* v_postponed_3761_; lean_object* v_diag_3762_; lean_object* v___x_3764_; uint8_t v_isShared_3765_; uint8_t v_isSharedCheck_3772_; 
v___x_3757_ = lean_st_ref_put(v___y_3734_, v___x_3756_);
v___x_3758_ = lean_st_ref_take(v___y_3737_);
v_mctx_3759_ = lean_ctor_get(v___x_3758_, 0);
v_zetaDeltaFVarIds_3760_ = lean_ctor_get(v___x_3758_, 2);
v_postponed_3761_ = lean_ctor_get(v___x_3758_, 3);
v_diag_3762_ = lean_ctor_get(v___x_3758_, 4);
v_isSharedCheck_3772_ = !lean_is_exclusive(v___x_3758_);
if (v_isSharedCheck_3772_ == 0)
{
lean_object* v_unused_3773_; 
v_unused_3773_ = lean_ctor_get(v___x_3758_, 1);
lean_dec(v_unused_3773_);
v___x_3764_ = v___x_3758_;
v_isShared_3765_ = v_isSharedCheck_3772_;
goto v_resetjp_3763_;
}
else
{
lean_inc(v_diag_3762_);
lean_inc(v_postponed_3761_);
lean_inc(v_zetaDeltaFVarIds_3760_);
lean_inc(v_mctx_3759_);
lean_dec(v___x_3758_);
v___x_3764_ = lean_box(0);
v_isShared_3765_ = v_isSharedCheck_3772_;
goto v_resetjp_3763_;
}
v_resetjp_3763_:
{
lean_object* v___x_3766_; lean_object* v___x_3768_; 
v___x_3766_ = lean_box(0);
if (v_isShared_3765_ == 0)
{
lean_ctor_set(v___x_3764_, 1, v___x_3738_);
v___x_3768_ = v___x_3764_;
goto v_reusejp_3767_;
}
else
{
lean_object* v_reuseFailAlloc_3771_; 
v_reuseFailAlloc_3771_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3771_, 0, v_mctx_3759_);
lean_ctor_set(v_reuseFailAlloc_3771_, 1, v___x_3738_);
lean_ctor_set(v_reuseFailAlloc_3771_, 2, v_zetaDeltaFVarIds_3760_);
lean_ctor_set(v_reuseFailAlloc_3771_, 3, v_postponed_3761_);
lean_ctor_set(v_reuseFailAlloc_3771_, 4, v_diag_3762_);
v___x_3768_ = v_reuseFailAlloc_3771_;
goto v_reusejp_3767_;
}
v_reusejp_3767_:
{
lean_object* v___x_3769_; lean_object* v___x_3770_; 
v___x_3769_ = lean_st_ref_put(v___y_3737_, v___x_3768_);
v___x_3770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3770_, 0, v___x_3766_);
return v___x_3770_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0___boxed(lean_object* v___y_3777_, lean_object* v_isExporting_3778_, lean_object* v___x_3779_, lean_object* v___y_3780_, lean_object* v___x_3781_, lean_object* v_a_x3f_3782_, lean_object* v___y_3783_){
_start:
{
uint8_t v_isExporting_boxed_3784_; lean_object* v_res_3785_; 
v_isExporting_boxed_3784_ = lean_unbox(v_isExporting_3778_);
v_res_3785_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(v___y_3777_, v_isExporting_boxed_3784_, v___x_3779_, v___y_3780_, v___x_3781_, v_a_x3f_3782_);
lean_dec(v_a_x3f_3782_);
lean_dec(v___y_3780_);
lean_dec(v___y_3777_);
return v_res_3785_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_3786_; lean_object* v___x_3787_; 
v___x_3786_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_3787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3787_, 0, v___x_3786_);
return v___x_3787_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_3788_; lean_object* v___x_3789_; 
v___x_3788_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3789_, 0, v___x_3788_);
lean_ctor_set(v___x_3789_, 1, v___x_3788_);
return v___x_3789_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_3790_; 
v___x_3790_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg();
return v___x_3790_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_3791_; lean_object* v___x_3792_; 
v___x_3791_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3792_, 0, v___x_3791_);
lean_ctor_set(v___x_3792_, 1, v___x_3791_);
return v___x_3792_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; 
v___x_3793_ = lean_unsigned_to_nat(0u);
v___x_3794_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3795_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3795_, 0, v___x_3794_);
lean_ctor_set(v___x_3795_, 1, v___x_3794_);
lean_ctor_set(v___x_3795_, 2, v___x_3793_);
return v___x_3795_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_3796_; 
v___x_3796_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6___redArg();
return v___x_3796_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6(void){
_start:
{
lean_object* v___x_3797_; lean_object* v___x_3798_; 
v___x_3797_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
v___x_3798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3798_, 0, v___x_3797_);
lean_ctor_set(v___x_3798_, 1, v___x_3797_);
return v___x_3798_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7(void){
_start:
{
lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; 
v___x_3799_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
v___x_3800_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6);
v___x_3801_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__4);
v___x_3802_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__3);
v___x_3803_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__0);
v___x_3804_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
v___x_3805_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3805_, 0, v___x_3804_);
lean_ctor_set(v___x_3805_, 1, v___x_3803_);
lean_ctor_set(v___x_3805_, 2, v___x_3802_);
lean_ctor_set(v___x_3805_, 3, v___x_3803_);
lean_ctor_set(v___x_3805_, 4, v___x_3803_);
lean_ctor_set(v___x_3805_, 5, v___x_3803_);
lean_ctor_set(v___x_3805_, 6, v___x_3801_);
lean_ctor_set(v___x_3805_, 7, v___x_3800_);
lean_ctor_set(v___x_3805_, 8, v___x_3799_);
return v___x_3805_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(lean_object* v_x_3806_, uint8_t v_isExporting_3807_, lean_object* v___y_3808_, lean_object* v___y_3809_, lean_object* v___y_3810_, lean_object* v___y_3811_){
_start:
{
lean_object* v___x_3813_; lean_object* v_env_3814_; lean_object* v___x_3815_; uint8_t v_isModule_3816_; 
v___x_3813_ = lean_st_ref_get(v___y_3811_);
v_env_3814_ = lean_ctor_get(v___x_3813_, 0);
lean_inc_ref(v_env_3814_);
lean_dec(v___x_3813_);
v___x_3815_ = l_Lean_Environment_header(v_env_3814_);
v_isModule_3816_ = lean_ctor_get_uint8(v___x_3815_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_3815_);
if (v_isModule_3816_ == 0)
{
lean_object* v___x_3817_; 
lean_dec_ref(v_env_3814_);
lean_inc(v___y_3811_);
lean_inc_ref(v___y_3810_);
lean_inc(v___y_3809_);
lean_inc_ref(v___y_3808_);
v___x_3817_ = lean_apply_5(v_x_3806_, v___y_3808_, v___y_3809_, v___y_3810_, v___y_3811_, lean_box(0));
return v___x_3817_;
}
else
{
uint8_t v_isExporting_3818_; 
v_isExporting_3818_ = lean_ctor_get_uint8(v_env_3814_, sizeof(void*)*13);
lean_dec_ref(v_env_3814_);
if (v_isExporting_3807_ == 0)
{
if (v_isExporting_3818_ == 0)
{
lean_object* v___x_3885_; 
lean_inc(v___y_3811_);
lean_inc_ref(v___y_3810_);
lean_inc(v___y_3809_);
lean_inc_ref(v___y_3808_);
v___x_3885_ = lean_apply_5(v_x_3806_, v___y_3808_, v___y_3809_, v___y_3810_, v___y_3811_, lean_box(0));
return v___x_3885_;
}
else
{
goto v___jp_3819_;
}
}
else
{
if (v_isExporting_3818_ == 0)
{
goto v___jp_3819_;
}
else
{
lean_object* v___x_3886_; 
lean_inc(v___y_3811_);
lean_inc_ref(v___y_3810_);
lean_inc(v___y_3809_);
lean_inc_ref(v___y_3808_);
v___x_3886_ = lean_apply_5(v_x_3806_, v___y_3808_, v___y_3809_, v___y_3810_, v___y_3811_, lean_box(0));
return v___x_3886_;
}
}
v___jp_3819_:
{
lean_object* v___x_3820_; lean_object* v_env_3821_; lean_object* v_nextMacroScope_3822_; lean_object* v_ngen_3823_; lean_object* v_auxDeclNGen_3824_; lean_object* v_traceState_3825_; lean_object* v_recordedDeps_3826_; lean_object* v_messages_3827_; lean_object* v_infoState_3828_; lean_object* v_snapshotTasks_3829_; lean_object* v___x_3831_; uint8_t v_isShared_3832_; uint8_t v_isSharedCheck_3883_; 
v___x_3820_ = lean_st_ref_take(v___y_3811_);
v_env_3821_ = lean_ctor_get(v___x_3820_, 0);
v_nextMacroScope_3822_ = lean_ctor_get(v___x_3820_, 1);
v_ngen_3823_ = lean_ctor_get(v___x_3820_, 2);
v_auxDeclNGen_3824_ = lean_ctor_get(v___x_3820_, 3);
v_traceState_3825_ = lean_ctor_get(v___x_3820_, 4);
v_recordedDeps_3826_ = lean_ctor_get(v___x_3820_, 6);
v_messages_3827_ = lean_ctor_get(v___x_3820_, 7);
v_infoState_3828_ = lean_ctor_get(v___x_3820_, 8);
v_snapshotTasks_3829_ = lean_ctor_get(v___x_3820_, 9);
v_isSharedCheck_3883_ = !lean_is_exclusive(v___x_3820_);
if (v_isSharedCheck_3883_ == 0)
{
lean_object* v_unused_3884_; 
v_unused_3884_ = lean_ctor_get(v___x_3820_, 5);
lean_dec(v_unused_3884_);
v___x_3831_ = v___x_3820_;
v_isShared_3832_ = v_isSharedCheck_3883_;
goto v_resetjp_3830_;
}
else
{
lean_inc(v_snapshotTasks_3829_);
lean_inc(v_infoState_3828_);
lean_inc(v_messages_3827_);
lean_inc(v_recordedDeps_3826_);
lean_inc(v_traceState_3825_);
lean_inc(v_auxDeclNGen_3824_);
lean_inc(v_ngen_3823_);
lean_inc(v_nextMacroScope_3822_);
lean_inc(v_env_3821_);
lean_dec(v___x_3820_);
v___x_3831_ = lean_box(0);
v_isShared_3832_ = v_isSharedCheck_3883_;
goto v_resetjp_3830_;
}
v_resetjp_3830_:
{
lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3836_; 
v___x_3833_ = l_Lean_Environment_setExporting(v_env_3821_, v_isExporting_3807_);
v___x_3834_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__1);
if (v_isShared_3832_ == 0)
{
lean_ctor_set(v___x_3831_, 5, v___x_3834_);
lean_ctor_set(v___x_3831_, 0, v___x_3833_);
v___x_3836_ = v___x_3831_;
goto v_reusejp_3835_;
}
else
{
lean_object* v_reuseFailAlloc_3882_; 
v_reuseFailAlloc_3882_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3882_, 0, v___x_3833_);
lean_ctor_set(v_reuseFailAlloc_3882_, 1, v_nextMacroScope_3822_);
lean_ctor_set(v_reuseFailAlloc_3882_, 2, v_ngen_3823_);
lean_ctor_set(v_reuseFailAlloc_3882_, 3, v_auxDeclNGen_3824_);
lean_ctor_set(v_reuseFailAlloc_3882_, 4, v_traceState_3825_);
lean_ctor_set(v_reuseFailAlloc_3882_, 5, v___x_3834_);
lean_ctor_set(v_reuseFailAlloc_3882_, 6, v_recordedDeps_3826_);
lean_ctor_set(v_reuseFailAlloc_3882_, 7, v_messages_3827_);
lean_ctor_set(v_reuseFailAlloc_3882_, 8, v_infoState_3828_);
lean_ctor_set(v_reuseFailAlloc_3882_, 9, v_snapshotTasks_3829_);
v___x_3836_ = v_reuseFailAlloc_3882_;
goto v_reusejp_3835_;
}
v_reusejp_3835_:
{
lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v_mctx_3839_; lean_object* v_zetaDeltaFVarIds_3840_; lean_object* v_postponed_3841_; lean_object* v_diag_3842_; lean_object* v___x_3844_; uint8_t v_isShared_3845_; uint8_t v_isSharedCheck_3880_; 
v___x_3837_ = lean_st_ref_put(v___y_3811_, v___x_3836_);
v___x_3838_ = lean_st_ref_take(v___y_3809_);
v_mctx_3839_ = lean_ctor_get(v___x_3838_, 0);
v_zetaDeltaFVarIds_3840_ = lean_ctor_get(v___x_3838_, 2);
v_postponed_3841_ = lean_ctor_get(v___x_3838_, 3);
v_diag_3842_ = lean_ctor_get(v___x_3838_, 4);
v_isSharedCheck_3880_ = !lean_is_exclusive(v___x_3838_);
if (v_isSharedCheck_3880_ == 0)
{
lean_object* v_unused_3881_; 
v_unused_3881_ = lean_ctor_get(v___x_3838_, 1);
lean_dec(v_unused_3881_);
v___x_3844_ = v___x_3838_;
v_isShared_3845_ = v_isSharedCheck_3880_;
goto v_resetjp_3843_;
}
else
{
lean_inc(v_diag_3842_);
lean_inc(v_postponed_3841_);
lean_inc(v_zetaDeltaFVarIds_3840_);
lean_inc(v_mctx_3839_);
lean_dec(v___x_3838_);
v___x_3844_ = lean_box(0);
v_isShared_3845_ = v_isSharedCheck_3880_;
goto v_resetjp_3843_;
}
v_resetjp_3843_:
{
lean_object* v___x_3846_; lean_object* v___x_3848_; 
v___x_3846_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__7);
if (v_isShared_3845_ == 0)
{
lean_ctor_set(v___x_3844_, 1, v___x_3846_);
v___x_3848_ = v___x_3844_;
goto v_reusejp_3847_;
}
else
{
lean_object* v_reuseFailAlloc_3879_; 
v_reuseFailAlloc_3879_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3879_, 0, v_mctx_3839_);
lean_ctor_set(v_reuseFailAlloc_3879_, 1, v___x_3846_);
lean_ctor_set(v_reuseFailAlloc_3879_, 2, v_zetaDeltaFVarIds_3840_);
lean_ctor_set(v_reuseFailAlloc_3879_, 3, v_postponed_3841_);
lean_ctor_set(v_reuseFailAlloc_3879_, 4, v_diag_3842_);
v___x_3848_ = v_reuseFailAlloc_3879_;
goto v_reusejp_3847_;
}
v_reusejp_3847_:
{
lean_object* v___x_3849_; lean_object* v_r_3850_; 
v___x_3849_ = lean_st_ref_put(v___y_3809_, v___x_3848_);
lean_inc(v___y_3811_);
lean_inc_ref(v___y_3810_);
lean_inc(v___y_3809_);
lean_inc_ref(v___y_3808_);
v_r_3850_ = lean_apply_5(v_x_3806_, v___y_3808_, v___y_3809_, v___y_3810_, v___y_3811_, lean_box(0));
if (lean_ptr_tag(v_r_3850_) == 0)
{
lean_object* v_a_3851_; lean_object* v___x_3853_; uint8_t v_isShared_3854_; uint8_t v_isSharedCheck_3867_; 
v_a_3851_ = lean_ctor_get(v_r_3850_, 0);
v_isSharedCheck_3867_ = !lean_is_exclusive(v_r_3850_);
if (v_isSharedCheck_3867_ == 0)
{
v___x_3853_ = v_r_3850_;
v_isShared_3854_ = v_isSharedCheck_3867_;
goto v_resetjp_3852_;
}
else
{
lean_inc(v_a_3851_);
lean_dec(v_r_3850_);
v___x_3853_ = lean_box(0);
v_isShared_3854_ = v_isSharedCheck_3867_;
goto v_resetjp_3852_;
}
v_resetjp_3852_:
{
lean_object* v___x_3856_; 
lean_inc(v_a_3851_);
if (v_isShared_3854_ == 0)
{
lean_ctor_set_tag(v___x_3853_, 1);
v___x_3856_ = v___x_3853_;
goto v_reusejp_3855_;
}
else
{
lean_object* v_reuseFailAlloc_3866_; 
v_reuseFailAlloc_3866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3866_, 0, v_a_3851_);
v___x_3856_ = v_reuseFailAlloc_3866_;
goto v_reusejp_3855_;
}
v_reusejp_3855_:
{
lean_object* v___x_3857_; lean_object* v___x_3859_; uint8_t v_isShared_3860_; uint8_t v_isSharedCheck_3864_; 
v___x_3857_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(v___y_3811_, v_isExporting_3818_, v___x_3834_, v___y_3809_, v___x_3846_, v___x_3856_);
lean_dec_ref(v___x_3856_);
v_isSharedCheck_3864_ = !lean_is_exclusive(v___x_3857_);
if (v_isSharedCheck_3864_ == 0)
{
lean_object* v_unused_3865_; 
v_unused_3865_ = lean_ctor_get(v___x_3857_, 0);
lean_dec(v_unused_3865_);
v___x_3859_ = v___x_3857_;
v_isShared_3860_ = v_isSharedCheck_3864_;
goto v_resetjp_3858_;
}
else
{
lean_dec(v___x_3857_);
v___x_3859_ = lean_box(0);
v_isShared_3860_ = v_isSharedCheck_3864_;
goto v_resetjp_3858_;
}
v_resetjp_3858_:
{
lean_object* v___x_3862_; 
if (v_isShared_3860_ == 0)
{
lean_ctor_set(v___x_3859_, 0, v_a_3851_);
v___x_3862_ = v___x_3859_;
goto v_reusejp_3861_;
}
else
{
lean_object* v_reuseFailAlloc_3863_; 
v_reuseFailAlloc_3863_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3863_, 0, v_a_3851_);
v___x_3862_ = v_reuseFailAlloc_3863_;
goto v_reusejp_3861_;
}
v_reusejp_3861_:
{
return v___x_3862_;
}
}
}
}
}
else
{
lean_object* v_a_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3872_; uint8_t v_isShared_3873_; uint8_t v_isSharedCheck_3877_; 
v_a_3868_ = lean_ctor_get(v_r_3850_, 0);
lean_inc(v_a_3868_);
lean_dec_ref_known(v_r_3850_, 1);
v___x_3869_ = lean_box(0);
v___x_3870_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___lam__0(v___y_3811_, v_isExporting_3818_, v___x_3834_, v___y_3809_, v___x_3846_, v___x_3869_);
v_isSharedCheck_3877_ = !lean_is_exclusive(v___x_3870_);
if (v_isSharedCheck_3877_ == 0)
{
lean_object* v_unused_3878_; 
v_unused_3878_ = lean_ctor_get(v___x_3870_, 0);
lean_dec(v_unused_3878_);
v___x_3872_ = v___x_3870_;
v_isShared_3873_ = v_isSharedCheck_3877_;
goto v_resetjp_3871_;
}
else
{
lean_dec(v___x_3870_);
v___x_3872_ = lean_box(0);
v_isShared_3873_ = v_isSharedCheck_3877_;
goto v_resetjp_3871_;
}
v_resetjp_3871_:
{
lean_object* v___x_3875_; 
if (v_isShared_3873_ == 0)
{
lean_ctor_set_tag(v___x_3872_, 1);
lean_ctor_set(v___x_3872_, 0, v_a_3868_);
v___x_3875_ = v___x_3872_;
goto v_reusejp_3874_;
}
else
{
lean_object* v_reuseFailAlloc_3876_; 
v_reuseFailAlloc_3876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3876_, 0, v_a_3868_);
v___x_3875_ = v_reuseFailAlloc_3876_;
goto v_reusejp_3874_;
}
v_reusejp_3874_:
{
return v___x_3875_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___boxed(lean_object* v_x_3887_, lean_object* v_isExporting_3888_, lean_object* v___y_3889_, lean_object* v___y_3890_, lean_object* v___y_3891_, lean_object* v___y_3892_, lean_object* v___y_3893_){
_start:
{
uint8_t v_isExporting_boxed_3894_; lean_object* v_res_3895_; 
v_isExporting_boxed_3894_ = lean_unbox(v_isExporting_3888_);
v_res_3895_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(v_x_3887_, v_isExporting_boxed_3894_, v___y_3889_, v___y_3890_, v___y_3891_, v___y_3892_);
lean_dec(v___y_3892_);
lean_dec_ref(v___y_3891_);
lean_dec(v___y_3890_);
lean_dec_ref(v___y_3889_);
return v_res_3895_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_3896_; 
v___x_3896_ = l_instMonadEIO___redArg();
return v___x_3896_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3(lean_object* v_msg_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_){
_start:
{
lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v_toApplicative_3909_; lean_object* v___x_3911_; uint8_t v_isShared_3912_; uint8_t v_isSharedCheck_3970_; 
v___x_3907_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__0);
v___x_3908_ = l_StateRefT_x27_instMonad___redArg(v___x_3907_);
v_toApplicative_3909_ = lean_ctor_get(v___x_3908_, 0);
v_isSharedCheck_3970_ = !lean_is_exclusive(v___x_3908_);
if (v_isSharedCheck_3970_ == 0)
{
lean_object* v_unused_3971_; 
v_unused_3971_ = lean_ctor_get(v___x_3908_, 1);
lean_dec(v_unused_3971_);
v___x_3911_ = v___x_3908_;
v_isShared_3912_ = v_isSharedCheck_3970_;
goto v_resetjp_3910_;
}
else
{
lean_inc(v_toApplicative_3909_);
lean_dec(v___x_3908_);
v___x_3911_ = lean_box(0);
v_isShared_3912_ = v_isSharedCheck_3970_;
goto v_resetjp_3910_;
}
v_resetjp_3910_:
{
lean_object* v_toFunctor_3913_; lean_object* v_toSeq_3914_; lean_object* v_toSeqLeft_3915_; lean_object* v_toSeqRight_3916_; lean_object* v___x_3918_; uint8_t v_isShared_3919_; uint8_t v_isSharedCheck_3968_; 
v_toFunctor_3913_ = lean_ctor_get(v_toApplicative_3909_, 0);
v_toSeq_3914_ = lean_ctor_get(v_toApplicative_3909_, 2);
v_toSeqLeft_3915_ = lean_ctor_get(v_toApplicative_3909_, 3);
v_toSeqRight_3916_ = lean_ctor_get(v_toApplicative_3909_, 4);
v_isSharedCheck_3968_ = !lean_is_exclusive(v_toApplicative_3909_);
if (v_isSharedCheck_3968_ == 0)
{
lean_object* v_unused_3969_; 
v_unused_3969_ = lean_ctor_get(v_toApplicative_3909_, 1);
lean_dec(v_unused_3969_);
v___x_3918_ = v_toApplicative_3909_;
v_isShared_3919_ = v_isSharedCheck_3968_;
goto v_resetjp_3917_;
}
else
{
lean_inc(v_toSeqRight_3916_);
lean_inc(v_toSeqLeft_3915_);
lean_inc(v_toSeq_3914_);
lean_inc(v_toFunctor_3913_);
lean_dec(v_toApplicative_3909_);
v___x_3918_ = lean_box(0);
v_isShared_3919_ = v_isSharedCheck_3968_;
goto v_resetjp_3917_;
}
v_resetjp_3917_:
{
lean_object* v___f_3920_; lean_object* v___f_3921_; lean_object* v___f_3922_; lean_object* v___f_3923_; lean_object* v___x_3924_; lean_object* v___f_3925_; lean_object* v___f_3926_; lean_object* v___f_3927_; lean_object* v___x_3929_; 
v___f_3920_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__1));
v___f_3921_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__2));
lean_inc_ref(v_toFunctor_3913_);
v___f_3922_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3922_, 0, v_toFunctor_3913_);
v___f_3923_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3923_, 0, v_toFunctor_3913_);
v___x_3924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3924_, 0, v___f_3922_);
lean_ctor_set(v___x_3924_, 1, v___f_3923_);
v___f_3925_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3925_, 0, v_toSeqRight_3916_);
v___f_3926_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3926_, 0, v_toSeqLeft_3915_);
v___f_3927_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3927_, 0, v_toSeq_3914_);
if (v_isShared_3919_ == 0)
{
lean_ctor_set(v___x_3918_, 4, v___f_3925_);
lean_ctor_set(v___x_3918_, 3, v___f_3926_);
lean_ctor_set(v___x_3918_, 2, v___f_3927_);
lean_ctor_set(v___x_3918_, 1, v___f_3920_);
lean_ctor_set(v___x_3918_, 0, v___x_3924_);
v___x_3929_ = v___x_3918_;
goto v_reusejp_3928_;
}
else
{
lean_object* v_reuseFailAlloc_3967_; 
v_reuseFailAlloc_3967_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3967_, 0, v___x_3924_);
lean_ctor_set(v_reuseFailAlloc_3967_, 1, v___f_3920_);
lean_ctor_set(v_reuseFailAlloc_3967_, 2, v___f_3927_);
lean_ctor_set(v_reuseFailAlloc_3967_, 3, v___f_3926_);
lean_ctor_set(v_reuseFailAlloc_3967_, 4, v___f_3925_);
v___x_3929_ = v_reuseFailAlloc_3967_;
goto v_reusejp_3928_;
}
v_reusejp_3928_:
{
lean_object* v___x_3931_; 
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 1, v___f_3921_);
lean_ctor_set(v___x_3911_, 0, v___x_3929_);
v___x_3931_ = v___x_3911_;
goto v_reusejp_3930_;
}
else
{
lean_object* v_reuseFailAlloc_3966_; 
v_reuseFailAlloc_3966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3966_, 0, v___x_3929_);
lean_ctor_set(v_reuseFailAlloc_3966_, 1, v___f_3921_);
v___x_3931_ = v_reuseFailAlloc_3966_;
goto v_reusejp_3930_;
}
v_reusejp_3930_:
{
lean_object* v___x_3932_; lean_object* v_toApplicative_3933_; lean_object* v___x_3935_; uint8_t v_isShared_3936_; uint8_t v_isSharedCheck_3964_; 
v___x_3932_ = l_StateRefT_x27_instMonad___redArg(v___x_3931_);
v_toApplicative_3933_ = lean_ctor_get(v___x_3932_, 0);
v_isSharedCheck_3964_ = !lean_is_exclusive(v___x_3932_);
if (v_isSharedCheck_3964_ == 0)
{
lean_object* v_unused_3965_; 
v_unused_3965_ = lean_ctor_get(v___x_3932_, 1);
lean_dec(v_unused_3965_);
v___x_3935_ = v___x_3932_;
v_isShared_3936_ = v_isSharedCheck_3964_;
goto v_resetjp_3934_;
}
else
{
lean_inc(v_toApplicative_3933_);
lean_dec(v___x_3932_);
v___x_3935_ = lean_box(0);
v_isShared_3936_ = v_isSharedCheck_3964_;
goto v_resetjp_3934_;
}
v_resetjp_3934_:
{
lean_object* v_toFunctor_3937_; lean_object* v_toSeq_3938_; lean_object* v_toSeqLeft_3939_; lean_object* v_toSeqRight_3940_; lean_object* v___x_3942_; uint8_t v_isShared_3943_; uint8_t v_isSharedCheck_3962_; 
v_toFunctor_3937_ = lean_ctor_get(v_toApplicative_3933_, 0);
v_toSeq_3938_ = lean_ctor_get(v_toApplicative_3933_, 2);
v_toSeqLeft_3939_ = lean_ctor_get(v_toApplicative_3933_, 3);
v_toSeqRight_3940_ = lean_ctor_get(v_toApplicative_3933_, 4);
v_isSharedCheck_3962_ = !lean_is_exclusive(v_toApplicative_3933_);
if (v_isSharedCheck_3962_ == 0)
{
lean_object* v_unused_3963_; 
v_unused_3963_ = lean_ctor_get(v_toApplicative_3933_, 1);
lean_dec(v_unused_3963_);
v___x_3942_ = v_toApplicative_3933_;
v_isShared_3943_ = v_isSharedCheck_3962_;
goto v_resetjp_3941_;
}
else
{
lean_inc(v_toSeqRight_3940_);
lean_inc(v_toSeqLeft_3939_);
lean_inc(v_toSeq_3938_);
lean_inc(v_toFunctor_3937_);
lean_dec(v_toApplicative_3933_);
v___x_3942_ = lean_box(0);
v_isShared_3943_ = v_isSharedCheck_3962_;
goto v_resetjp_3941_;
}
v_resetjp_3941_:
{
lean_object* v___f_3944_; lean_object* v___f_3945_; lean_object* v___f_3946_; lean_object* v___f_3947_; lean_object* v___x_3948_; lean_object* v___f_3949_; lean_object* v___f_3950_; lean_object* v___f_3951_; lean_object* v___x_3953_; 
v___f_3944_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__3));
v___f_3945_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___closed__4));
lean_inc_ref(v_toFunctor_3937_);
v___f_3946_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3946_, 0, v_toFunctor_3937_);
v___f_3947_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3947_, 0, v_toFunctor_3937_);
v___x_3948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3948_, 0, v___f_3946_);
lean_ctor_set(v___x_3948_, 1, v___f_3947_);
v___f_3949_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3949_, 0, v_toSeqRight_3940_);
v___f_3950_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3950_, 0, v_toSeqLeft_3939_);
v___f_3951_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3951_, 0, v_toSeq_3938_);
if (v_isShared_3943_ == 0)
{
lean_ctor_set(v___x_3942_, 4, v___f_3949_);
lean_ctor_set(v___x_3942_, 3, v___f_3950_);
lean_ctor_set(v___x_3942_, 2, v___f_3951_);
lean_ctor_set(v___x_3942_, 1, v___f_3944_);
lean_ctor_set(v___x_3942_, 0, v___x_3948_);
v___x_3953_ = v___x_3942_;
goto v_reusejp_3952_;
}
else
{
lean_object* v_reuseFailAlloc_3961_; 
v_reuseFailAlloc_3961_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3961_, 0, v___x_3948_);
lean_ctor_set(v_reuseFailAlloc_3961_, 1, v___f_3944_);
lean_ctor_set(v_reuseFailAlloc_3961_, 2, v___f_3951_);
lean_ctor_set(v_reuseFailAlloc_3961_, 3, v___f_3950_);
lean_ctor_set(v_reuseFailAlloc_3961_, 4, v___f_3949_);
v___x_3953_ = v_reuseFailAlloc_3961_;
goto v_reusejp_3952_;
}
v_reusejp_3952_:
{
lean_object* v___x_3955_; 
if (v_isShared_3936_ == 0)
{
lean_ctor_set(v___x_3935_, 1, v___f_3945_);
lean_ctor_set(v___x_3935_, 0, v___x_3953_);
v___x_3955_ = v___x_3935_;
goto v_reusejp_3954_;
}
else
{
lean_object* v_reuseFailAlloc_3960_; 
v_reuseFailAlloc_3960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3960_, 0, v___x_3953_);
lean_ctor_set(v_reuseFailAlloc_3960_, 1, v___f_3945_);
v___x_3955_ = v_reuseFailAlloc_3960_;
goto v_reusejp_3954_;
}
v_reusejp_3954_:
{
lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_16029__overap_3958_; lean_object* v___x_3959_; 
v___x_3956_ = lean_box(0);
v___x_3957_ = l_instInhabitedOfMonad___redArg(v___x_3955_, v___x_3956_);
v___x_16029__overap_3958_ = lean_panic_fn_borrowed(v___x_3957_, v_msg_3901_);
lean_dec(v___x_3957_);
lean_inc(v___y_3905_);
lean_inc_ref(v___y_3904_);
lean_inc(v___y_3903_);
lean_inc_ref(v___y_3902_);
v___x_3959_ = lean_apply_5(v___x_16029__overap_3958_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_, lean_box(0));
return v___x_3959_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3___boxed(lean_object* v_msg_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_){
_start:
{
lean_object* v_res_3978_; 
v_res_3978_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3(v_msg_3972_, v___y_3973_, v___y_3974_, v___y_3975_, v___y_3976_);
lean_dec(v___y_3976_);
lean_dec_ref(v___y_3975_);
lean_dec(v___y_3974_);
lean_dec_ref(v___y_3973_);
return v_res_3978_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1(void){
_start:
{
lean_object* v___x_3980_; lean_object* v___x_3981_; 
v___x_3980_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__0));
v___x_3981_ = l_Lean_stringToMessageData(v___x_3980_);
return v___x_3981_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5(void){
_start:
{
lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; 
v___x_3985_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__4));
v___x_3986_ = lean_unsigned_to_nat(11u);
v___x_3987_ = lean_unsigned_to_nat(122u);
v___x_3988_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__3));
v___x_3989_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__2));
v___x_3990_ = l_mkPanicMessageWithDecl(v___x_3989_, v___x_3988_, v___x_3987_, v___x_3986_, v___x_3985_);
return v___x_3990_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2(lean_object* v_constName_3991_, lean_object* v___y_3992_, lean_object* v___y_3993_, lean_object* v___y_3994_, lean_object* v___y_3995_){
_start:
{
lean_object* v___x_4005_; lean_object* v_env_4006_; uint8_t v___x_4007_; lean_object* v___x_4008_; 
v___x_4005_ = lean_st_ref_get(v___y_3995_);
v_env_4006_ = lean_ctor_get(v___x_4005_, 0);
lean_inc_ref(v_env_4006_);
lean_dec(v___x_4005_);
v___x_4007_ = 0;
v___x_4008_ = l_Lean_Environment_findAsync_x3f(v_env_4006_, v_constName_3991_, v___x_4007_);
lean_dec_ref(v_env_4006_);
if (lean_obj_tag(v___x_4008_) == 1)
{
lean_object* v_val_4009_; uint8_t v_kind_4010_; 
v_val_4009_ = lean_ctor_get(v___x_4008_, 0);
lean_inc(v_val_4009_);
lean_dec_ref_known(v___x_4008_, 1);
v_kind_4010_ = lean_ctor_get_uint8(v_val_4009_, sizeof(void*)*3);
if (v_kind_4010_ == 6)
{
lean_object* v___x_4011_; 
v___x_4011_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_4009_);
if (lean_ptr_tag(v___x_4011_) == 6)
{
lean_object* v_val_4012_; lean_object* v___x_4014_; uint8_t v_isShared_4015_; uint8_t v_isSharedCheck_4019_; 
lean_dec(v_constName_3991_);
v_val_4012_ = lean_ctor_get(v___x_4011_, 0);
v_isSharedCheck_4019_ = !lean_is_exclusive(v___x_4011_);
if (v_isSharedCheck_4019_ == 0)
{
v___x_4014_ = v___x_4011_;
v_isShared_4015_ = v_isSharedCheck_4019_;
goto v_resetjp_4013_;
}
else
{
lean_inc(v_val_4012_);
lean_dec(v___x_4011_);
v___x_4014_ = lean_box(0);
v_isShared_4015_ = v_isSharedCheck_4019_;
goto v_resetjp_4013_;
}
v_resetjp_4013_:
{
lean_object* v___x_4017_; 
if (v_isShared_4015_ == 0)
{
lean_ctor_set_tag(v___x_4014_, 0);
v___x_4017_ = v___x_4014_;
goto v_reusejp_4016_;
}
else
{
lean_object* v_reuseFailAlloc_4018_; 
v_reuseFailAlloc_4018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4018_, 0, v_val_4012_);
v___x_4017_ = v_reuseFailAlloc_4018_;
goto v_reusejp_4016_;
}
v_reusejp_4016_:
{
return v___x_4017_;
}
}
}
else
{
lean_object* v___x_4020_; lean_object* v___x_4021_; 
lean_dec_ref(v___x_4011_);
v___x_4020_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__5);
v___x_4021_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2_spec__3(v___x_4020_, v___y_3992_, v___y_3993_, v___y_3994_, v___y_3995_);
if (lean_ptr_tag(v___x_4021_) == 0)
{
lean_object* v_a_4022_; lean_object* v___x_4024_; uint8_t v_isShared_4025_; uint8_t v_isSharedCheck_4030_; 
v_a_4022_ = lean_ctor_get(v___x_4021_, 0);
v_isSharedCheck_4030_ = !lean_is_exclusive(v___x_4021_);
if (v_isSharedCheck_4030_ == 0)
{
v___x_4024_ = v___x_4021_;
v_isShared_4025_ = v_isSharedCheck_4030_;
goto v_resetjp_4023_;
}
else
{
lean_inc(v_a_4022_);
lean_dec(v___x_4021_);
v___x_4024_ = lean_box(0);
v_isShared_4025_ = v_isSharedCheck_4030_;
goto v_resetjp_4023_;
}
v_resetjp_4023_:
{
if (!lean_is_scalar(v_a_4022_))
{
lean_object* v_val_4026_; lean_object* v___x_4028_; 
lean_dec(v_constName_3991_);
v_val_4026_ = lean_ctor_get(v_a_4022_, 0);
lean_inc(v_val_4026_);
lean_dec_ref_known(v_a_4022_, 1);
if (v_isShared_4025_ == 0)
{
lean_ctor_set(v___x_4024_, 0, v_val_4026_);
v___x_4028_ = v___x_4024_;
goto v_reusejp_4027_;
}
else
{
lean_object* v_reuseFailAlloc_4029_; 
v_reuseFailAlloc_4029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4029_, 0, v_val_4026_);
v___x_4028_ = v_reuseFailAlloc_4029_;
goto v_reusejp_4027_;
}
v_reusejp_4027_:
{
return v___x_4028_;
}
}
else
{
lean_del_object(v___x_4024_);
goto v___jp_3997_;
}
}
}
else
{
lean_object* v_a_4031_; lean_object* v___x_4033_; uint8_t v_isShared_4034_; uint8_t v_isSharedCheck_4038_; 
lean_dec(v_constName_3991_);
v_a_4031_ = lean_ctor_get(v___x_4021_, 0);
v_isSharedCheck_4038_ = !lean_is_exclusive(v___x_4021_);
if (v_isSharedCheck_4038_ == 0)
{
v___x_4033_ = v___x_4021_;
v_isShared_4034_ = v_isSharedCheck_4038_;
goto v_resetjp_4032_;
}
else
{
lean_inc(v_a_4031_);
lean_dec(v___x_4021_);
v___x_4033_ = lean_box(0);
v_isShared_4034_ = v_isSharedCheck_4038_;
goto v_resetjp_4032_;
}
v_resetjp_4032_:
{
lean_object* v___x_4036_; 
if (v_isShared_4034_ == 0)
{
v___x_4036_ = v___x_4033_;
goto v_reusejp_4035_;
}
else
{
lean_object* v_reuseFailAlloc_4037_; 
v_reuseFailAlloc_4037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4037_, 0, v_a_4031_);
v___x_4036_ = v_reuseFailAlloc_4037_;
goto v_reusejp_4035_;
}
v_reusejp_4035_:
{
return v___x_4036_;
}
}
}
}
}
else
{
lean_dec(v_val_4009_);
goto v___jp_3997_;
}
}
else
{
lean_dec(v___x_4008_);
goto v___jp_3997_;
}
v___jp_3997_:
{
lean_object* v___x_3998_; uint8_t v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; 
v___x_3998_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_3999_ = 0;
v___x_4000_ = l_Lean_MessageData_ofConstName(v_constName_3991_, v___x_3999_);
v___x_4001_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4001_, 0, v___x_3998_);
lean_ctor_set(v___x_4001_, 1, v___x_4000_);
v___x_4002_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___closed__1);
v___x_4003_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4003_, 0, v___x_4001_);
lean_ctor_set(v___x_4003_, 1, v___x_4002_);
v___x_4004_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_4003_, v___y_3992_, v___y_3993_, v___y_3994_, v___y_3995_);
return v___x_4004_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2___boxed(lean_object* v_constName_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_, lean_object* v___y_4044_){
_start:
{
lean_object* v_res_4045_; 
v_res_4045_ = l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2(v_constName_4039_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_);
lean_dec(v___y_4043_);
lean_dec_ref(v___y_4042_);
lean_dec(v___y_4041_);
lean_dec_ref(v___y_4040_);
return v_res_4045_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0(lean_object* v_head_4046_, lean_object* v___x_4047_, lean_object* v___x_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_){
_start:
{
lean_object* v___x_4054_; 
v___x_4054_ = l_Lean_getConstInfoCtor___at___00Lean_Meta_mkInjectiveTheorems_spec__2(v_head_4046_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_);
if (lean_ptr_tag(v___x_4054_) == 0)
{
lean_object* v_a_4055_; lean_object* v___x_4057_; uint8_t v_isShared_4058_; uint8_t v_isSharedCheck_4065_; 
v_a_4055_ = lean_ctor_get(v___x_4054_, 0);
v_isSharedCheck_4065_ = !lean_is_exclusive(v___x_4054_);
if (v_isSharedCheck_4065_ == 0)
{
v___x_4057_ = v___x_4054_;
v_isShared_4058_ = v_isSharedCheck_4065_;
goto v_resetjp_4056_;
}
else
{
lean_inc(v_a_4055_);
lean_dec(v___x_4054_);
v___x_4057_ = lean_box(0);
v_isShared_4058_ = v_isSharedCheck_4065_;
goto v_resetjp_4056_;
}
v_resetjp_4056_:
{
lean_object* v_numFields_4059_; uint8_t v___x_4060_; 
v_numFields_4059_ = lean_ctor_get(v_a_4055_, 4);
v___x_4060_ = lean_nat_dec_lt(v___x_4047_, v_numFields_4059_);
if (v___x_4060_ == 0)
{
lean_object* v___x_4062_; 
lean_dec(v_a_4055_);
if (v_isShared_4058_ == 0)
{
lean_ctor_set(v___x_4057_, 0, v___x_4048_);
v___x_4062_ = v___x_4057_;
goto v_reusejp_4061_;
}
else
{
lean_object* v_reuseFailAlloc_4063_; 
v_reuseFailAlloc_4063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4063_, 0, v___x_4048_);
v___x_4062_ = v_reuseFailAlloc_4063_;
goto v_reusejp_4061_;
}
v_reusejp_4061_:
{
return v___x_4062_;
}
}
else
{
lean_object* v___x_4064_; 
lean_del_object(v___x_4057_);
v___x_4064_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor(v_a_4055_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_);
return v___x_4064_;
}
}
}
else
{
lean_object* v_a_4066_; lean_object* v___x_4068_; uint8_t v_isShared_4069_; uint8_t v_isSharedCheck_4073_; 
v_a_4066_ = lean_ctor_get(v___x_4054_, 0);
v_isSharedCheck_4073_ = !lean_is_exclusive(v___x_4054_);
if (v_isSharedCheck_4073_ == 0)
{
v___x_4068_ = v___x_4054_;
v_isShared_4069_ = v_isSharedCheck_4073_;
goto v_resetjp_4067_;
}
else
{
lean_inc(v_a_4066_);
lean_dec(v___x_4054_);
v___x_4068_ = lean_box(0);
v_isShared_4069_ = v_isSharedCheck_4073_;
goto v_resetjp_4067_;
}
v_resetjp_4067_:
{
lean_object* v___x_4071_; 
if (v_isShared_4069_ == 0)
{
v___x_4071_ = v___x_4068_;
goto v_reusejp_4070_;
}
else
{
lean_object* v_reuseFailAlloc_4072_; 
v_reuseFailAlloc_4072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4072_, 0, v_a_4066_);
v___x_4071_ = v_reuseFailAlloc_4072_;
goto v_reusejp_4070_;
}
v_reusejp_4070_:
{
return v___x_4071_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0___boxed(lean_object* v_head_4074_, lean_object* v___x_4075_, lean_object* v___x_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_){
_start:
{
lean_object* v_res_4082_; 
v_res_4082_ = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0(v_head_4074_, v___x_4075_, v___x_4076_, v___y_4077_, v___y_4078_, v___y_4079_, v___y_4080_);
lean_dec(v___y_4080_);
lean_dec_ref(v___y_4079_);
lean_dec(v___y_4078_);
lean_dec_ref(v___y_4077_);
lean_dec(v___x_4075_);
return v_res_4082_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(uint8_t v_a_4083_, uint8_t v___x_4084_, lean_object* v_as_x27_4085_, lean_object* v_b_4086_, lean_object* v___y_4087_, lean_object* v___y_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_){
_start:
{
if (!lean_is_scalar(v_as_x27_4085_))
{
lean_object* v_head_4093_; lean_object* v_tail_4094_; lean_object* v___x_4095_; lean_object* v___x_4096_; lean_object* v___f_4097_; uint8_t v___y_4099_; uint8_t v___x_4102_; 
v_head_4093_ = lean_ctor_get(v_as_x27_4085_, 0);
v_tail_4094_ = lean_ctor_get(v_as_x27_4085_, 1);
v___x_4095_ = lean_unsigned_to_nat(0u);
v___x_4096_ = lean_box(0);
lean_inc(v_head_4093_);
v___f_4097_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4097_, 0, v_head_4093_);
lean_closure_set(v___f_4097_, 1, v___x_4095_);
lean_closure_set(v___f_4097_, 2, v___x_4096_);
v___x_4102_ = l_Lean_isPrivateName(v_head_4093_);
if (v___x_4102_ == 0)
{
v___y_4099_ = v_a_4083_;
goto v___jp_4098_;
}
else
{
v___y_4099_ = v___x_4084_;
goto v___jp_4098_;
}
v___jp_4098_:
{
lean_object* v___x_4100_; 
v___x_4100_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(v___f_4097_, v___y_4099_, v___y_4087_, v___y_4088_, v___y_4089_, v___y_4090_);
if (lean_ptr_tag(v___x_4100_) == 0)
{
lean_dec_ref_known(v___x_4100_, 1);
v_as_x27_4085_ = v_tail_4094_;
v_b_4086_ = v___x_4096_;
goto _start;
}
else
{
return v___x_4100_;
}
}
}
else
{
lean_object* v___x_4092_; 
v___x_4092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4092_, 0, v_b_4086_);
return v___x_4092_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg___boxed(lean_object* v_a_4103_, lean_object* v___x_4104_, lean_object* v_as_x27_4105_, lean_object* v_b_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_){
_start:
{
uint8_t v_a_18606__boxed_4112_; uint8_t v___x_18607__boxed_4113_; lean_object* v_res_4114_; 
v_a_18606__boxed_4112_ = lean_unbox(v_a_4103_);
v___x_18607__boxed_4113_ = lean_unbox(v___x_4104_);
v_res_4114_ = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(v_a_18606__boxed_4112_, v___x_18607__boxed_4113_, v_as_x27_4105_, v_b_4106_, v___y_4107_, v___y_4108_, v___y_4109_, v___y_4110_);
lean_dec(v___y_4110_);
lean_dec_ref(v___y_4109_);
lean_dec(v___y_4108_);
lean_dec_ref(v___y_4107_);
lean_dec(v_as_x27_4105_);
return v_res_4114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__1(uint8_t v_a_4115_, uint8_t v_isUnsafe_4116_, lean_object* v_ctors_4117_, lean_object* v___x_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_){
_start:
{
lean_object* v___x_4124_; 
v___x_4124_ = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(v_a_4115_, v_isUnsafe_4116_, v_ctors_4117_, v___x_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_);
if (lean_ptr_tag(v___x_4124_) == 0)
{
lean_object* v___x_4126_; uint8_t v_isShared_4127_; uint8_t v_isSharedCheck_4131_; 
v_isSharedCheck_4131_ = !lean_is_exclusive(v___x_4124_);
if (v_isSharedCheck_4131_ == 0)
{
lean_object* v_unused_4132_; 
v_unused_4132_ = lean_ctor_get(v___x_4124_, 0);
lean_dec(v_unused_4132_);
v___x_4126_ = v___x_4124_;
v_isShared_4127_ = v_isSharedCheck_4131_;
goto v_resetjp_4125_;
}
else
{
lean_dec(v___x_4124_);
v___x_4126_ = lean_box(0);
v_isShared_4127_ = v_isSharedCheck_4131_;
goto v_resetjp_4125_;
}
v_resetjp_4125_:
{
lean_object* v___x_4129_; 
if (v_isShared_4127_ == 0)
{
lean_ctor_set(v___x_4126_, 0, v___x_4118_);
v___x_4129_ = v___x_4126_;
goto v_reusejp_4128_;
}
else
{
lean_object* v_reuseFailAlloc_4130_; 
v_reuseFailAlloc_4130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4130_, 0, v___x_4118_);
v___x_4129_ = v_reuseFailAlloc_4130_;
goto v_reusejp_4128_;
}
v_reusejp_4128_:
{
return v___x_4129_;
}
}
}
else
{
return v___x_4124_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed(lean_object* v_a_4133_, lean_object* v_isUnsafe_4134_, lean_object* v_ctors_4135_, lean_object* v___x_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_){
_start:
{
uint8_t v_a_18651__boxed_4142_; uint8_t v_isUnsafe_boxed_4143_; lean_object* v_res_4144_; 
v_a_18651__boxed_4142_ = lean_unbox(v_a_4133_);
v_isUnsafe_boxed_4143_ = lean_unbox(v_isUnsafe_4134_);
v_res_4144_ = l_Lean_Meta_mkInjectiveTheorems___lam__1(v_a_18651__boxed_4142_, v_isUnsafe_boxed_4143_, v_ctors_4135_, v___x_4136_, v___y_4137_, v___y_4138_, v___y_4139_, v___y_4140_);
lean_dec(v___y_4140_);
lean_dec_ref(v___y_4139_);
lean_dec(v___y_4138_);
lean_dec_ref(v___y_4137_);
lean_dec(v_ctors_4135_);
return v_res_4144_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1(void){
_start:
{
lean_object* v___x_4146_; lean_object* v___x_4147_; 
v___x_4146_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__0));
v___x_4147_ = l_Lean_stringToMessageData(v___x_4146_);
return v___x_4147_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(lean_object* v_constName_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_){
_start:
{
lean_object* v___x_4154_; lean_object* v_env_4155_; lean_object* v___x_4156_; 
v___x_4154_ = lean_st_ref_get(v___y_4152_);
v_env_4155_ = lean_ctor_get(v___x_4154_, 0);
lean_inc_ref(v_env_4155_);
lean_dec(v___x_4154_);
v___x_4156_ = l_Lean_isInductiveCore_x3f(v_env_4155_, v_constName_4148_);
lean_dec_ref(v_env_4155_);
if (!lean_is_scalar(v___x_4156_))
{
lean_object* v_val_4164_; lean_object* v___x_4166_; uint8_t v_isShared_4167_; uint8_t v_isSharedCheck_4171_; 
lean_dec(v_constName_4148_);
v_val_4164_ = lean_ctor_get(v___x_4156_, 0);
v_isSharedCheck_4171_ = !lean_is_exclusive(v___x_4156_);
if (v_isSharedCheck_4171_ == 0)
{
v___x_4166_ = v___x_4156_;
v_isShared_4167_ = v_isSharedCheck_4171_;
goto v_resetjp_4165_;
}
else
{
lean_inc(v_val_4164_);
lean_dec(v___x_4156_);
v___x_4166_ = lean_box(0);
v_isShared_4167_ = v_isSharedCheck_4171_;
goto v_resetjp_4165_;
}
v_resetjp_4165_:
{
lean_object* v___x_4169_; 
if (v_isShared_4167_ == 0)
{
lean_ctor_set_tag(v___x_4166_, 0);
v___x_4169_ = v___x_4166_;
goto v_reusejp_4168_;
}
else
{
lean_object* v_reuseFailAlloc_4170_; 
v_reuseFailAlloc_4170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4170_, 0, v_val_4164_);
v___x_4169_ = v_reuseFailAlloc_4170_;
goto v_reusejp_4168_;
}
v_reusejp_4168_:
{
return v___x_4169_;
}
}
}
else
{
lean_object* v___x_4157_; uint8_t v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; 
v___x_4157_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_4158_ = 0;
v___x_4159_ = l_Lean_MessageData_ofConstName(v_constName_4148_, v___x_4158_);
v___x_4160_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4160_, 0, v___x_4157_);
lean_ctor_set(v___x_4160_, 1, v___x_4159_);
v___x_4161_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___closed__1);
v___x_4162_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4162_, 0, v___x_4160_);
lean_ctor_set(v___x_4162_, 1, v___x_4161_);
v___x_4163_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_4162_, v___y_4149_, v___y_4150_, v___y_4151_, v___y_4152_);
return v___x_4163_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1___boxed(lean_object* v_constName_4172_, lean_object* v___y_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_){
_start:
{
lean_object* v_res_4178_; 
v_res_4178_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_constName_4172_, v___y_4173_, v___y_4174_, v___y_4175_, v___y_4176_);
lean_dec(v___y_4176_);
lean_dec_ref(v___y_4175_);
lean_dec(v___y_4174_);
lean_dec_ref(v___y_4173_);
return v_res_4178_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0(void){
_start:
{
lean_object* v___x_4179_; lean_object* v___x_4180_; 
v___x_4179_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_4180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4180_, 0, v___x_4179_);
return v___x_4180_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1(void){
_start:
{
lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; 
v___x_4181_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0);
v___x_4182_ = lean_unsigned_to_nat(0u);
v___x_4183_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_4183_, 0, v___x_4182_);
lean_ctor_set(v___x_4183_, 1, v___x_4182_);
lean_ctor_set(v___x_4183_, 2, v___x_4182_);
lean_ctor_set(v___x_4183_, 3, v___x_4182_);
lean_ctor_set(v___x_4183_, 4, v___x_4181_);
lean_ctor_set(v___x_4183_, 5, v___x_4181_);
lean_ctor_set(v___x_4183_, 6, v___x_4181_);
lean_ctor_set(v___x_4183_, 7, v___x_4181_);
lean_ctor_set(v___x_4183_, 8, v___x_4181_);
lean_ctor_set(v___x_4183_, 9, v___x_4181_);
lean_ctor_set(v___x_4183_, 10, v___x_4181_);
return v___x_4183_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2(void){
_start:
{
lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v___x_4186_; 
v___x_4184_ = lean_unsigned_to_nat(32u);
v___x_4185_ = lean_mk_empty_array_with_capacity(v___x_4184_);
v___x_4186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4186_, 0, v___x_4185_);
return v___x_4186_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3(void){
_start:
{
size_t v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4192_; 
v___x_4187_ = ((size_t)5ULL);
v___x_4188_ = lean_unsigned_to_nat(0u);
v___x_4189_ = lean_unsigned_to_nat(32u);
v___x_4190_ = lean_mk_empty_array_with_capacity(v___x_4189_);
v___x_4191_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__2);
v___x_4192_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4192_, 0, v___x_4191_);
lean_ctor_set(v___x_4192_, 1, v___x_4190_);
lean_ctor_set(v___x_4192_, 2, v___x_4188_);
lean_ctor_set(v___x_4192_, 3, v___x_4188_);
lean_ctor_set_usize(v___x_4192_, 4, v___x_4187_);
return v___x_4192_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4(void){
_start:
{
lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; 
v___x_4193_ = lean_box(1);
v___x_4194_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3);
v___x_4195_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__0);
v___x_4196_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4196_, 0, v___x_4195_);
lean_ctor_set(v___x_4196_, 1, v___x_4194_);
lean_ctor_set(v___x_4196_, 2, v___x_4193_);
return v___x_4196_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6(void){
_start:
{
lean_object* v___x_4198_; lean_object* v___x_4199_; 
v___x_4198_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__5));
v___x_4199_ = l_Lean_stringToMessageData(v___x_4198_);
return v___x_4199_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8(void){
_start:
{
lean_object* v___x_4201_; lean_object* v___x_4202_; 
v___x_4201_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__7));
v___x_4202_ = l_Lean_stringToMessageData(v___x_4201_);
return v___x_4202_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10(void){
_start:
{
lean_object* v___x_4204_; lean_object* v___x_4205_; 
v___x_4204_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__9));
v___x_4205_ = l_Lean_stringToMessageData(v___x_4204_);
return v___x_4205_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12(void){
_start:
{
lean_object* v___x_4207_; lean_object* v___x_4208_; 
v___x_4207_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__11));
v___x_4208_ = l_Lean_stringToMessageData(v___x_4207_);
return v___x_4208_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14(void){
_start:
{
lean_object* v___x_4210_; lean_object* v___x_4211_; 
v___x_4210_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__13));
v___x_4211_ = l_Lean_stringToMessageData(v___x_4210_);
return v___x_4211_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16(void){
_start:
{
lean_object* v___x_4213_; lean_object* v___x_4214_; 
v___x_4213_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__15));
v___x_4214_ = l_Lean_stringToMessageData(v___x_4213_);
return v___x_4214_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18(void){
_start:
{
lean_object* v___x_4216_; lean_object* v___x_4217_; 
v___x_4216_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__17));
v___x_4217_ = l_Lean_stringToMessageData(v___x_4216_);
return v___x_4217_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20(void){
_start:
{
lean_object* v___x_4219_; lean_object* v___x_4220_; 
v___x_4219_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__19));
v___x_4220_ = l_Lean_stringToMessageData(v___x_4219_);
return v___x_4220_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22(void){
_start:
{
lean_object* v___x_4222_; lean_object* v___x_4223_; 
v___x_4222_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__21));
v___x_4223_ = l_Lean_stringToMessageData(v___x_4222_);
return v___x_4223_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24(void){
_start:
{
lean_object* v___x_4225_; lean_object* v___x_4226_; 
v___x_4225_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__23));
v___x_4226_ = l_Lean_stringToMessageData(v___x_4225_);
return v___x_4226_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26(void){
_start:
{
lean_object* v___x_4228_; lean_object* v___x_4229_; 
v___x_4228_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__25));
v___x_4229_ = l_Lean_stringToMessageData(v___x_4228_);
return v___x_4229_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(lean_object* v_msg_4230_, lean_object* v_declHint_4231_, lean_object* v___y_4232_){
_start:
{
lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v_env_4236_; uint8_t v___x_4237_; 
v___x_4234_ = lean_box(0);
v___x_4235_ = lean_st_ref_get(v___y_4232_);
v_env_4236_ = lean_ctor_get(v___x_4235_, 0);
lean_inc_ref(v_env_4236_);
lean_dec(v___x_4235_);
v___x_4237_ = l_Lean_Name_isAnonymous(v_declHint_4231_);
if (v___x_4237_ == 0)
{
uint8_t v_isExporting_4238_; 
v_isExporting_4238_ = lean_ctor_get_uint8(v_env_4236_, sizeof(void*)*13);
if (v_isExporting_4238_ == 0)
{
lean_object* v___x_4239_; 
lean_dec_ref(v_env_4236_);
lean_dec(v_declHint_4231_);
v___x_4239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4239_, 0, v_msg_4230_);
return v___x_4239_;
}
else
{
lean_object* v___x_4240_; uint8_t v___x_4241_; 
lean_inc_ref(v_env_4236_);
v___x_4240_ = l_Lean_Environment_setExporting(v_env_4236_, v___x_4237_);
v___x_4241_ = l_Lean_Environment_contains(v___x_4240_, v_declHint_4231_, v_isExporting_4238_);
if (v___x_4241_ == 0)
{
lean_object* v___x_4242_; 
lean_dec_ref(v___x_4240_);
lean_dec_ref(v_env_4236_);
lean_dec(v_declHint_4231_);
v___x_4242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4242_, 0, v_msg_4230_);
return v___x_4242_;
}
else
{
lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v_c_4248_; lean_object* v___x_4249_; 
v___x_4243_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1);
v___x_4244_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4);
v___x_4245_ = l_Lean_Options_empty;
lean_inc_ref(v___x_4240_);
v___x_4246_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4246_, 0, v___x_4240_);
lean_ctor_set(v___x_4246_, 1, v___x_4243_);
lean_ctor_set(v___x_4246_, 2, v___x_4244_);
lean_ctor_set(v___x_4246_, 3, v___x_4245_);
lean_inc(v_declHint_4231_);
v___x_4247_ = l_Lean_MessageData_ofConstName(v_declHint_4231_, v___x_4237_);
v_c_4248_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_4248_, 0, v___x_4246_);
lean_ctor_set(v_c_4248_, 1, v___x_4247_);
v___x_4249_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_4240_, v_declHint_4231_);
lean_dec_ref(v___x_4240_);
if (!lean_is_scalar(v___x_4249_))
{
lean_object* v_val_4257_; lean_object* v___x_4259_; uint8_t v_isShared_4260_; uint8_t v_isSharedCheck_4310_; 
v_val_4257_ = lean_ctor_get(v___x_4249_, 0);
v_isSharedCheck_4310_ = !lean_is_exclusive(v___x_4249_);
if (v_isSharedCheck_4310_ == 0)
{
v___x_4259_ = v___x_4249_;
v_isShared_4260_ = v_isSharedCheck_4310_;
goto v_resetjp_4258_;
}
else
{
lean_inc(v_val_4257_);
lean_dec(v___x_4249_);
v___x_4259_ = lean_box(0);
v_isShared_4260_ = v_isSharedCheck_4310_;
goto v_resetjp_4258_;
}
v_resetjp_4258_:
{
lean_object* v___x_4261_; lean_object* v_modules_4262_; lean_object* v_moduleNames_4263_; lean_object* v_mod_4264_; uint8_t v___x_4279_; 
v___x_4261_ = l_Lean_Environment_header(v_env_4236_);
lean_dec_ref(v_env_4236_);
v_modules_4262_ = lean_ctor_get(v___x_4261_, 3);
lean_inc_ref(v_modules_4262_);
v_moduleNames_4263_ = lean_ctor_get(v___x_4261_, 4);
lean_inc_ref(v_moduleNames_4263_);
lean_dec_ref(v___x_4261_);
v_mod_4264_ = lean_array_get(v___x_4234_, v_moduleNames_4263_, v_val_4257_);
lean_dec_ref(v_moduleNames_4263_);
v___x_4279_ = l_Lean_isPrivateName(v_declHint_4231_);
lean_dec(v_declHint_4231_);
if (v___x_4279_ == 0)
{
lean_object* v___x_4280_; uint8_t v___x_4281_; 
v___x_4280_ = lean_array_get_size(v_modules_4262_);
v___x_4281_ = lean_nat_dec_lt(v_val_4257_, v___x_4280_);
if (v___x_4281_ == 0)
{
lean_dec_ref(v_modules_4262_);
lean_dec(v_val_4257_);
goto v___jp_4265_;
}
else
{
lean_object* v___x_4282_; lean_object* v_toImport_4283_; uint8_t v_isExported_4284_; 
v___x_4282_ = lean_array_fget(v_modules_4262_, v_val_4257_);
lean_dec(v_val_4257_);
lean_dec_ref(v_modules_4262_);
v_toImport_4283_ = lean_ctor_get(v___x_4282_, 0);
lean_inc_ref(v_toImport_4283_);
lean_dec(v___x_4282_);
v_isExported_4284_ = lean_ctor_get_uint8(v_toImport_4283_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_4283_);
if (v_isExported_4284_ == 0)
{
goto v___jp_4265_;
}
else
{
lean_object* v___x_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; 
lean_del_object(v___x_4259_);
v___x_4285_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16);
v___x_4286_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4286_, 0, v___x_4285_);
lean_ctor_set(v___x_4286_, 1, v_c_4248_);
v___x_4287_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18);
v___x_4288_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4288_, 0, v___x_4286_);
lean_ctor_set(v___x_4288_, 1, v___x_4287_);
v___x_4289_ = l_Lean_MessageData_ofName(v_mod_4264_);
lean_inc_ref(v___x_4289_);
v___x_4290_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4290_, 0, v___x_4288_);
lean_ctor_set(v___x_4290_, 1, v___x_4289_);
v___x_4291_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20);
v___x_4292_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4292_, 0, v___x_4290_);
lean_ctor_set(v___x_4292_, 1, v___x_4291_);
v___x_4293_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4293_, 0, v___x_4292_);
lean_ctor_set(v___x_4293_, 1, v___x_4289_);
v___x_4294_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22);
v___x_4295_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4295_, 0, v___x_4293_);
lean_ctor_set(v___x_4295_, 1, v___x_4294_);
v___x_4296_ = l_Lean_MessageData_note(v___x_4295_);
v___x_4297_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4297_, 0, v_msg_4230_);
lean_ctor_set(v___x_4297_, 1, v___x_4296_);
v___x_4298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4298_, 0, v___x_4297_);
return v___x_4298_;
}
}
}
else
{
lean_object* v___x_4299_; lean_object* v___x_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; lean_object* v___x_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; lean_object* v___x_4309_; 
lean_dec_ref(v_modules_4262_);
lean_del_object(v___x_4259_);
lean_dec(v_val_4257_);
v___x_4299_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_4300_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4300_, 0, v___x_4299_);
lean_ctor_set(v___x_4300_, 1, v_c_4248_);
v___x_4301_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24);
v___x_4302_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4302_, 0, v___x_4300_);
lean_ctor_set(v___x_4302_, 1, v___x_4301_);
v___x_4303_ = l_Lean_MessageData_ofName(v_mod_4264_);
v___x_4304_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4304_, 0, v___x_4302_);
lean_ctor_set(v___x_4304_, 1, v___x_4303_);
v___x_4305_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26);
v___x_4306_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4306_, 0, v___x_4304_);
lean_ctor_set(v___x_4306_, 1, v___x_4305_);
v___x_4307_ = l_Lean_MessageData_note(v___x_4306_);
v___x_4308_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4308_, 0, v_msg_4230_);
lean_ctor_set(v___x_4308_, 1, v___x_4307_);
v___x_4309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4309_, 0, v___x_4308_);
return v___x_4309_;
}
v___jp_4265_:
{
lean_object* v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; lean_object* v___x_4275_; lean_object* v___x_4277_; 
v___x_4266_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10);
v___x_4267_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4267_, 0, v___x_4266_);
lean_ctor_set(v___x_4267_, 1, v_c_4248_);
v___x_4268_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12);
v___x_4269_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4269_, 0, v___x_4267_);
lean_ctor_set(v___x_4269_, 1, v___x_4268_);
v___x_4270_ = l_Lean_MessageData_ofName(v_mod_4264_);
v___x_4271_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4271_, 0, v___x_4269_);
lean_ctor_set(v___x_4271_, 1, v___x_4270_);
v___x_4272_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14);
v___x_4273_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4273_, 0, v___x_4271_);
lean_ctor_set(v___x_4273_, 1, v___x_4272_);
v___x_4274_ = l_Lean_MessageData_note(v___x_4273_);
v___x_4275_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4275_, 0, v_msg_4230_);
lean_ctor_set(v___x_4275_, 1, v___x_4274_);
if (v_isShared_4260_ == 0)
{
lean_ctor_set_tag(v___x_4259_, 0);
lean_ctor_set(v___x_4259_, 0, v___x_4275_);
v___x_4277_ = v___x_4259_;
goto v_reusejp_4276_;
}
else
{
lean_object* v_reuseFailAlloc_4278_; 
v_reuseFailAlloc_4278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4278_, 0, v___x_4275_);
v___x_4277_ = v_reuseFailAlloc_4278_;
goto v_reusejp_4276_;
}
v_reusejp_4276_:
{
return v___x_4277_;
}
}
}
}
else
{
lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; lean_object* v___x_4256_; 
lean_dec_ref(v_env_4236_);
lean_dec(v_declHint_4231_);
v___x_4250_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_4251_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4251_, 0, v___x_4250_);
lean_ctor_set(v___x_4251_, 1, v_c_4248_);
v___x_4252_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8);
v___x_4253_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4253_, 0, v___x_4251_);
lean_ctor_set(v___x_4253_, 1, v___x_4252_);
v___x_4254_ = l_Lean_MessageData_note(v___x_4253_);
v___x_4255_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4255_, 0, v_msg_4230_);
lean_ctor_set(v___x_4255_, 1, v___x_4254_);
v___x_4256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4256_, 0, v___x_4255_);
return v___x_4256_;
}
}
}
}
else
{
lean_object* v___x_4311_; 
lean_dec_ref(v_env_4236_);
lean_dec(v_declHint_4231_);
v___x_4311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4311_, 0, v_msg_4230_);
return v___x_4311_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___boxed(lean_object* v_msg_4312_, lean_object* v_declHint_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_){
_start:
{
lean_object* v_res_4316_; 
v_res_4316_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(v_msg_4312_, v_declHint_4313_, v___y_4314_);
lean_dec(v___y_4314_);
return v_res_4316_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13(lean_object* v_msg_4317_, lean_object* v_declHint_4318_, lean_object* v___y_4319_, lean_object* v___y_4320_, lean_object* v___y_4321_, lean_object* v___y_4322_){
_start:
{
lean_object* v___x_4324_; lean_object* v_a_4325_; lean_object* v___x_4327_; uint8_t v_isShared_4328_; uint8_t v_isSharedCheck_4334_; 
v___x_4324_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(v_msg_4317_, v_declHint_4318_, v___y_4322_);
v_a_4325_ = lean_ctor_get(v___x_4324_, 0);
v_isSharedCheck_4334_ = !lean_is_exclusive(v___x_4324_);
if (v_isSharedCheck_4334_ == 0)
{
v___x_4327_ = v___x_4324_;
v_isShared_4328_ = v_isSharedCheck_4334_;
goto v_resetjp_4326_;
}
else
{
lean_inc(v_a_4325_);
lean_dec(v___x_4324_);
v___x_4327_ = lean_box(0);
v_isShared_4328_ = v_isSharedCheck_4334_;
goto v_resetjp_4326_;
}
v_resetjp_4326_:
{
lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4332_; 
v___x_4329_ = l_Lean_unknownIdentifierMessageTag;
v___x_4330_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4330_, 0, v___x_4329_);
lean_ctor_set(v___x_4330_, 1, v_a_4325_);
if (v_isShared_4328_ == 0)
{
lean_ctor_set(v___x_4327_, 0, v___x_4330_);
v___x_4332_ = v___x_4327_;
goto v_reusejp_4331_;
}
else
{
lean_object* v_reuseFailAlloc_4333_; 
v_reuseFailAlloc_4333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4333_, 0, v___x_4330_);
v___x_4332_ = v_reuseFailAlloc_4333_;
goto v_reusejp_4331_;
}
v_reusejp_4331_:
{
return v___x_4332_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13___boxed(lean_object* v_msg_4335_, lean_object* v_declHint_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_){
_start:
{
lean_object* v_res_4342_; 
v_res_4342_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13(v_msg_4335_, v_declHint_4336_, v___y_4337_, v___y_4338_, v___y_4339_, v___y_4340_);
lean_dec(v___y_4340_);
lean_dec_ref(v___y_4339_);
lean_dec(v___y_4338_);
lean_dec_ref(v___y_4337_);
return v_res_4342_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(lean_object* v_ref_4343_, lean_object* v_msg_4344_, lean_object* v___y_4345_, lean_object* v___y_4346_, lean_object* v___y_4347_, lean_object* v___y_4348_){
_start:
{
lean_object* v_toCold_4350_; lean_object* v_currRecDepth_4351_; lean_object* v_ref_4352_; uint16_t v_optionFlags_4353_; uint8_t v_suppressElabErrors_4354_; uint8_t v_checkDeprecated_4355_; uint8_t v_isRecordingDeps_4356_; lean_object* v_ref_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; 
v_toCold_4350_ = lean_ctor_get(v___y_4347_, 0);
v_currRecDepth_4351_ = lean_ctor_get(v___y_4347_, 1);
v_ref_4352_ = lean_ctor_get(v___y_4347_, 2);
v_optionFlags_4353_ = lean_ctor_get_uint16(v___y_4347_, sizeof(void*)*3);
v_suppressElabErrors_4354_ = lean_ctor_get_uint8(v___y_4347_, sizeof(void*)*3 + 2);
v_checkDeprecated_4355_ = lean_ctor_get_uint8(v___y_4347_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4356_ = lean_ctor_get_uint8(v___y_4347_, sizeof(void*)*3 + 4);
v_ref_4357_ = l_Lean_replaceRef(v_ref_4343_, v_ref_4352_);
lean_inc(v_currRecDepth_4351_);
lean_inc_ref(v_toCold_4350_);
v___x_4358_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4358_, 0, v_toCold_4350_);
lean_ctor_set(v___x_4358_, 1, v_currRecDepth_4351_);
lean_ctor_set(v___x_4358_, 2, v_ref_4357_);
lean_ctor_set_uint16(v___x_4358_, sizeof(void*)*3, v_optionFlags_4353_);
lean_ctor_set_uint8(v___x_4358_, sizeof(void*)*3 + 2, v_suppressElabErrors_4354_);
lean_ctor_set_uint8(v___x_4358_, sizeof(void*)*3 + 3, v_checkDeprecated_4355_);
lean_ctor_set_uint8(v___x_4358_, sizeof(void*)*3 + 4, v_isRecordingDeps_4356_);
v___x_4359_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v_msg_4344_, v___y_4345_, v___y_4346_, v___x_4358_, v___y_4348_);
lean_dec_ref_known(v___x_4358_, 3);
return v___x_4359_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg___boxed(lean_object* v_ref_4360_, lean_object* v_msg_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_, lean_object* v___y_4364_, lean_object* v___y_4365_, lean_object* v___y_4366_){
_start:
{
lean_object* v_res_4367_; 
v_res_4367_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(v_ref_4360_, v_msg_4361_, v___y_4362_, v___y_4363_, v___y_4364_, v___y_4365_);
lean_dec(v___y_4365_);
lean_dec_ref(v___y_4364_);
lean_dec(v___y_4363_);
lean_dec_ref(v___y_4362_);
lean_dec(v_ref_4360_);
return v_res_4367_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(lean_object* v_ref_4368_, lean_object* v_msg_4369_, lean_object* v_declHint_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_){
_start:
{
lean_object* v___x_4376_; lean_object* v_a_4377_; lean_object* v___x_4378_; 
v___x_4376_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13(v_msg_4369_, v_declHint_4370_, v___y_4371_, v___y_4372_, v___y_4373_, v___y_4374_);
v_a_4377_ = lean_ctor_get(v___x_4376_, 0);
lean_inc(v_a_4377_);
lean_dec_ref(v___x_4376_);
v___x_4378_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(v_ref_4368_, v_a_4377_, v___y_4371_, v___y_4372_, v___y_4373_, v___y_4374_);
return v___x_4378_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg___boxed(lean_object* v_ref_4379_, lean_object* v_msg_4380_, lean_object* v_declHint_4381_, lean_object* v___y_4382_, lean_object* v___y_4383_, lean_object* v___y_4384_, lean_object* v___y_4385_, lean_object* v___y_4386_){
_start:
{
lean_object* v_res_4387_; 
v_res_4387_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(v_ref_4379_, v_msg_4380_, v_declHint_4381_, v___y_4382_, v___y_4383_, v___y_4384_, v___y_4385_);
lean_dec(v___y_4385_);
lean_dec_ref(v___y_4384_);
lean_dec(v___y_4383_);
lean_dec_ref(v___y_4382_);
lean_dec(v_ref_4379_);
return v_res_4387_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_4389_; lean_object* v___x_4390_; 
v___x_4389_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__0));
v___x_4390_ = l_Lean_stringToMessageData(v___x_4389_);
return v___x_4390_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(lean_object* v_ref_4391_, lean_object* v_constName_4392_, lean_object* v___y_4393_, lean_object* v___y_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_){
_start:
{
lean_object* v___x_4398_; uint8_t v___x_4399_; lean_object* v___x_4400_; lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; 
v___x_4398_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1);
v___x_4399_ = 0;
lean_inc(v_constName_4392_);
v___x_4400_ = l_Lean_MessageData_ofConstName(v_constName_4392_, v___x_4399_);
v___x_4401_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4401_, 0, v___x_4398_);
lean_ctor_set(v___x_4401_, 1, v___x_4400_);
v___x_4402_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_4403_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4403_, 0, v___x_4401_);
lean_ctor_set(v___x_4403_, 1, v___x_4402_);
v___x_4404_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(v_ref_4391_, v___x_4403_, v_constName_4392_, v___y_4393_, v___y_4394_, v___y_4395_, v___y_4396_);
return v___x_4404_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___boxed(lean_object* v_ref_4405_, lean_object* v_constName_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_, lean_object* v___y_4409_, lean_object* v___y_4410_, lean_object* v___y_4411_){
_start:
{
lean_object* v_res_4412_; 
v_res_4412_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(v_ref_4405_, v_constName_4406_, v___y_4407_, v___y_4408_, v___y_4409_, v___y_4410_);
lean_dec(v___y_4410_);
lean_dec_ref(v___y_4409_);
lean_dec(v___y_4408_);
lean_dec_ref(v___y_4407_);
lean_dec(v_ref_4405_);
return v_res_4412_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(lean_object* v_constName_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_, lean_object* v___y_4416_, lean_object* v___y_4417_){
_start:
{
lean_object* v_ref_4419_; lean_object* v___x_4420_; 
v_ref_4419_ = lean_ctor_get(v___y_4416_, 2);
v___x_4420_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(v_ref_4419_, v_constName_4413_, v___y_4414_, v___y_4415_, v___y_4416_, v___y_4417_);
return v___x_4420_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_constName_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_){
_start:
{
lean_object* v_res_4427_; 
v_res_4427_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(v_constName_4421_, v___y_4422_, v___y_4423_, v___y_4424_, v___y_4425_);
lean_dec(v___y_4425_);
lean_dec_ref(v___y_4424_);
lean_dec(v___y_4423_);
lean_dec_ref(v___y_4422_);
return v_res_4427_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(lean_object* v_constName_4428_, lean_object* v___y_4429_, lean_object* v___y_4430_, lean_object* v___y_4431_, lean_object* v___y_4432_){
_start:
{
lean_object* v___x_4434_; lean_object* v_env_4435_; uint8_t v___x_4436_; lean_object* v___x_4437_; 
v___x_4434_ = lean_st_ref_get(v___y_4432_);
v_env_4435_ = lean_ctor_get(v___x_4434_, 0);
lean_inc_ref(v_env_4435_);
lean_dec(v___x_4434_);
v___x_4436_ = 0;
v___x_4437_ = l_Lean_Environment_find_x3f(v_env_4435_, v_constName_4428_, v___x_4436_);
lean_dec_ref(v_env_4435_);
if (!lean_is_scalar(v___x_4437_))
{
lean_object* v_val_4439_; lean_object* v___x_4441_; uint8_t v_isShared_4442_; uint8_t v_isSharedCheck_4446_; 
lean_dec(v_constName_4428_);
v_val_4439_ = lean_ctor_get(v___x_4437_, 0);
v_isSharedCheck_4446_ = !lean_is_exclusive(v___x_4437_);
if (v_isSharedCheck_4446_ == 0)
{
v___x_4441_ = v___x_4437_;
v_isShared_4442_ = v_isSharedCheck_4446_;
goto v_resetjp_4440_;
}
else
{
lean_inc(v_val_4439_);
lean_dec(v___x_4437_);
v___x_4441_ = lean_box(0);
v_isShared_4442_ = v_isSharedCheck_4446_;
goto v_resetjp_4440_;
}
v_resetjp_4440_:
{
lean_object* v___x_4444_; 
if (v_isShared_4442_ == 0)
{
lean_ctor_set_tag(v___x_4441_, 0);
v___x_4444_ = v___x_4441_;
goto v_reusejp_4443_;
}
else
{
lean_object* v_reuseFailAlloc_4445_; 
v_reuseFailAlloc_4445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4445_, 0, v_val_4439_);
v___x_4444_ = v_reuseFailAlloc_4445_;
goto v_reusejp_4443_;
}
v_reusejp_4443_:
{
return v___x_4444_;
}
}
}
else
{
lean_object* v___x_4438_; 
v___x_4438_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(v_constName_4428_, v___y_4429_, v___y_4430_, v___y_4431_, v___y_4432_);
return v___x_4438_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0___boxed(lean_object* v_constName_4447_, lean_object* v___y_4448_, lean_object* v___y_4449_, lean_object* v___y_4450_, lean_object* v___y_4451_, lean_object* v___y_4452_){
_start:
{
lean_object* v_res_4453_; 
v_res_4453_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(v_constName_4447_, v___y_4448_, v___y_4449_, v___y_4450_, v___y_4451_);
lean_dec(v___y_4451_);
lean_dec_ref(v___y_4450_);
lean_dec(v___y_4449_);
lean_dec_ref(v___y_4448_);
return v_res_4453_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0(lean_object* v_declName_4454_, lean_object* v___y_4455_, lean_object* v___y_4456_, lean_object* v___y_4457_, lean_object* v___y_4458_){
_start:
{
lean_object* v___x_4460_; 
v___x_4460_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(v_declName_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_);
if (lean_ptr_tag(v___x_4460_) == 0)
{
lean_object* v_a_4461_; lean_object* v___x_4463_; uint8_t v_isShared_4464_; uint8_t v_isSharedCheck_4476_; 
v_a_4461_ = lean_ctor_get(v___x_4460_, 0);
v_isSharedCheck_4476_ = !lean_is_exclusive(v___x_4460_);
if (v_isSharedCheck_4476_ == 0)
{
v___x_4463_ = v___x_4460_;
v_isShared_4464_ = v_isSharedCheck_4476_;
goto v_resetjp_4462_;
}
else
{
lean_inc(v_a_4461_);
lean_dec(v___x_4460_);
v___x_4463_ = lean_box(0);
v_isShared_4464_ = v_isSharedCheck_4476_;
goto v_resetjp_4462_;
}
v_resetjp_4462_:
{
if (lean_obj_tag(v_a_4461_) == 5)
{
lean_object* v_val_4465_; uint8_t v_hasLargeElim_4466_; lean_object* v___x_4467_; lean_object* v___x_4469_; 
v_val_4465_ = lean_ctor_get(v_a_4461_, 0);
lean_inc_ref(v_val_4465_);
lean_dec_ref_known(v_a_4461_, 1);
v_hasLargeElim_4466_ = lean_ctor_get_uint8(v_val_4465_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_4465_);
v___x_4467_ = lean_box(v_hasLargeElim_4466_);
if (v_isShared_4464_ == 0)
{
lean_ctor_set(v___x_4463_, 0, v___x_4467_);
v___x_4469_ = v___x_4463_;
goto v_reusejp_4468_;
}
else
{
lean_object* v_reuseFailAlloc_4470_; 
v_reuseFailAlloc_4470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4470_, 0, v___x_4467_);
v___x_4469_ = v_reuseFailAlloc_4470_;
goto v_reusejp_4468_;
}
v_reusejp_4468_:
{
return v___x_4469_;
}
}
else
{
uint8_t v___x_4471_; lean_object* v___x_4472_; lean_object* v___x_4474_; 
lean_dec(v_a_4461_);
v___x_4471_ = 0;
v___x_4472_ = lean_box(v___x_4471_);
if (v_isShared_4464_ == 0)
{
lean_ctor_set(v___x_4463_, 0, v___x_4472_);
v___x_4474_ = v___x_4463_;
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
}
}
else
{
lean_object* v_a_4477_; lean_object* v___x_4479_; uint8_t v_isShared_4480_; uint8_t v_isSharedCheck_4484_; 
v_a_4477_ = lean_ctor_get(v___x_4460_, 0);
v_isSharedCheck_4484_ = !lean_is_exclusive(v___x_4460_);
if (v_isSharedCheck_4484_ == 0)
{
v___x_4479_ = v___x_4460_;
v_isShared_4480_ = v_isSharedCheck_4484_;
goto v_resetjp_4478_;
}
else
{
lean_inc(v_a_4477_);
lean_dec(v___x_4460_);
v___x_4479_ = lean_box(0);
v_isShared_4480_ = v_isSharedCheck_4484_;
goto v_resetjp_4478_;
}
v_resetjp_4478_:
{
lean_object* v___x_4482_; 
if (v_isShared_4480_ == 0)
{
v___x_4482_ = v___x_4479_;
goto v_reusejp_4481_;
}
else
{
lean_object* v_reuseFailAlloc_4483_; 
v_reuseFailAlloc_4483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4483_, 0, v_a_4477_);
v___x_4482_ = v_reuseFailAlloc_4483_;
goto v_reusejp_4481_;
}
v_reusejp_4481_:
{
return v___x_4482_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0___boxed(lean_object* v_declName_4485_, lean_object* v___y_4486_, lean_object* v___y_4487_, lean_object* v___y_4488_, lean_object* v___y_4489_, lean_object* v___y_4490_){
_start:
{
lean_object* v_res_4491_; 
v_res_4491_ = l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0(v_declName_4485_, v___y_4486_, v___y_4487_, v___y_4488_, v___y_4489_);
lean_dec(v___y_4489_);
lean_dec_ref(v___y_4488_);
lean_dec(v___y_4487_);
lean_dec_ref(v___y_4486_);
return v_res_4491_;
}
}
static lean_object* _init_l_Lean_Meta_mkInjectiveTheorems___closed__0(void){
_start:
{
lean_object* v___x_4492_; lean_object* v___x_4493_; 
v___x_4492_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_4493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4493_, 0, v___x_4492_);
return v___x_4493_;
}
}
static lean_object* _init_l_Lean_Meta_mkInjectiveTheorems___closed__1(void){
_start:
{
lean_object* v___x_4494_; lean_object* v___x_4495_; lean_object* v___x_4496_; lean_object* v___x_4497_; 
v___x_4494_ = lean_box(1);
v___x_4495_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3);
v___x_4496_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_4497_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4497_, 0, v___x_4496_);
lean_ctor_set(v___x_4497_, 1, v___x_4495_);
lean_ctor_set(v___x_4497_, 2, v___x_4494_);
return v___x_4497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems(lean_object* v_declName_4500_, lean_object* v_a_4501_, lean_object* v_a_4502_, lean_object* v_a_4503_, lean_object* v_a_4504_){
_start:
{
lean_object* v___f_4506_; lean_object* v___x_4507_; lean_object* v_env_4508_; lean_object* v___x_4509_; lean_object* v___x_4510_; 
lean_inc(v_declName_4500_);
v___f_4506_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__0___boxed), 7, 1);
lean_closure_set(v___f_4506_, 0, v_declName_4500_);
v___x_4507_ = lean_st_ref_get(v_a_4504_);
v_env_4508_ = lean_ctor_get(v___x_4507_, 0);
lean_inc_ref(v_env_4508_);
lean_dec(v___x_4507_);
v___x_4509_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_4503_);
v___x_4510_ = l_Lean_Meta_isInductivePredicate(v_declName_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
if (lean_ptr_tag(v___x_4510_) == 0)
{
lean_object* v_a_4511_; lean_object* v___x_4512_; 
v_a_4511_ = lean_ctor_get(v___x_4510_, 0);
lean_inc(v_a_4511_);
lean_dec_ref_known(v___x_4510_, 1);
lean_inc(v_declName_4500_);
v___x_4512_ = l_Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0(v_declName_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
if (lean_ptr_tag(v___x_4512_) == 0)
{
lean_object* v_a_4513_; lean_object* v___x_4515_; uint8_t v_isShared_4516_; uint8_t v_isSharedCheck_4673_; 
v_a_4513_ = lean_ctor_get(v___x_4512_, 0);
v_isSharedCheck_4673_ = !lean_is_exclusive(v___x_4512_);
if (v_isSharedCheck_4673_ == 0)
{
v___x_4515_ = v___x_4512_;
v_isShared_4516_ = v_isSharedCheck_4673_;
goto v_resetjp_4514_;
}
else
{
lean_inc(v_a_4513_);
lean_dec(v___x_4512_);
v___x_4515_ = lean_box(0);
v_isShared_4516_ = v_isSharedCheck_4673_;
goto v_resetjp_4514_;
}
v_resetjp_4514_:
{
lean_object* v___x_4522_; uint8_t v___x_4523_; uint8_t v___x_4524_; 
v___x_4522_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem___lam__1___closed__1));
v___x_4523_ = 1;
v___x_4524_ = l_Lean_Environment_contains(v_env_4508_, v___x_4522_, v___x_4523_);
lean_dec_ref(v_env_4508_);
if (v___x_4524_ == 0)
{
lean_dec(v_a_4513_);
lean_dec(v_a_4511_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___f_4506_);
lean_dec(v_declName_4500_);
goto v___jp_4517_;
}
else
{
lean_object* v___x_4525_; uint8_t v___x_4526_; 
v___x_4525_ = l_Lean_Meta_genInjectivity;
v___x_4526_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v___x_4509_, v___x_4525_);
lean_dec_ref(v___x_4509_);
if (v___x_4526_ == 0)
{
lean_dec(v_a_4513_);
lean_dec(v_a_4511_);
lean_dec_ref(v___f_4506_);
lean_dec(v_declName_4500_);
goto v___jp_4517_;
}
else
{
uint8_t v___x_4527_; 
v___x_4527_ = lean_unbox(v_a_4511_);
lean_dec(v_a_4511_);
if (v___x_4527_ == 0)
{
uint8_t v___x_4528_; 
v___x_4528_ = lean_unbox(v_a_4513_);
if (v___x_4528_ == 0)
{
lean_dec(v_a_4513_);
lean_dec_ref(v___f_4506_);
lean_dec(v_declName_4500_);
goto v___jp_4517_;
}
else
{
lean_object* v_toCold_4529_; lean_object* v_options_4530_; uint8_t v_hasTrace_4531_; 
lean_del_object(v___x_4515_);
v_toCold_4529_ = lean_ctor_get(v_a_4503_, 0);
v_options_4530_ = lean_ctor_get(v_toCold_4529_, 2);
v_hasTrace_4531_ = lean_ctor_get_uint8(v_options_4530_, sizeof(void*)*1);
if (v_hasTrace_4531_ == 0)
{
lean_object* v___x_4532_; 
lean_dec_ref(v___f_4506_);
v___x_4532_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
if (lean_ptr_tag(v___x_4532_) == 0)
{
lean_object* v_a_4533_; lean_object* v___x_4535_; uint8_t v_isShared_4536_; uint8_t v_isSharedCheck_4549_; 
v_a_4533_ = lean_ctor_get(v___x_4532_, 0);
v_isSharedCheck_4549_ = !lean_is_exclusive(v___x_4532_);
if (v_isSharedCheck_4549_ == 0)
{
v___x_4535_ = v___x_4532_;
v_isShared_4536_ = v_isSharedCheck_4549_;
goto v_resetjp_4534_;
}
else
{
lean_inc(v_a_4533_);
lean_dec(v___x_4532_);
v___x_4535_ = lean_box(0);
v_isShared_4536_ = v_isSharedCheck_4549_;
goto v_resetjp_4534_;
}
v_resetjp_4534_:
{
uint8_t v_isUnsafe_4537_; 
v_isUnsafe_4537_ = lean_ctor_get_uint8(v_a_4533_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4537_ == 0)
{
lean_object* v_ctors_4538_; lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; lean_object* v___f_4543_; lean_object* v___x_4544_; 
lean_del_object(v___x_4535_);
v_ctors_4538_ = lean_ctor_get(v_a_4533_, 4);
lean_inc(v_ctors_4538_);
lean_dec(v_a_4533_);
v___x_4539_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_4540_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_4541_ = lean_box(0);
v___x_4542_ = lean_box(v_isUnsafe_4537_);
v___f_4543_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4543_, 0, v_a_4513_);
lean_closure_set(v___f_4543_, 1, v___x_4542_);
lean_closure_set(v___f_4543_, 2, v_ctors_4538_);
lean_closure_set(v___f_4543_, 3, v___x_4541_);
v___x_4544_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_4539_, v___x_4540_, v___f_4543_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
return v___x_4544_;
}
else
{
lean_object* v___x_4545_; lean_object* v___x_4547_; 
lean_dec(v_a_4533_);
lean_dec(v_a_4513_);
v___x_4545_ = lean_box(0);
if (v_isShared_4536_ == 0)
{
lean_ctor_set(v___x_4535_, 0, v___x_4545_);
v___x_4547_ = v___x_4535_;
goto v_reusejp_4546_;
}
else
{
lean_object* v_reuseFailAlloc_4548_; 
v_reuseFailAlloc_4548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4548_, 0, v___x_4545_);
v___x_4547_ = v_reuseFailAlloc_4548_;
goto v_reusejp_4546_;
}
v_reusejp_4546_:
{
return v___x_4547_;
}
}
}
}
else
{
lean_object* v_a_4550_; lean_object* v___x_4552_; uint8_t v_isShared_4553_; uint8_t v_isSharedCheck_4557_; 
lean_dec(v_a_4513_);
v_a_4550_ = lean_ctor_get(v___x_4532_, 0);
v_isSharedCheck_4557_ = !lean_is_exclusive(v___x_4532_);
if (v_isSharedCheck_4557_ == 0)
{
v___x_4552_ = v___x_4532_;
v_isShared_4553_ = v_isSharedCheck_4557_;
goto v_resetjp_4551_;
}
else
{
lean_inc(v_a_4550_);
lean_dec(v___x_4532_);
v___x_4552_ = lean_box(0);
v_isShared_4553_ = v_isSharedCheck_4557_;
goto v_resetjp_4551_;
}
v_resetjp_4551_:
{
lean_object* v___x_4555_; 
if (v_isShared_4553_ == 0)
{
v___x_4555_ = v___x_4552_;
goto v_reusejp_4554_;
}
else
{
lean_object* v_reuseFailAlloc_4556_; 
v_reuseFailAlloc_4556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4556_, 0, v_a_4550_);
v___x_4555_ = v_reuseFailAlloc_4556_;
goto v_reusejp_4554_;
}
v_reusejp_4554_:
{
return v___x_4555_;
}
}
}
}
else
{
lean_object* v_inheritedTraceOptions_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; uint8_t v___x_4562_; lean_object* v___y_4564_; lean_object* v___y_4565_; lean_object* v_a_4566_; lean_object* v___y_4579_; lean_object* v___y_4580_; lean_object* v_a_4581_; lean_object* v___y_4584_; lean_object* v___y_4585_; lean_object* v_a_4586_; lean_object* v___y_4589_; lean_object* v___y_4590_; lean_object* v_a_4591_; lean_object* v___y_4601_; lean_object* v___y_4602_; lean_object* v_a_4603_; lean_object* v___y_4606_; lean_object* v___y_4607_; lean_object* v_a_4608_; 
v_inheritedTraceOptions_4558_ = lean_ctor_get(v_toCold_4529_, 11);
v___x_4559_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_4560_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__3___closed__0));
v___x_4561_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__3);
v___x_4562_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4558_, v_options_4530_, v___x_4561_);
if (v___x_4562_ == 0)
{
lean_object* v___x_4645_; uint8_t v___x_4646_; 
v___x_4645_ = l_Lean_trace_profiler;
v___x_4646_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_4530_, v___x_4645_);
if (v___x_4646_ == 0)
{
lean_object* v___x_4647_; 
lean_dec_ref(v___f_4506_);
v___x_4647_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
if (lean_ptr_tag(v___x_4647_) == 0)
{
lean_object* v_a_4648_; lean_object* v___x_4650_; uint8_t v_isShared_4651_; uint8_t v_isSharedCheck_4664_; 
v_a_4648_ = lean_ctor_get(v___x_4647_, 0);
v_isSharedCheck_4664_ = !lean_is_exclusive(v___x_4647_);
if (v_isSharedCheck_4664_ == 0)
{
v___x_4650_ = v___x_4647_;
v_isShared_4651_ = v_isSharedCheck_4664_;
goto v_resetjp_4649_;
}
else
{
lean_inc(v_a_4648_);
lean_dec(v___x_4647_);
v___x_4650_ = lean_box(0);
v_isShared_4651_ = v_isSharedCheck_4664_;
goto v_resetjp_4649_;
}
v_resetjp_4649_:
{
uint8_t v_isUnsafe_4652_; 
v_isUnsafe_4652_ = lean_ctor_get_uint8(v_a_4648_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4652_ == 0)
{
lean_object* v_ctors_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___f_4658_; lean_object* v___x_4659_; 
lean_del_object(v___x_4650_);
v_ctors_4653_ = lean_ctor_get(v_a_4648_, 4);
lean_inc(v_ctors_4653_);
lean_dec(v_a_4648_);
v___x_4654_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_4655_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_4656_ = lean_box(0);
v___x_4657_ = lean_box(v_isUnsafe_4652_);
v___f_4658_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4658_, 0, v_a_4513_);
lean_closure_set(v___f_4658_, 1, v___x_4657_);
lean_closure_set(v___f_4658_, 2, v_ctors_4653_);
lean_closure_set(v___f_4658_, 3, v___x_4656_);
v___x_4659_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_4654_, v___x_4655_, v___f_4658_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
return v___x_4659_;
}
else
{
lean_object* v___x_4660_; lean_object* v___x_4662_; 
lean_dec(v_a_4648_);
lean_dec(v_a_4513_);
v___x_4660_ = lean_box(0);
if (v_isShared_4651_ == 0)
{
lean_ctor_set(v___x_4650_, 0, v___x_4660_);
v___x_4662_ = v___x_4650_;
goto v_reusejp_4661_;
}
else
{
lean_object* v_reuseFailAlloc_4663_; 
v_reuseFailAlloc_4663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4663_, 0, v___x_4660_);
v___x_4662_ = v_reuseFailAlloc_4663_;
goto v_reusejp_4661_;
}
v_reusejp_4661_:
{
return v___x_4662_;
}
}
}
}
else
{
lean_object* v_a_4665_; lean_object* v___x_4667_; uint8_t v_isShared_4668_; uint8_t v_isSharedCheck_4672_; 
lean_dec(v_a_4513_);
v_a_4665_ = lean_ctor_get(v___x_4647_, 0);
v_isSharedCheck_4672_ = !lean_is_exclusive(v___x_4647_);
if (v_isSharedCheck_4672_ == 0)
{
v___x_4667_ = v___x_4647_;
v_isShared_4668_ = v_isSharedCheck_4672_;
goto v_resetjp_4666_;
}
else
{
lean_inc(v_a_4665_);
lean_dec(v___x_4647_);
v___x_4667_ = lean_box(0);
v_isShared_4668_ = v_isSharedCheck_4672_;
goto v_resetjp_4666_;
}
v_resetjp_4666_:
{
lean_object* v___x_4670_; 
if (v_isShared_4668_ == 0)
{
v___x_4670_ = v___x_4667_;
goto v_reusejp_4669_;
}
else
{
lean_object* v_reuseFailAlloc_4671_; 
v_reuseFailAlloc_4671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4671_, 0, v_a_4665_);
v___x_4670_ = v_reuseFailAlloc_4671_;
goto v_reusejp_4669_;
}
v_reusejp_4669_:
{
return v___x_4670_;
}
}
}
}
else
{
goto v___jp_4610_;
}
}
else
{
goto v___jp_4610_;
}
v___jp_4563_:
{
lean_object* v___x_4567_; double v___x_4568_; double v___x_4569_; double v___x_4570_; double v___x_4571_; double v___x_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; lean_object* v___x_4577_; 
v___x_4567_ = lean_io_mono_nanos_now();
v___x_4568_ = lean_float_of_nat(v___y_4564_);
lean_dec(v___y_4564_);
v___x_4569_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4570_ = lean_float_div(v___x_4568_, v___x_4569_);
v___x_4571_ = lean_float_of_nat(v___x_4567_);
lean_dec(v___x_4567_);
v___x_4572_ = lean_float_div(v___x_4571_, v___x_4569_);
v___x_4573_ = lean_box_float(v___x_4570_);
v___x_4574_ = lean_box_float(v___x_4572_);
v___x_4575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4575_, 0, v___x_4573_);
lean_ctor_set(v___x_4575_, 1, v___x_4574_);
v___x_4576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4576_, 0, v_a_4566_);
lean_ctor_set(v___x_4576_, 1, v___x_4575_);
v___x_4577_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v___x_4559_, v___x_4523_, v___x_4560_, v_options_4530_, v___x_4562_, v___y_4565_, v___f_4506_, v___x_4576_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
return v___x_4577_;
}
v___jp_4578_:
{
lean_object* v___x_4582_; 
v___x_4582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4582_, 0, v_a_4581_);
v___y_4564_ = v___y_4579_;
v___y_4565_ = v___y_4580_;
v_a_4566_ = v___x_4582_;
goto v___jp_4563_;
}
v___jp_4583_:
{
lean_object* v___x_4587_; 
v___x_4587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4587_, 0, v_a_4586_);
v___y_4564_ = v___y_4584_;
v___y_4565_ = v___y_4585_;
v_a_4566_ = v___x_4587_;
goto v___jp_4563_;
}
v___jp_4588_:
{
lean_object* v___x_4592_; double v___x_4593_; double v___x_4594_; lean_object* v___x_4595_; lean_object* v___x_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; 
v___x_4592_ = lean_io_get_num_heartbeats();
v___x_4593_ = lean_float_of_nat(v___y_4589_);
lean_dec(v___y_4589_);
v___x_4594_ = lean_float_of_nat(v___x_4592_);
lean_dec(v___x_4592_);
v___x_4595_ = lean_box_float(v___x_4593_);
v___x_4596_ = lean_box_float(v___x_4594_);
v___x_4597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4597_, 0, v___x_4595_);
lean_ctor_set(v___x_4597_, 1, v___x_4596_);
v___x_4598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4598_, 0, v_a_4591_);
lean_ctor_set(v___x_4598_, 1, v___x_4597_);
v___x_4599_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__7(v___x_4559_, v___x_4523_, v___x_4560_, v_options_4530_, v___x_4562_, v___y_4590_, v___f_4506_, v___x_4598_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
return v___x_4599_;
}
v___jp_4600_:
{
lean_object* v___x_4604_; 
v___x_4604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4604_, 0, v_a_4603_);
v___y_4589_ = v___y_4601_;
v___y_4590_ = v___y_4602_;
v_a_4591_ = v___x_4604_;
goto v___jp_4588_;
}
v___jp_4605_:
{
lean_object* v___x_4609_; 
v___x_4609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4609_, 0, v_a_4608_);
v___y_4589_ = v___y_4606_;
v___y_4590_ = v___y_4607_;
v_a_4591_ = v___x_4609_;
goto v___jp_4588_;
}
v___jp_4610_:
{
lean_object* v___x_4611_; lean_object* v_a_4612_; lean_object* v___x_4613_; uint8_t v___x_4614_; 
v___x_4611_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__5___redArg(v_a_4504_);
v_a_4612_ = lean_ctor_get(v___x_4611_, 0);
lean_inc(v_a_4612_);
lean_dec_ref(v___x_4611_);
v___x_4613_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4614_ = l_Lean_Option_get___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__6(v_options_4530_, v___x_4613_);
if (v___x_4614_ == 0)
{
lean_object* v___x_4615_; lean_object* v___x_4616_; 
v___x_4615_ = lean_io_mono_nanos_now();
v___x_4616_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
if (lean_ptr_tag(v___x_4616_) == 0)
{
lean_object* v_a_4617_; uint8_t v_isUnsafe_4618_; 
v_a_4617_ = lean_ctor_get(v___x_4616_, 0);
lean_inc(v_a_4617_);
lean_dec_ref_known(v___x_4616_, 1);
v_isUnsafe_4618_ = lean_ctor_get_uint8(v_a_4617_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4618_ == 0)
{
lean_object* v_ctors_4619_; lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; lean_object* v___x_4623_; lean_object* v___f_4624_; lean_object* v___x_4625_; 
v_ctors_4619_ = lean_ctor_get(v_a_4617_, 4);
lean_inc(v_ctors_4619_);
lean_dec(v_a_4617_);
v___x_4620_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_4621_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_4622_ = lean_box(0);
v___x_4623_ = lean_box(v_isUnsafe_4618_);
v___f_4624_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4624_, 0, v_a_4513_);
lean_closure_set(v___f_4624_, 1, v___x_4623_);
lean_closure_set(v___f_4624_, 2, v_ctors_4619_);
lean_closure_set(v___f_4624_, 3, v___x_4622_);
v___x_4625_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_4620_, v___x_4621_, v___f_4624_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
if (lean_ptr_tag(v___x_4625_) == 0)
{
lean_object* v_a_4626_; 
v_a_4626_ = lean_ctor_get(v___x_4625_, 0);
lean_inc(v_a_4626_);
lean_dec_ref_known(v___x_4625_, 1);
v___y_4584_ = v___x_4615_;
v___y_4585_ = v_a_4612_;
v_a_4586_ = v_a_4626_;
goto v___jp_4583_;
}
else
{
lean_object* v_a_4627_; 
v_a_4627_ = lean_ctor_get(v___x_4625_, 0);
lean_inc(v_a_4627_);
lean_dec_ref_known(v___x_4625_, 1);
v___y_4579_ = v___x_4615_;
v___y_4580_ = v_a_4612_;
v_a_4581_ = v_a_4627_;
goto v___jp_4578_;
}
}
else
{
lean_object* v___x_4628_; 
lean_dec(v_a_4617_);
lean_dec(v_a_4513_);
v___x_4628_ = lean_box(0);
v___y_4584_ = v___x_4615_;
v___y_4585_ = v_a_4612_;
v_a_4586_ = v___x_4628_;
goto v___jp_4583_;
}
}
else
{
lean_object* v_a_4629_; 
lean_dec(v_a_4513_);
v_a_4629_ = lean_ctor_get(v___x_4616_, 0);
lean_inc(v_a_4629_);
lean_dec_ref_known(v___x_4616_, 1);
v___y_4579_ = v___x_4615_;
v___y_4580_ = v_a_4612_;
v_a_4581_ = v_a_4629_;
goto v___jp_4578_;
}
}
else
{
lean_object* v___x_4630_; lean_object* v___x_4631_; 
v___x_4630_ = lean_io_get_num_heartbeats();
v___x_4631_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_mkInjectiveTheorems_spec__1(v_declName_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
if (lean_ptr_tag(v___x_4631_) == 0)
{
lean_object* v_a_4632_; uint8_t v_isUnsafe_4633_; 
v_a_4632_ = lean_ctor_get(v___x_4631_, 0);
lean_inc(v_a_4632_);
lean_dec_ref_known(v___x_4631_, 1);
v_isUnsafe_4633_ = lean_ctor_get_uint8(v_a_4632_, sizeof(void*)*6 + 1);
if (v_isUnsafe_4633_ == 0)
{
lean_object* v_ctors_4634_; lean_object* v___x_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; lean_object* v___x_4638_; lean_object* v___f_4639_; lean_object* v___x_4640_; 
v_ctors_4634_ = lean_ctor_get(v_a_4632_, 4);
lean_inc(v_ctors_4634_);
lean_dec(v_a_4632_);
v___x_4635_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_4636_ = ((lean_object*)(l_Lean_Meta_mkInjectiveTheorems___closed__2));
v___x_4637_ = lean_box(0);
v___x_4638_ = lean_box(v_isUnsafe_4633_);
v___f_4639_ = lean_alloc_closure((void*)(l_Lean_Meta_mkInjectiveTheorems___lam__1___boxed), 9, 4);
lean_closure_set(v___f_4639_, 0, v_a_4513_);
lean_closure_set(v___f_4639_, 1, v___x_4638_);
lean_closure_set(v___f_4639_, 2, v_ctors_4634_);
lean_closure_set(v___f_4639_, 3, v___x_4637_);
v___x_4640_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkInjectiveTheorems_spec__5___redArg(v___x_4635_, v___x_4636_, v___f_4639_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
if (lean_ptr_tag(v___x_4640_) == 0)
{
lean_object* v_a_4641_; 
v_a_4641_ = lean_ctor_get(v___x_4640_, 0);
lean_inc(v_a_4641_);
lean_dec_ref_known(v___x_4640_, 1);
v___y_4601_ = v___x_4630_;
v___y_4602_ = v_a_4612_;
v_a_4603_ = v_a_4641_;
goto v___jp_4600_;
}
else
{
lean_object* v_a_4642_; 
v_a_4642_ = lean_ctor_get(v___x_4640_, 0);
lean_inc(v_a_4642_);
lean_dec_ref_known(v___x_4640_, 1);
v___y_4606_ = v___x_4630_;
v___y_4607_ = v_a_4612_;
v_a_4608_ = v_a_4642_;
goto v___jp_4605_;
}
}
else
{
lean_object* v___x_4643_; 
lean_dec(v_a_4632_);
lean_dec(v_a_4513_);
v___x_4643_ = lean_box(0);
v___y_4601_ = v___x_4630_;
v___y_4602_ = v_a_4612_;
v_a_4603_ = v___x_4643_;
goto v___jp_4600_;
}
}
else
{
lean_object* v_a_4644_; 
lean_dec(v_a_4513_);
v_a_4644_ = lean_ctor_get(v___x_4631_, 0);
lean_inc(v_a_4644_);
lean_dec_ref_known(v___x_4631_, 1);
v___y_4606_ = v___x_4630_;
v___y_4607_ = v_a_4612_;
v_a_4608_ = v_a_4644_;
goto v___jp_4605_;
}
}
}
}
}
}
else
{
lean_dec(v_a_4513_);
lean_dec_ref(v___f_4506_);
lean_dec(v_declName_4500_);
goto v___jp_4517_;
}
}
}
v___jp_4517_:
{
lean_object* v___x_4518_; lean_object* v___x_4520_; 
v___x_4518_ = lean_box(0);
if (v_isShared_4516_ == 0)
{
lean_ctor_set(v___x_4515_, 0, v___x_4518_);
v___x_4520_ = v___x_4515_;
goto v_reusejp_4519_;
}
else
{
lean_object* v_reuseFailAlloc_4521_; 
v_reuseFailAlloc_4521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4521_, 0, v___x_4518_);
v___x_4520_ = v_reuseFailAlloc_4521_;
goto v_reusejp_4519_;
}
v_reusejp_4519_:
{
return v___x_4520_;
}
}
}
}
else
{
lean_object* v_a_4674_; lean_object* v___x_4676_; uint8_t v_isShared_4677_; uint8_t v_isSharedCheck_4681_; 
lean_dec(v_a_4511_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v_env_4508_);
lean_dec_ref(v___f_4506_);
lean_dec(v_declName_4500_);
v_a_4674_ = lean_ctor_get(v___x_4512_, 0);
v_isSharedCheck_4681_ = !lean_is_exclusive(v___x_4512_);
if (v_isSharedCheck_4681_ == 0)
{
v___x_4676_ = v___x_4512_;
v_isShared_4677_ = v_isSharedCheck_4681_;
goto v_resetjp_4675_;
}
else
{
lean_inc(v_a_4674_);
lean_dec(v___x_4512_);
v___x_4676_ = lean_box(0);
v_isShared_4677_ = v_isSharedCheck_4681_;
goto v_resetjp_4675_;
}
v_resetjp_4675_:
{
lean_object* v___x_4679_; 
if (v_isShared_4677_ == 0)
{
v___x_4679_ = v___x_4676_;
goto v_reusejp_4678_;
}
else
{
lean_object* v_reuseFailAlloc_4680_; 
v_reuseFailAlloc_4680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4680_, 0, v_a_4674_);
v___x_4679_ = v_reuseFailAlloc_4680_;
goto v_reusejp_4678_;
}
v_reusejp_4678_:
{
return v___x_4679_;
}
}
}
}
else
{
lean_object* v_a_4682_; lean_object* v___x_4684_; uint8_t v_isShared_4685_; uint8_t v_isSharedCheck_4689_; 
lean_dec_ref(v___x_4509_);
lean_dec_ref(v_env_4508_);
lean_dec_ref(v___f_4506_);
lean_dec(v_declName_4500_);
v_a_4682_ = lean_ctor_get(v___x_4510_, 0);
v_isSharedCheck_4689_ = !lean_is_exclusive(v___x_4510_);
if (v_isSharedCheck_4689_ == 0)
{
v___x_4684_ = v___x_4510_;
v_isShared_4685_ = v_isSharedCheck_4689_;
goto v_resetjp_4683_;
}
else
{
lean_inc(v_a_4682_);
lean_dec(v___x_4510_);
v___x_4684_ = lean_box(0);
v_isShared_4685_ = v_isSharedCheck_4689_;
goto v_resetjp_4683_;
}
v_resetjp_4683_:
{
lean_object* v___x_4687_; 
if (v_isShared_4685_ == 0)
{
v___x_4687_ = v___x_4684_;
goto v_reusejp_4686_;
}
else
{
lean_object* v_reuseFailAlloc_4688_; 
v_reuseFailAlloc_4688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4688_, 0, v_a_4682_);
v___x_4687_ = v_reuseFailAlloc_4688_;
goto v_reusejp_4686_;
}
v_reusejp_4686_:
{
return v___x_4687_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkInjectiveTheorems___boxed(lean_object* v_declName_4690_, lean_object* v_a_4691_, lean_object* v_a_4692_, lean_object* v_a_4693_, lean_object* v_a_4694_, lean_object* v_a_4695_){
_start:
{
lean_object* v_res_4696_; 
v_res_4696_ = l_Lean_Meta_mkInjectiveTheorems(v_declName_4690_, v_a_4691_, v_a_4692_, v_a_4693_, v_a_4694_);
lean_dec(v_a_4694_);
lean_dec_ref(v_a_4693_);
lean_dec(v_a_4692_);
lean_dec_ref(v_a_4691_);
return v_res_4696_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__6(lean_object* v_00_u03b2_4697_){
_start:
{
lean_object* v___x_4698_; 
v___x_4698_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
return v___x_4698_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3(lean_object* v_00_u03b1_4699_, lean_object* v_x_4700_, uint8_t v_isExporting_4701_, lean_object* v___y_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_){
_start:
{
lean_object* v___x_4707_; 
v___x_4707_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg(v_x_4700_, v_isExporting_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_);
return v___x_4707_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___boxed(lean_object* v_00_u03b1_4708_, lean_object* v_x_4709_, lean_object* v_isExporting_4710_, lean_object* v___y_4711_, lean_object* v___y_4712_, lean_object* v___y_4713_, lean_object* v___y_4714_, lean_object* v___y_4715_){
_start:
{
uint8_t v_isExporting_boxed_4716_; lean_object* v_res_4717_; 
v_isExporting_boxed_4716_ = lean_unbox(v_isExporting_4710_);
v_res_4717_ = l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3(v_00_u03b1_4708_, v_x_4709_, v_isExporting_boxed_4716_, v___y_4711_, v___y_4712_, v___y_4713_, v___y_4714_);
lean_dec(v___y_4714_);
lean_dec_ref(v___y_4713_);
lean_dec(v___y_4712_);
lean_dec_ref(v___y_4711_);
return v_res_4717_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4(uint8_t v_a_4718_, uint8_t v___x_4719_, lean_object* v_as_4720_, lean_object* v_as_x27_4721_, lean_object* v_b_4722_, lean_object* v_a_4723_, lean_object* v___y_4724_, lean_object* v___y_4725_, lean_object* v___y_4726_, lean_object* v___y_4727_){
_start:
{
lean_object* v___x_4729_; 
v___x_4729_ = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___redArg(v_a_4718_, v___x_4719_, v_as_x27_4721_, v_b_4722_, v___y_4724_, v___y_4725_, v___y_4726_, v___y_4727_);
return v___x_4729_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4___boxed(lean_object* v_a_4730_, lean_object* v___x_4731_, lean_object* v_as_4732_, lean_object* v_as_x27_4733_, lean_object* v_b_4734_, lean_object* v_a_4735_, lean_object* v___y_4736_, lean_object* v___y_4737_, lean_object* v___y_4738_, lean_object* v___y_4739_, lean_object* v___y_4740_){
_start:
{
uint8_t v_a_19790__boxed_4741_; uint8_t v___x_19791__boxed_4742_; lean_object* v_res_4743_; 
v_a_19790__boxed_4741_ = lean_unbox(v_a_4730_);
v___x_19791__boxed_4742_ = lean_unbox(v___x_4731_);
v_res_4743_ = l_List_forIn_x27_loop___at___00Lean_Meta_mkInjectiveTheorems_spec__4(v_a_19790__boxed_4741_, v___x_19791__boxed_4742_, v_as_4732_, v_as_x27_4733_, v_b_4734_, v_a_4735_, v___y_4736_, v___y_4737_, v___y_4738_, v___y_4739_);
lean_dec(v___y_4739_);
lean_dec_ref(v___y_4738_);
lean_dec(v___y_4737_);
lean_dec_ref(v___y_4736_);
lean_dec(v_as_x27_4733_);
lean_dec(v_as_4732_);
return v_res_4743_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5_spec__8(lean_object* v_00_u03b2_4744_){
_start:
{
lean_object* v___x_4745_; 
v___x_4745_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
return v___x_4745_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg(){
_start:
{
lean_object* v___x_4747_; 
v___x_4747_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
return v___x_4747_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg___boxed(lean_object* v___dummy_4748_){
_start:
{
lean_object* v_res_4749_; 
v_res_4749_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5___redArg();
return v_res_4749_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3_spec__5(lean_object* v_00_u03b2_4750_){
_start:
{
lean_object* v___x_4751_; 
v___x_4751_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
return v___x_4751_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4752_, lean_object* v_constName_4753_, lean_object* v___y_4754_, lean_object* v___y_4755_, lean_object* v___y_4756_, lean_object* v___y_4757_){
_start:
{
lean_object* v___x_4759_; 
v___x_4759_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___redArg(v_constName_4753_, v___y_4754_, v___y_4755_, v___y_4756_, v___y_4757_);
return v___x_4759_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4760_, lean_object* v_constName_4761_, lean_object* v___y_4762_, lean_object* v___y_4763_, lean_object* v___y_4764_, lean_object* v___y_4765_, lean_object* v___y_4766_){
_start:
{
lean_object* v_res_4767_; 
v_res_4767_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2(v_00_u03b1_4760_, v_constName_4761_, v___y_4762_, v___y_4763_, v___y_4764_, v___y_4765_);
lean_dec(v___y_4765_);
lean_dec_ref(v___y_4764_);
lean_dec(v___y_4763_);
lean_dec_ref(v___y_4762_);
return v_res_4767_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9(lean_object* v_00_u03b1_4768_, lean_object* v_ref_4769_, lean_object* v_constName_4770_, lean_object* v___y_4771_, lean_object* v___y_4772_, lean_object* v___y_4773_, lean_object* v___y_4774_){
_start:
{
lean_object* v___x_4776_; 
v___x_4776_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg(v_ref_4769_, v_constName_4770_, v___y_4771_, v___y_4772_, v___y_4773_, v___y_4774_);
return v___x_4776_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___boxed(lean_object* v_00_u03b1_4777_, lean_object* v_ref_4778_, lean_object* v_constName_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_){
_start:
{
lean_object* v_res_4785_; 
v_res_4785_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9(v_00_u03b1_4777_, v_ref_4778_, v_constName_4779_, v___y_4780_, v___y_4781_, v___y_4782_, v___y_4783_);
lean_dec(v___y_4783_);
lean_dec_ref(v___y_4782_);
lean_dec(v___y_4781_);
lean_dec_ref(v___y_4780_);
lean_dec(v_ref_4778_);
return v_res_4785_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12(lean_object* v_00_u03b1_4786_, lean_object* v_ref_4787_, lean_object* v_msg_4788_, lean_object* v_declHint_4789_, lean_object* v___y_4790_, lean_object* v___y_4791_, lean_object* v___y_4792_, lean_object* v___y_4793_){
_start:
{
lean_object* v___x_4795_; 
v___x_4795_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___redArg(v_ref_4787_, v_msg_4788_, v_declHint_4789_, v___y_4790_, v___y_4791_, v___y_4792_, v___y_4793_);
return v___x_4795_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12___boxed(lean_object* v_00_u03b1_4796_, lean_object* v_ref_4797_, lean_object* v_msg_4798_, lean_object* v_declHint_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_, lean_object* v___y_4804_){
_start:
{
lean_object* v_res_4805_; 
v_res_4805_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12(v_00_u03b1_4796_, v_ref_4797_, v_msg_4798_, v_declHint_4799_, v___y_4800_, v___y_4801_, v___y_4802_, v___y_4803_);
lean_dec(v___y_4803_);
lean_dec_ref(v___y_4802_);
lean_dec(v___y_4801_);
lean_dec_ref(v___y_4800_);
lean_dec(v_ref_4797_);
return v_res_4805_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14(lean_object* v_msg_4806_, lean_object* v_declHint_4807_, lean_object* v___y_4808_, lean_object* v___y_4809_, lean_object* v___y_4810_, lean_object* v___y_4811_){
_start:
{
lean_object* v___x_4813_; 
v___x_4813_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg(v_msg_4806_, v_declHint_4807_, v___y_4811_);
return v___x_4813_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___boxed(lean_object* v_msg_4814_, lean_object* v_declHint_4815_, lean_object* v___y_4816_, lean_object* v___y_4817_, lean_object* v___y_4818_, lean_object* v___y_4819_, lean_object* v___y_4820_){
_start:
{
lean_object* v_res_4821_; 
v_res_4821_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14(v_msg_4814_, v_declHint_4815_, v___y_4816_, v___y_4817_, v___y_4818_, v___y_4819_);
lean_dec(v___y_4819_);
lean_dec_ref(v___y_4818_);
lean_dec(v___y_4817_);
lean_dec_ref(v___y_4816_);
return v_res_4821_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14(lean_object* v_00_u03b1_4822_, lean_object* v_ref_4823_, lean_object* v_msg_4824_, lean_object* v___y_4825_, lean_object* v___y_4826_, lean_object* v___y_4827_, lean_object* v___y_4828_){
_start:
{
lean_object* v___x_4830_; 
v___x_4830_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___redArg(v_ref_4823_, v_msg_4824_, v___y_4825_, v___y_4826_, v___y_4827_, v___y_4828_);
return v___x_4830_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14___boxed(lean_object* v_00_u03b1_4831_, lean_object* v_ref_4832_, lean_object* v_msg_4833_, lean_object* v___y_4834_, lean_object* v___y_4835_, lean_object* v___y_4836_, lean_object* v___y_4837_, lean_object* v___y_4838_){
_start:
{
lean_object* v_res_4839_; 
v_res_4839_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__14(v_00_u03b1_4831_, v_ref_4832_, v_msg_4833_, v___y_4834_, v___y_4835_, v___y_4836_, v___y_4837_);
lean_dec(v___y_4837_);
lean_dec_ref(v___y_4836_);
lean_dec(v___y_4835_);
lean_dec_ref(v___y_4834_);
lean_dec(v_ref_4832_);
return v_res_4839_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4880_; lean_object* v___x_4881_; lean_object* v___x_4882_; 
v___x_4880_ = lean_unsigned_to_nat(4172903888u);
v___x_4881_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_));
v___x_4882_ = l_Lean_Name_num___override(v___x_4881_, v___x_4880_);
return v___x_4882_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4884_; lean_object* v___x_4885_; lean_object* v___x_4886_; 
v___x_4884_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_));
v___x_4885_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
v___x_4886_ = l_Lean_Name_str___override(v___x_4885_, v___x_4884_);
return v___x_4886_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4888_; lean_object* v___x_4889_; lean_object* v___x_4890_; 
v___x_4888_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_));
v___x_4889_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
v___x_4890_ = l_Lean_Name_str___override(v___x_4889_, v___x_4888_);
return v___x_4890_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4891_; lean_object* v___x_4892_; lean_object* v___x_4893_; 
v___x_4891_ = lean_unsigned_to_nat(2u);
v___x_4892_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
v___x_4893_ = l_Lean_Name_num___override(v___x_4892_, v___x_4891_);
return v___x_4893_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4895_; uint8_t v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; 
v___x_4895_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___closed__2));
v___x_4896_ = 0;
v___x_4897_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_);
v___x_4898_ = l_Lean_registerTraceClass(v___x_4895_, v___x_4896_, v___x_4897_);
return v___x_4898_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2____boxed(lean_object* v_a_4899_){
_start:
{
lean_object* v_res_4900_; 
v_res_4900_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_4172903888____hygCtx___hyg_2_();
return v_res_4900_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(lean_object* v_a_4901_, lean_object* v_b_4902_){
_start:
{
lean_object* v_array_4903_; lean_object* v_start_4904_; lean_object* v_stop_4905_; lean_object* v___x_4907_; uint8_t v_isShared_4908_; uint8_t v_isSharedCheck_4918_; 
v_array_4903_ = lean_ctor_get(v_a_4901_, 0);
v_start_4904_ = lean_ctor_get(v_a_4901_, 1);
v_stop_4905_ = lean_ctor_get(v_a_4901_, 2);
v_isSharedCheck_4918_ = !lean_is_exclusive(v_a_4901_);
if (v_isSharedCheck_4918_ == 0)
{
v___x_4907_ = v_a_4901_;
v_isShared_4908_ = v_isSharedCheck_4918_;
goto v_resetjp_4906_;
}
else
{
lean_inc(v_stop_4905_);
lean_inc(v_start_4904_);
lean_inc(v_array_4903_);
lean_dec(v_a_4901_);
v___x_4907_ = lean_box(0);
v_isShared_4908_ = v_isSharedCheck_4918_;
goto v_resetjp_4906_;
}
v_resetjp_4906_:
{
uint8_t v___x_4909_; 
v___x_4909_ = lean_nat_dec_lt(v_start_4904_, v_stop_4905_);
if (v___x_4909_ == 0)
{
lean_del_object(v___x_4907_);
lean_dec(v_stop_4905_);
lean_dec(v_start_4904_);
lean_dec_ref(v_array_4903_);
return v_b_4902_;
}
else
{
lean_object* v___x_4910_; lean_object* v___x_4911_; lean_object* v___x_4913_; 
v___x_4910_ = lean_unsigned_to_nat(1u);
v___x_4911_ = lean_nat_add(v_start_4904_, v___x_4910_);
lean_inc_ref(v_array_4903_);
if (v_isShared_4908_ == 0)
{
lean_ctor_set(v___x_4907_, 1, v___x_4911_);
v___x_4913_ = v___x_4907_;
goto v_reusejp_4912_;
}
else
{
lean_object* v_reuseFailAlloc_4917_; 
v_reuseFailAlloc_4917_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4917_, 0, v_array_4903_);
lean_ctor_set(v_reuseFailAlloc_4917_, 1, v___x_4911_);
lean_ctor_set(v_reuseFailAlloc_4917_, 2, v_stop_4905_);
v___x_4913_ = v_reuseFailAlloc_4917_;
goto v_reusejp_4912_;
}
v_reusejp_4912_:
{
lean_object* v___x_4914_; lean_object* v___x_4915_; 
v___x_4914_ = lean_array_fget(v_array_4903_, v_start_4904_);
lean_dec(v_start_4904_);
lean_dec_ref(v_array_4903_);
v___x_4915_ = lean_array_push(v_b_4902_, v___x_4914_);
v_a_4901_ = v___x_4913_;
v_b_4902_ = v___x_4915_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getCtorAppIndices_x3f(lean_object* v_ctorApp_4921_, lean_object* v_a_4922_, lean_object* v_a_4923_, lean_object* v_a_4924_, lean_object* v_a_4925_){
_start:
{
lean_object* v___y_4928_; lean_object* v_lower_4929_; lean_object* v_upper_4930_; lean_object* v_typeFn_4937_; lean_object* v_typeArgs_4938_; lean_object* v___y_4939_; lean_object* v___y_4940_; lean_object* v___y_4941_; lean_object* v___y_4942_; lean_object* v___x_4975_; 
v___x_4975_ = lean_infer_type(v_ctorApp_4921_, v_a_4922_, v_a_4923_, v_a_4924_, v_a_4925_);
if (lean_ptr_tag(v___x_4975_) == 0)
{
lean_object* v_a_4976_; lean_object* v___x_4977_; 
v_a_4976_ = lean_ctor_get(v___x_4975_, 0);
lean_inc(v_a_4976_);
lean_dec_ref_known(v___x_4975_, 1);
v___x_4977_ = l_Lean_Meta_whnfD(v_a_4976_, v_a_4922_, v_a_4923_, v_a_4924_, v_a_4925_);
if (lean_ptr_tag(v___x_4977_) == 0)
{
lean_object* v_a_4978_; lean_object* v___x_4979_; uint8_t v___x_4980_; 
v_a_4978_ = lean_ctor_get(v___x_4977_, 0);
lean_inc(v_a_4978_);
lean_dec_ref_known(v___x_4977_, 1);
v___x_4979_ = l_Lean_Expr_getAppFn(v_a_4978_);
v___x_4980_ = l_Lean_Expr_isApp(v_a_4978_);
if (v___x_4980_ == 0)
{
lean_object* v___x_4981_; 
lean_dec(v_a_4978_);
v___x_4981_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v_typeFn_4937_ = v___x_4979_;
v_typeArgs_4938_ = v___x_4981_;
v___y_4939_ = v_a_4922_;
v___y_4940_ = v_a_4923_;
v___y_4941_ = v_a_4924_;
v___y_4942_ = v_a_4925_;
goto v___jp_4936_;
}
else
{
lean_object* v___x_4982_; lean_object* v___x_4983_; 
v___x_4982_ = l_Lean_Expr_getAppNumArgs(v_a_4978_);
v___x_4983_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4982_, v_a_4978_);
lean_dec(v_a_4978_);
lean_dec(v___x_4982_);
v_typeFn_4937_ = v___x_4979_;
v_typeArgs_4938_ = v___x_4983_;
v___y_4939_ = v_a_4922_;
v___y_4940_ = v_a_4923_;
v___y_4941_ = v_a_4924_;
v___y_4942_ = v_a_4925_;
goto v___jp_4936_;
}
}
else
{
lean_object* v_a_4984_; lean_object* v___x_4986_; uint8_t v_isShared_4987_; uint8_t v_isSharedCheck_4991_; 
v_a_4984_ = lean_ctor_get(v___x_4977_, 0);
v_isSharedCheck_4991_ = !lean_is_exclusive(v___x_4977_);
if (v_isSharedCheck_4991_ == 0)
{
v___x_4986_ = v___x_4977_;
v_isShared_4987_ = v_isSharedCheck_4991_;
goto v_resetjp_4985_;
}
else
{
lean_inc(v_a_4984_);
lean_dec(v___x_4977_);
v___x_4986_ = lean_box(0);
v_isShared_4987_ = v_isSharedCheck_4991_;
goto v_resetjp_4985_;
}
v_resetjp_4985_:
{
lean_object* v___x_4989_; 
if (v_isShared_4987_ == 0)
{
v___x_4989_ = v___x_4986_;
goto v_reusejp_4988_;
}
else
{
lean_object* v_reuseFailAlloc_4990_; 
v_reuseFailAlloc_4990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4990_, 0, v_a_4984_);
v___x_4989_ = v_reuseFailAlloc_4990_;
goto v_reusejp_4988_;
}
v_reusejp_4988_:
{
return v___x_4989_;
}
}
}
}
else
{
lean_object* v_a_4992_; lean_object* v___x_4994_; uint8_t v_isShared_4995_; uint8_t v_isSharedCheck_4999_; 
v_a_4992_ = lean_ctor_get(v___x_4975_, 0);
v_isSharedCheck_4999_ = !lean_is_exclusive(v___x_4975_);
if (v_isSharedCheck_4999_ == 0)
{
v___x_4994_ = v___x_4975_;
v_isShared_4995_ = v_isSharedCheck_4999_;
goto v_resetjp_4993_;
}
else
{
lean_inc(v_a_4992_);
lean_dec(v___x_4975_);
v___x_4994_ = lean_box(0);
v_isShared_4995_ = v_isSharedCheck_4999_;
goto v_resetjp_4993_;
}
v_resetjp_4993_:
{
lean_object* v___x_4997_; 
if (v_isShared_4995_ == 0)
{
v___x_4997_ = v___x_4994_;
goto v_reusejp_4996_;
}
else
{
lean_object* v_reuseFailAlloc_4998_; 
v_reuseFailAlloc_4998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4998_, 0, v_a_4992_);
v___x_4997_ = v_reuseFailAlloc_4998_;
goto v_reusejp_4996_;
}
v_reusejp_4996_:
{
return v___x_4997_;
}
}
}
v___jp_4927_:
{
lean_object* v___x_4931_; lean_object* v___x_4932_; lean_object* v___x_4933_; lean_object* v___x_4934_; lean_object* v___x_4935_; 
v___x_4931_ = l_Array_toSubarray___redArg(v___y_4928_, v_lower_4929_, v_upper_4930_);
v___x_4932_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_4933_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(v___x_4931_, v___x_4932_);
v___x_4934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4934_, 0, v___x_4933_);
v___x_4935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4935_, 0, v___x_4934_);
return v___x_4935_;
}
v___jp_4936_:
{
if (lean_ptr_tag(v_typeFn_4937_) == 4)
{
lean_object* v_declName_4943_; lean_object* v___x_4944_; 
v_declName_4943_ = lean_ctor_get(v_typeFn_4937_, 0);
lean_inc(v_declName_4943_);
lean_dec_ref_known(v_typeFn_4937_, 2);
v___x_4944_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0(v_declName_4943_, v___y_4939_, v___y_4940_, v___y_4941_, v___y_4942_);
if (lean_ptr_tag(v___x_4944_) == 0)
{
lean_object* v_a_4945_; lean_object* v___x_4947_; uint8_t v_isShared_4948_; uint8_t v_isSharedCheck_4964_; 
v_a_4945_ = lean_ctor_get(v___x_4944_, 0);
v_isSharedCheck_4964_ = !lean_is_exclusive(v___x_4944_);
if (v_isSharedCheck_4964_ == 0)
{
v___x_4947_ = v___x_4944_;
v_isShared_4948_ = v_isSharedCheck_4964_;
goto v_resetjp_4946_;
}
else
{
lean_inc(v_a_4945_);
lean_dec(v___x_4944_);
v___x_4947_ = lean_box(0);
v_isShared_4948_ = v_isSharedCheck_4964_;
goto v_resetjp_4946_;
}
v_resetjp_4946_:
{
if (lean_obj_tag(v_a_4945_) == 5)
{
lean_object* v_val_4949_; lean_object* v_numParams_4950_; lean_object* v_numIndices_4951_; lean_object* v___x_4952_; uint8_t v___x_4953_; 
v_val_4949_ = lean_ctor_get(v_a_4945_, 0);
lean_inc_ref(v_val_4949_);
lean_dec_ref_known(v_a_4945_, 1);
v_numParams_4950_ = lean_ctor_get(v_val_4949_, 1);
lean_inc(v_numParams_4950_);
v_numIndices_4951_ = lean_ctor_get(v_val_4949_, 2);
lean_inc(v_numIndices_4951_);
lean_dec_ref(v_val_4949_);
v___x_4952_ = lean_unsigned_to_nat(0u);
v___x_4953_ = lean_nat_dec_eq(v_numIndices_4951_, v___x_4952_);
lean_dec(v_numIndices_4951_);
if (v___x_4953_ == 0)
{
lean_object* v___x_4954_; uint8_t v___x_4955_; 
lean_del_object(v___x_4947_);
v___x_4954_ = lean_array_get_size(v_typeArgs_4938_);
v___x_4955_ = lean_nat_dec_le(v_numParams_4950_, v___x_4952_);
if (v___x_4955_ == 0)
{
v___y_4928_ = v_typeArgs_4938_;
v_lower_4929_ = v_numParams_4950_;
v_upper_4930_ = v___x_4954_;
goto v___jp_4927_;
}
else
{
lean_dec(v_numParams_4950_);
v___y_4928_ = v_typeArgs_4938_;
v_lower_4929_ = v___x_4952_;
v_upper_4930_ = v___x_4954_;
goto v___jp_4927_;
}
}
else
{
lean_object* v___x_4956_; lean_object* v___x_4958_; 
lean_dec(v_numParams_4950_);
lean_dec_ref(v_typeArgs_4938_);
v___x_4956_ = ((lean_object*)(l_Lean_Meta_getCtorAppIndices_x3f___closed__0));
if (v_isShared_4948_ == 0)
{
lean_ctor_set(v___x_4947_, 0, v___x_4956_);
v___x_4958_ = v___x_4947_;
goto v_reusejp_4957_;
}
else
{
lean_object* v_reuseFailAlloc_4959_; 
v_reuseFailAlloc_4959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4959_, 0, v___x_4956_);
v___x_4958_ = v_reuseFailAlloc_4959_;
goto v_reusejp_4957_;
}
v_reusejp_4957_:
{
return v___x_4958_;
}
}
}
else
{
lean_object* v___x_4960_; lean_object* v___x_4962_; 
lean_dec(v_a_4945_);
lean_dec_ref(v_typeArgs_4938_);
v___x_4960_ = lean_box(0);
if (v_isShared_4948_ == 0)
{
lean_ctor_set(v___x_4947_, 0, v___x_4960_);
v___x_4962_ = v___x_4947_;
goto v_reusejp_4961_;
}
else
{
lean_object* v_reuseFailAlloc_4963_; 
v_reuseFailAlloc_4963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4963_, 0, v___x_4960_);
v___x_4962_ = v_reuseFailAlloc_4963_;
goto v_reusejp_4961_;
}
v_reusejp_4961_:
{
return v___x_4962_;
}
}
}
}
else
{
lean_object* v_a_4965_; lean_object* v___x_4967_; uint8_t v_isShared_4968_; uint8_t v_isSharedCheck_4972_; 
lean_dec_ref(v_typeArgs_4938_);
v_a_4965_ = lean_ctor_get(v___x_4944_, 0);
v_isSharedCheck_4972_ = !lean_is_exclusive(v___x_4944_);
if (v_isSharedCheck_4972_ == 0)
{
v___x_4967_ = v___x_4944_;
v_isShared_4968_ = v_isSharedCheck_4972_;
goto v_resetjp_4966_;
}
else
{
lean_inc(v_a_4965_);
lean_dec(v___x_4944_);
v___x_4967_ = lean_box(0);
v_isShared_4968_ = v_isSharedCheck_4972_;
goto v_resetjp_4966_;
}
v_resetjp_4966_:
{
lean_object* v___x_4970_; 
if (v_isShared_4968_ == 0)
{
v___x_4970_ = v___x_4967_;
goto v_reusejp_4969_;
}
else
{
lean_object* v_reuseFailAlloc_4971_; 
v_reuseFailAlloc_4971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4971_, 0, v_a_4965_);
v___x_4970_ = v_reuseFailAlloc_4971_;
goto v_reusejp_4969_;
}
v_reusejp_4969_:
{
return v___x_4970_;
}
}
}
}
else
{
lean_object* v___x_4973_; lean_object* v___x_4974_; 
lean_dec_ref(v_typeArgs_4938_);
lean_dec_ref(v_typeFn_4937_);
v___x_4973_ = lean_box(0);
v___x_4974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4974_, 0, v___x_4973_);
return v___x_4974_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getCtorAppIndices_x3f___boxed(lean_object* v_ctorApp_5000_, lean_object* v_a_5001_, lean_object* v_a_5002_, lean_object* v_a_5003_, lean_object* v_a_5004_, lean_object* v_a_5005_){
_start:
{
lean_object* v_res_5006_; 
v_res_5006_ = l_Lean_Meta_getCtorAppIndices_x3f(v_ctorApp_5000_, v_a_5001_, v_a_5002_, v_a_5003_, v_a_5004_);
lean_dec(v_a_5004_);
lean_dec_ref(v_a_5003_);
lean_dec(v_a_5002_);
lean_dec_ref(v_a_5001_);
return v_res_5006_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0(lean_object* v_inst_5007_, lean_object* v_R_5008_, lean_object* v_a_5009_, lean_object* v_b_5010_){
_start:
{
lean_object* v___x_5011_; 
v___x_5011_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(v_a_5009_, v_b_5010_);
return v___x_5011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0___boxed(lean_object* v_i_5012_, lean_object* v_body_5013_, lean_object* v_args2_5014_, lean_object* v_ctorVal_5015_, lean_object* v_args1_5016_, lean_object* v_k_5017_, lean_object* v_b_5018_, lean_object* v___y_5019_, lean_object* v___y_5020_, lean_object* v___y_5021_, lean_object* v___y_5022_, lean_object* v___y_5023_){
_start:
{
lean_object* v_res_5024_; 
v_res_5024_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0(v_i_5012_, v_body_5013_, v_args2_5014_, v_ctorVal_5015_, v_args1_5016_, v_k_5017_, v_b_5018_, v___y_5019_, v___y_5020_, v___y_5021_, v___y_5022_);
lean_dec(v___y_5022_);
lean_dec_ref(v___y_5021_);
lean_dec(v___y_5020_);
lean_dec_ref(v___y_5019_);
lean_dec_ref(v_body_5013_);
lean_dec(v_i_5012_);
return v_res_5024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0(lean_object* v_i_5025_, lean_object* v_body_5026_, lean_object* v_args2_5027_, lean_object* v_ctorVal_5028_, lean_object* v_args1_5029_, lean_object* v_k_5030_, lean_object* v_name_5031_, uint8_t v_bi_5032_, lean_object* v_type_5033_, uint8_t v_kind_5034_, lean_object* v___y_5035_, lean_object* v___y_5036_, lean_object* v___y_5037_, lean_object* v___y_5038_){
_start:
{
lean_object* v___f_5040_; lean_object* v___x_5041_; 
v___f_5040_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0___boxed), 12, 6);
lean_closure_set(v___f_5040_, 0, v_i_5025_);
lean_closure_set(v___f_5040_, 1, v_body_5026_);
lean_closure_set(v___f_5040_, 2, v_args2_5027_);
lean_closure_set(v___f_5040_, 3, v_ctorVal_5028_);
lean_closure_set(v___f_5040_, 4, v_args1_5029_);
lean_closure_set(v___f_5040_, 5, v_k_5030_);
v___x_5041_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_5031_, v_bi_5032_, v_type_5033_, v___f_5040_, v_kind_5034_, v___y_5035_, v___y_5036_, v___y_5037_, v___y_5038_);
if (lean_ptr_tag(v___x_5041_) == 0)
{
lean_object* v_a_5042_; lean_object* v___x_5044_; uint8_t v_isShared_5045_; uint8_t v_isSharedCheck_5049_; 
v_a_5042_ = lean_ctor_get(v___x_5041_, 0);
v_isSharedCheck_5049_ = !lean_is_exclusive(v___x_5041_);
if (v_isSharedCheck_5049_ == 0)
{
v___x_5044_ = v___x_5041_;
v_isShared_5045_ = v_isSharedCheck_5049_;
goto v_resetjp_5043_;
}
else
{
lean_inc(v_a_5042_);
lean_dec(v___x_5041_);
v___x_5044_ = lean_box(0);
v_isShared_5045_ = v_isSharedCheck_5049_;
goto v_resetjp_5043_;
}
v_resetjp_5043_:
{
lean_object* v___x_5047_; 
if (v_isShared_5045_ == 0)
{
v___x_5047_ = v___x_5044_;
goto v_reusejp_5046_;
}
else
{
lean_object* v_reuseFailAlloc_5048_; 
v_reuseFailAlloc_5048_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5048_, 0, v_a_5042_);
v___x_5047_ = v_reuseFailAlloc_5048_;
goto v_reusejp_5046_;
}
v_reusejp_5046_:
{
return v___x_5047_;
}
}
}
else
{
lean_object* v_a_5050_; lean_object* v___x_5052_; uint8_t v_isShared_5053_; uint8_t v_isSharedCheck_5057_; 
v_a_5050_ = lean_ctor_get(v___x_5041_, 0);
v_isSharedCheck_5057_ = !lean_is_exclusive(v___x_5041_);
if (v_isSharedCheck_5057_ == 0)
{
v___x_5052_ = v___x_5041_;
v_isShared_5053_ = v_isSharedCheck_5057_;
goto v_resetjp_5051_;
}
else
{
lean_inc(v_a_5050_);
lean_dec(v___x_5041_);
v___x_5052_ = lean_box(0);
v_isShared_5053_ = v_isSharedCheck_5057_;
goto v_resetjp_5051_;
}
v_resetjp_5051_:
{
lean_object* v___x_5055_; 
if (v_isShared_5053_ == 0)
{
v___x_5055_ = v___x_5052_;
goto v_reusejp_5054_;
}
else
{
lean_object* v_reuseFailAlloc_5056_; 
v_reuseFailAlloc_5056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5056_, 0, v_a_5050_);
v___x_5055_ = v_reuseFailAlloc_5056_;
goto v_reusejp_5054_;
}
v_reusejp_5054_:
{
return v___x_5055_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2(lean_object* v_ctorVal_5058_, lean_object* v_args1_5059_, lean_object* v_k_5060_, lean_object* v_i_5061_, lean_object* v_type_5062_, lean_object* v_args2_5063_, lean_object* v_a_5064_, lean_object* v_a_5065_, lean_object* v_a_5066_, lean_object* v_a_5067_){
_start:
{
lean_object* v___x_5069_; uint8_t v___x_5070_; 
v___x_5069_ = lean_array_get_size(v_args1_5059_);
v___x_5070_ = lean_nat_dec_lt(v_i_5061_, v___x_5069_);
if (v___x_5070_ == 0)
{
lean_object* v___x_5071_; 
lean_dec_ref(v_type_5062_);
lean_dec(v_i_5061_);
lean_dec_ref(v_args1_5059_);
lean_dec_ref(v_ctorVal_5058_);
lean_inc(v_a_5067_);
lean_inc_ref(v_a_5066_);
lean_inc(v_a_5065_);
lean_inc_ref(v_a_5064_);
v___x_5071_ = lean_apply_6(v_k_5060_, v_args2_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, lean_box(0));
return v___x_5071_;
}
else
{
lean_object* v___x_5072_; 
v___x_5072_ = lean_whnf(v_type_5062_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_);
if (lean_ptr_tag(v___x_5072_) == 0)
{
lean_object* v_a_5073_; 
v_a_5073_ = lean_ctor_get(v___x_5072_, 0);
lean_inc(v_a_5073_);
lean_dec_ref_known(v___x_5072_, 1);
if (lean_obj_tag(v_a_5073_) == 7)
{
lean_object* v_binderName_5074_; lean_object* v_binderType_5075_; lean_object* v_body_5076_; uint8_t v___x_5077_; uint8_t v___x_5078_; lean_object* v___x_5079_; 
v_binderName_5074_ = lean_ctor_get(v_a_5073_, 0);
lean_inc(v_binderName_5074_);
v_binderType_5075_ = lean_ctor_get(v_a_5073_, 1);
lean_inc_ref(v_binderType_5075_);
v_body_5076_ = lean_ctor_get(v_a_5073_, 2);
lean_inc_ref(v_body_5076_);
lean_dec_ref_known(v_a_5073_, 3);
v___x_5077_ = 1;
v___x_5078_ = 0;
v___x_5079_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0(v_i_5061_, v_body_5076_, v_args2_5063_, v_ctorVal_5058_, v_args1_5059_, v_k_5060_, v_binderName_5074_, v___x_5077_, v_binderType_5075_, v___x_5078_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_);
return v___x_5079_;
}
else
{
lean_object* v_toConstantVal_5080_; lean_object* v_name_5081_; lean_object* v___x_5082_; lean_object* v___x_5083_; lean_object* v___x_5084_; lean_object* v___x_5085_; lean_object* v___x_5086_; lean_object* v___x_5087_; 
lean_dec(v_a_5073_);
lean_dec_ref(v_args2_5063_);
lean_dec(v_i_5061_);
lean_dec_ref(v_k_5060_);
lean_dec_ref(v_args1_5059_);
v_toConstantVal_5080_ = lean_ctor_get(v_ctorVal_5058_, 0);
lean_inc_ref(v_toConstantVal_5080_);
lean_dec_ref(v_ctorVal_5058_);
v_name_5081_ = lean_ctor_get(v_toConstantVal_5080_, 0);
lean_inc(v_name_5081_);
lean_dec_ref(v_toConstantVal_5080_);
v___x_5082_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheoremsFor_mkArgs2___closed__1);
v___x_5083_ = l_Lean_MessageData_ofName(v_name_5081_);
v___x_5084_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5084_, 0, v___x_5082_);
lean_ctor_set(v___x_5084_, 1, v___x_5083_);
v___x_5085_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_5086_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5086_, 0, v___x_5084_);
lean_ctor_set(v___x_5086_, 1, v___x_5085_);
v___x_5087_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_5086_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_);
return v___x_5087_;
}
}
else
{
lean_object* v_a_5088_; lean_object* v___x_5090_; uint8_t v_isShared_5091_; uint8_t v_isSharedCheck_5095_; 
lean_dec_ref(v_args2_5063_);
lean_dec(v_i_5061_);
lean_dec_ref(v_k_5060_);
lean_dec_ref(v_args1_5059_);
lean_dec_ref(v_ctorVal_5058_);
v_a_5088_ = lean_ctor_get(v___x_5072_, 0);
v_isSharedCheck_5095_ = !lean_is_exclusive(v___x_5072_);
if (v_isSharedCheck_5095_ == 0)
{
v___x_5090_ = v___x_5072_;
v_isShared_5091_ = v_isSharedCheck_5095_;
goto v_resetjp_5089_;
}
else
{
lean_inc(v_a_5088_);
lean_dec(v___x_5072_);
v___x_5090_ = lean_box(0);
v_isShared_5091_ = v_isSharedCheck_5095_;
goto v_resetjp_5089_;
}
v_resetjp_5089_:
{
lean_object* v___x_5093_; 
if (v_isShared_5091_ == 0)
{
v___x_5093_ = v___x_5090_;
goto v_reusejp_5092_;
}
else
{
lean_object* v_reuseFailAlloc_5094_; 
v_reuseFailAlloc_5094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5094_, 0, v_a_5088_);
v___x_5093_ = v_reuseFailAlloc_5094_;
goto v_reusejp_5092_;
}
v_reusejp_5092_:
{
return v___x_5093_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___lam__0(lean_object* v_i_5096_, lean_object* v_body_5097_, lean_object* v_args2_5098_, lean_object* v_ctorVal_5099_, lean_object* v_args1_5100_, lean_object* v_k_5101_, lean_object* v_b_5102_, lean_object* v___y_5103_, lean_object* v___y_5104_, lean_object* v___y_5105_, lean_object* v___y_5106_){
_start:
{
lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v___x_5112_; 
v___x_5108_ = lean_unsigned_to_nat(1u);
v___x_5109_ = lean_nat_add(v_i_5096_, v___x_5108_);
v___x_5110_ = lean_expr_instantiate1(v_body_5097_, v_b_5102_);
v___x_5111_ = lean_array_push(v_args2_5098_, v_b_5102_);
v___x_5112_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2(v_ctorVal_5099_, v_args1_5100_, v_k_5101_, v___x_5109_, v___x_5110_, v___x_5111_, v___y_5103_, v___y_5104_, v___y_5105_, v___y_5106_);
return v___x_5112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0___boxed(lean_object* v_i_5113_, lean_object* v_body_5114_, lean_object* v_args2_5115_, lean_object* v_ctorVal_5116_, lean_object* v_args1_5117_, lean_object* v_k_5118_, lean_object* v_name_5119_, lean_object* v_bi_5120_, lean_object* v_type_5121_, lean_object* v_kind_5122_, lean_object* v___y_5123_, lean_object* v___y_5124_, lean_object* v___y_5125_, lean_object* v___y_5126_, lean_object* v___y_5127_){
_start:
{
uint8_t v_bi_boxed_5128_; uint8_t v_kind_boxed_5129_; lean_object* v_res_5130_; 
v_bi_boxed_5128_ = lean_unbox(v_bi_5120_);
v_kind_boxed_5129_ = lean_unbox(v_kind_5122_);
v_res_5130_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__2_spec__2___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2_spec__0(v_i_5113_, v_body_5114_, v_args2_5115_, v_ctorVal_5116_, v_args1_5117_, v_k_5118_, v_name_5119_, v_bi_boxed_5128_, v_type_5121_, v_kind_boxed_5129_, v___y_5123_, v___y_5124_, v___y_5125_, v___y_5126_);
lean_dec(v___y_5126_);
lean_dec_ref(v___y_5125_);
lean_dec(v___y_5124_);
lean_dec_ref(v___y_5123_);
return v_res_5130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2___boxed(lean_object* v_ctorVal_5131_, lean_object* v_args1_5132_, lean_object* v_k_5133_, lean_object* v_i_5134_, lean_object* v_type_5135_, lean_object* v_args2_5136_, lean_object* v_a_5137_, lean_object* v_a_5138_, lean_object* v_a_5139_, lean_object* v_a_5140_, lean_object* v_a_5141_){
_start:
{
lean_object* v_res_5142_; 
v_res_5142_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2(v_ctorVal_5131_, v_args1_5132_, v_k_5133_, v_i_5134_, v_type_5135_, v_args2_5136_, v_a_5137_, v_a_5138_, v_a_5139_, v_a_5140_);
lean_dec(v_a_5140_);
lean_dec_ref(v_a_5139_);
lean_dec(v_a_5138_);
lean_dec_ref(v_a_5137_);
return v_res_5142_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0(lean_object* v___x_5143_, lean_object* v_numParams_5144_, lean_object* v_name_5145_, lean_object* v_us_5146_, lean_object* v_args1_5147_, lean_object* v___x_5148_, lean_object* v_args2_5149_, lean_object* v___y_5150_, lean_object* v___y_5151_, lean_object* v___y_5152_, lean_object* v___y_5153_){
_start:
{
lean_object* v___x_5155_; lean_object* v___x_5156_; lean_object* v___x_5157_; lean_object* v___x_5158_; lean_object* v___x_5159_; 
lean_inc_ref(v_args2_5149_);
v___x_5155_ = l_Array_toSubarray___redArg(v_args2_5149_, v___x_5143_, v_numParams_5144_);
lean_inc(v_us_5146_);
v___x_5156_ = l_Lean_mkConst(v_name_5145_, v_us_5146_);
lean_inc_ref(v___x_5156_);
v___x_5157_ = l_Lean_mkAppN(v___x_5156_, v_args1_5147_);
v___x_5158_ = l_Lean_mkAppN(v___x_5156_, v_args2_5149_);
lean_inc_ref(v___x_5158_);
lean_inc_ref(v___x_5157_);
v___x_5159_ = l_Lean_Meta_mkEqHEq(v___x_5157_, v___x_5158_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_);
if (lean_ptr_tag(v___x_5159_) == 0)
{
lean_object* v_a_5160_; uint8_t v___x_5161_; lean_object* v___x_5162_; 
v_a_5160_ = lean_ctor_get(v___x_5159_, 0);
lean_inc(v_a_5160_);
lean_dec_ref_known(v___x_5159_, 1);
v___x_5161_ = 1;
lean_inc_ref(v_args2_5149_);
v___x_5162_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v_args1_5147_, v_args2_5149_, v___x_5161_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_);
if (lean_ptr_tag(v___x_5162_) == 0)
{
lean_object* v_a_5163_; lean_object* v___x_5165_; uint8_t v_isShared_5166_; uint8_t v_isSharedCheck_5283_; 
v_a_5163_ = lean_ctor_get(v___x_5162_, 0);
v_isSharedCheck_5283_ = !lean_is_exclusive(v___x_5162_);
if (v_isSharedCheck_5283_ == 0)
{
v___x_5165_ = v___x_5162_;
v_isShared_5166_ = v_isSharedCheck_5283_;
goto v_resetjp_5164_;
}
else
{
lean_inc(v_a_5163_);
lean_dec(v___x_5162_);
v___x_5165_ = lean_box(0);
v_isShared_5166_ = v_isSharedCheck_5283_;
goto v_resetjp_5164_;
}
v_resetjp_5164_:
{
lean_object* v___x_5167_; 
v___x_5167_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkAnd_x3f(v_a_5163_);
if (lean_obj_tag(v___x_5167_) == 1)
{
lean_object* v_val_5168_; lean_object* v___x_5169_; 
lean_del_object(v___x_5165_);
v_val_5168_ = lean_ctor_get(v___x_5167_, 0);
lean_inc(v_val_5168_);
lean_dec_ref_known(v___x_5167_, 1);
v___x_5169_ = l_Lean_mkArrow(v_a_5160_, v_val_5168_, v___y_5152_, v___y_5153_);
if (lean_ptr_tag(v___x_5169_) == 0)
{
lean_object* v_a_5170_; lean_object* v___x_5171_; 
v_a_5170_ = lean_ctor_get(v___x_5169_, 0);
lean_inc(v_a_5170_);
lean_dec_ref_known(v___x_5169_, 1);
v___x_5171_ = l_Lean_Meta_getCtorAppIndices_x3f(v___x_5157_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_);
if (lean_ptr_tag(v___x_5171_) == 0)
{
lean_object* v_a_5172_; lean_object* v___x_5174_; uint8_t v_isShared_5175_; uint8_t v_isSharedCheck_5262_; 
v_a_5172_ = lean_ctor_get(v___x_5171_, 0);
v_isSharedCheck_5262_ = !lean_is_exclusive(v___x_5171_);
if (v_isSharedCheck_5262_ == 0)
{
v___x_5174_ = v___x_5171_;
v_isShared_5175_ = v_isSharedCheck_5262_;
goto v_resetjp_5173_;
}
else
{
lean_inc(v_a_5172_);
lean_dec(v___x_5171_);
v___x_5174_ = lean_box(0);
v_isShared_5175_ = v_isSharedCheck_5262_;
goto v_resetjp_5173_;
}
v_resetjp_5173_:
{
if (lean_obj_tag(v_a_5172_) == 1)
{
lean_object* v_val_5176_; lean_object* v___x_5177_; 
lean_del_object(v___x_5174_);
v_val_5176_ = lean_ctor_get(v_a_5172_, 0);
lean_inc(v_val_5176_);
lean_dec_ref_known(v_a_5172_, 1);
v___x_5177_ = l_Lean_Meta_getCtorAppIndices_x3f(v___x_5158_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_);
if (lean_ptr_tag(v___x_5177_) == 0)
{
lean_object* v_a_5178_; lean_object* v___x_5180_; uint8_t v_isShared_5181_; uint8_t v_isSharedCheck_5249_; 
v_a_5178_ = lean_ctor_get(v___x_5177_, 0);
v_isSharedCheck_5249_ = !lean_is_exclusive(v___x_5177_);
if (v_isSharedCheck_5249_ == 0)
{
v___x_5180_ = v___x_5177_;
v_isShared_5181_ = v_isSharedCheck_5249_;
goto v_resetjp_5179_;
}
else
{
lean_inc(v_a_5178_);
lean_dec(v___x_5177_);
v___x_5180_ = lean_box(0);
v_isShared_5181_ = v_isSharedCheck_5249_;
goto v_resetjp_5179_;
}
v_resetjp_5179_:
{
if (lean_obj_tag(v_a_5178_) == 1)
{
lean_object* v_val_5182_; lean_object* v___x_5184_; uint8_t v_isShared_5185_; uint8_t v_isSharedCheck_5244_; 
lean_del_object(v___x_5180_);
v_val_5182_ = lean_ctor_get(v_a_5178_, 0);
v_isSharedCheck_5244_ = !lean_is_exclusive(v_a_5178_);
if (v_isSharedCheck_5244_ == 0)
{
v___x_5184_ = v_a_5178_;
v_isShared_5185_ = v_isSharedCheck_5244_;
goto v_resetjp_5183_;
}
else
{
lean_inc(v_val_5182_);
lean_dec(v_a_5178_);
v___x_5184_ = lean_box(0);
v_isShared_5185_ = v_isSharedCheck_5244_;
goto v_resetjp_5183_;
}
v_resetjp_5183_:
{
lean_object* v___x_5186_; lean_object* v___x_5187_; lean_object* v___x_5188_; lean_object* v___x_5189_; uint8_t v___x_5190_; lean_object* v___x_5191_; 
v___x_5186_ = l_Subarray_copy___redArg(v___x_5148_);
v___x_5187_ = l_Array_append___redArg(v___x_5186_, v_val_5176_);
v___x_5188_ = l_Subarray_copy___redArg(v___x_5155_);
v___x_5189_ = l_Array_append___redArg(v___x_5188_, v_val_5182_);
lean_dec(v_val_5182_);
v___x_5190_ = 0;
v___x_5191_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkEqs(v___x_5187_, v___x_5189_, v___x_5190_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_);
lean_dec_ref(v___x_5187_);
if (lean_ptr_tag(v___x_5191_) == 0)
{
lean_object* v_a_5192_; lean_object* v___x_5193_; 
v_a_5192_ = lean_ctor_get(v___x_5191_, 0);
lean_inc(v_a_5192_);
lean_dec_ref_known(v___x_5191_, 1);
v___x_5193_ = l_Lean_mkArrowN(v_a_5192_, v_a_5170_, v___y_5152_, v___y_5153_);
lean_dec(v_a_5192_);
if (lean_ptr_tag(v___x_5193_) == 0)
{
lean_object* v_a_5194_; uint8_t v___x_5195_; lean_object* v___x_5196_; 
v_a_5194_ = lean_ctor_get(v___x_5193_, 0);
lean_inc(v_a_5194_);
lean_dec_ref_known(v___x_5193_, 1);
v___x_5195_ = 1;
v___x_5196_ = l_Lean_Meta_mkForallFVars(v_args2_5149_, v_a_5194_, v___x_5190_, v___x_5161_, v___x_5161_, v___x_5195_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_);
lean_dec_ref(v_args2_5149_);
if (lean_ptr_tag(v___x_5196_) == 0)
{
lean_object* v_a_5197_; lean_object* v___x_5198_; 
v_a_5197_ = lean_ctor_get(v___x_5196_, 0);
lean_inc(v_a_5197_);
lean_dec_ref_known(v___x_5196_, 1);
v___x_5198_ = l_Lean_Meta_mkForallFVars(v_args1_5147_, v_a_5197_, v___x_5190_, v___x_5161_, v___x_5161_, v___x_5195_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_);
if (lean_ptr_tag(v___x_5198_) == 0)
{
lean_object* v_a_5199_; lean_object* v___x_5201_; uint8_t v_isShared_5202_; uint8_t v_isSharedCheck_5211_; 
v_a_5199_ = lean_ctor_get(v___x_5198_, 0);
v_isSharedCheck_5211_ = !lean_is_exclusive(v___x_5198_);
if (v_isSharedCheck_5211_ == 0)
{
v___x_5201_ = v___x_5198_;
v_isShared_5202_ = v_isSharedCheck_5211_;
goto v_resetjp_5200_;
}
else
{
lean_inc(v_a_5199_);
lean_dec(v___x_5198_);
v___x_5201_ = lean_box(0);
v_isShared_5202_ = v_isSharedCheck_5211_;
goto v_resetjp_5200_;
}
v_resetjp_5200_:
{
lean_object* v___x_5203_; lean_object* v___x_5204_; lean_object* v___x_5206_; 
v___x_5203_ = lean_array_get_size(v_val_5176_);
lean_dec(v_val_5176_);
v___x_5204_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5204_, 0, v_a_5199_);
lean_ctor_set(v___x_5204_, 1, v_us_5146_);
lean_ctor_set(v___x_5204_, 2, v___x_5203_);
if (v_isShared_5185_ == 0)
{
lean_ctor_set(v___x_5184_, 0, v___x_5204_);
v___x_5206_ = v___x_5184_;
goto v_reusejp_5205_;
}
else
{
lean_object* v_reuseFailAlloc_5210_; 
v_reuseFailAlloc_5210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5210_, 0, v___x_5204_);
v___x_5206_ = v_reuseFailAlloc_5210_;
goto v_reusejp_5205_;
}
v_reusejp_5205_:
{
lean_object* v___x_5208_; 
if (v_isShared_5202_ == 0)
{
lean_ctor_set(v___x_5201_, 0, v___x_5206_);
v___x_5208_ = v___x_5201_;
goto v_reusejp_5207_;
}
else
{
lean_object* v_reuseFailAlloc_5209_; 
v_reuseFailAlloc_5209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5209_, 0, v___x_5206_);
v___x_5208_ = v_reuseFailAlloc_5209_;
goto v_reusejp_5207_;
}
v_reusejp_5207_:
{
return v___x_5208_;
}
}
}
}
else
{
lean_object* v_a_5212_; lean_object* v___x_5214_; uint8_t v_isShared_5215_; uint8_t v_isSharedCheck_5219_; 
lean_del_object(v___x_5184_);
lean_dec(v_val_5176_);
lean_dec(v_us_5146_);
v_a_5212_ = lean_ctor_get(v___x_5198_, 0);
v_isSharedCheck_5219_ = !lean_is_exclusive(v___x_5198_);
if (v_isSharedCheck_5219_ == 0)
{
v___x_5214_ = v___x_5198_;
v_isShared_5215_ = v_isSharedCheck_5219_;
goto v_resetjp_5213_;
}
else
{
lean_inc(v_a_5212_);
lean_dec(v___x_5198_);
v___x_5214_ = lean_box(0);
v_isShared_5215_ = v_isSharedCheck_5219_;
goto v_resetjp_5213_;
}
v_resetjp_5213_:
{
lean_object* v___x_5217_; 
if (v_isShared_5215_ == 0)
{
v___x_5217_ = v___x_5214_;
goto v_reusejp_5216_;
}
else
{
lean_object* v_reuseFailAlloc_5218_; 
v_reuseFailAlloc_5218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5218_, 0, v_a_5212_);
v___x_5217_ = v_reuseFailAlloc_5218_;
goto v_reusejp_5216_;
}
v_reusejp_5216_:
{
return v___x_5217_;
}
}
}
}
else
{
lean_object* v_a_5220_; lean_object* v___x_5222_; uint8_t v_isShared_5223_; uint8_t v_isSharedCheck_5227_; 
lean_del_object(v___x_5184_);
lean_dec(v_val_5176_);
lean_dec(v_us_5146_);
v_a_5220_ = lean_ctor_get(v___x_5196_, 0);
v_isSharedCheck_5227_ = !lean_is_exclusive(v___x_5196_);
if (v_isSharedCheck_5227_ == 0)
{
v___x_5222_ = v___x_5196_;
v_isShared_5223_ = v_isSharedCheck_5227_;
goto v_resetjp_5221_;
}
else
{
lean_inc(v_a_5220_);
lean_dec(v___x_5196_);
v___x_5222_ = lean_box(0);
v_isShared_5223_ = v_isSharedCheck_5227_;
goto v_resetjp_5221_;
}
v_resetjp_5221_:
{
lean_object* v___x_5225_; 
if (v_isShared_5223_ == 0)
{
v___x_5225_ = v___x_5222_;
goto v_reusejp_5224_;
}
else
{
lean_object* v_reuseFailAlloc_5226_; 
v_reuseFailAlloc_5226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5226_, 0, v_a_5220_);
v___x_5225_ = v_reuseFailAlloc_5226_;
goto v_reusejp_5224_;
}
v_reusejp_5224_:
{
return v___x_5225_;
}
}
}
}
else
{
lean_object* v_a_5228_; lean_object* v___x_5230_; uint8_t v_isShared_5231_; uint8_t v_isSharedCheck_5235_; 
lean_del_object(v___x_5184_);
lean_dec(v_val_5176_);
lean_dec_ref(v_args2_5149_);
lean_dec(v_us_5146_);
v_a_5228_ = lean_ctor_get(v___x_5193_, 0);
v_isSharedCheck_5235_ = !lean_is_exclusive(v___x_5193_);
if (v_isSharedCheck_5235_ == 0)
{
v___x_5230_ = v___x_5193_;
v_isShared_5231_ = v_isSharedCheck_5235_;
goto v_resetjp_5229_;
}
else
{
lean_inc(v_a_5228_);
lean_dec(v___x_5193_);
v___x_5230_ = lean_box(0);
v_isShared_5231_ = v_isSharedCheck_5235_;
goto v_resetjp_5229_;
}
v_resetjp_5229_:
{
lean_object* v___x_5233_; 
if (v_isShared_5231_ == 0)
{
v___x_5233_ = v___x_5230_;
goto v_reusejp_5232_;
}
else
{
lean_object* v_reuseFailAlloc_5234_; 
v_reuseFailAlloc_5234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5234_, 0, v_a_5228_);
v___x_5233_ = v_reuseFailAlloc_5234_;
goto v_reusejp_5232_;
}
v_reusejp_5232_:
{
return v___x_5233_;
}
}
}
}
else
{
lean_object* v_a_5236_; lean_object* v___x_5238_; uint8_t v_isShared_5239_; uint8_t v_isSharedCheck_5243_; 
lean_del_object(v___x_5184_);
lean_dec(v_val_5176_);
lean_dec(v_a_5170_);
lean_dec_ref(v_args2_5149_);
lean_dec(v_us_5146_);
v_a_5236_ = lean_ctor_get(v___x_5191_, 0);
v_isSharedCheck_5243_ = !lean_is_exclusive(v___x_5191_);
if (v_isSharedCheck_5243_ == 0)
{
v___x_5238_ = v___x_5191_;
v_isShared_5239_ = v_isSharedCheck_5243_;
goto v_resetjp_5237_;
}
else
{
lean_inc(v_a_5236_);
lean_dec(v___x_5191_);
v___x_5238_ = lean_box(0);
v_isShared_5239_ = v_isSharedCheck_5243_;
goto v_resetjp_5237_;
}
v_resetjp_5237_:
{
lean_object* v___x_5241_; 
if (v_isShared_5239_ == 0)
{
v___x_5241_ = v___x_5238_;
goto v_reusejp_5240_;
}
else
{
lean_object* v_reuseFailAlloc_5242_; 
v_reuseFailAlloc_5242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5242_, 0, v_a_5236_);
v___x_5241_ = v_reuseFailAlloc_5242_;
goto v_reusejp_5240_;
}
v_reusejp_5240_:
{
return v___x_5241_;
}
}
}
}
}
else
{
lean_object* v___x_5245_; lean_object* v___x_5247_; 
lean_dec(v_a_5178_);
lean_dec(v_val_5176_);
lean_dec(v_a_5170_);
lean_dec_ref(v___x_5155_);
lean_dec_ref(v_args2_5149_);
lean_dec_ref(v___x_5148_);
lean_dec(v_us_5146_);
v___x_5245_ = lean_box(0);
if (v_isShared_5181_ == 0)
{
lean_ctor_set(v___x_5180_, 0, v___x_5245_);
v___x_5247_ = v___x_5180_;
goto v_reusejp_5246_;
}
else
{
lean_object* v_reuseFailAlloc_5248_; 
v_reuseFailAlloc_5248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5248_, 0, v___x_5245_);
v___x_5247_ = v_reuseFailAlloc_5248_;
goto v_reusejp_5246_;
}
v_reusejp_5246_:
{
return v___x_5247_;
}
}
}
}
else
{
lean_object* v_a_5250_; lean_object* v___x_5252_; uint8_t v_isShared_5253_; uint8_t v_isSharedCheck_5257_; 
lean_dec(v_val_5176_);
lean_dec(v_a_5170_);
lean_dec_ref(v___x_5155_);
lean_dec_ref(v_args2_5149_);
lean_dec_ref(v___x_5148_);
lean_dec(v_us_5146_);
v_a_5250_ = lean_ctor_get(v___x_5177_, 0);
v_isSharedCheck_5257_ = !lean_is_exclusive(v___x_5177_);
if (v_isSharedCheck_5257_ == 0)
{
v___x_5252_ = v___x_5177_;
v_isShared_5253_ = v_isSharedCheck_5257_;
goto v_resetjp_5251_;
}
else
{
lean_inc(v_a_5250_);
lean_dec(v___x_5177_);
v___x_5252_ = lean_box(0);
v_isShared_5253_ = v_isSharedCheck_5257_;
goto v_resetjp_5251_;
}
v_resetjp_5251_:
{
lean_object* v___x_5255_; 
if (v_isShared_5253_ == 0)
{
v___x_5255_ = v___x_5252_;
goto v_reusejp_5254_;
}
else
{
lean_object* v_reuseFailAlloc_5256_; 
v_reuseFailAlloc_5256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5256_, 0, v_a_5250_);
v___x_5255_ = v_reuseFailAlloc_5256_;
goto v_reusejp_5254_;
}
v_reusejp_5254_:
{
return v___x_5255_;
}
}
}
}
else
{
lean_object* v___x_5258_; lean_object* v___x_5260_; 
lean_dec(v_a_5172_);
lean_dec(v_a_5170_);
lean_dec_ref(v___x_5158_);
lean_dec_ref(v___x_5155_);
lean_dec_ref(v_args2_5149_);
lean_dec_ref(v___x_5148_);
lean_dec(v_us_5146_);
v___x_5258_ = lean_box(0);
if (v_isShared_5175_ == 0)
{
lean_ctor_set(v___x_5174_, 0, v___x_5258_);
v___x_5260_ = v___x_5174_;
goto v_reusejp_5259_;
}
else
{
lean_object* v_reuseFailAlloc_5261_; 
v_reuseFailAlloc_5261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5261_, 0, v___x_5258_);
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
lean_object* v_a_5263_; lean_object* v___x_5265_; uint8_t v_isShared_5266_; uint8_t v_isSharedCheck_5270_; 
lean_dec(v_a_5170_);
lean_dec_ref(v___x_5158_);
lean_dec_ref(v___x_5155_);
lean_dec_ref(v_args2_5149_);
lean_dec_ref(v___x_5148_);
lean_dec(v_us_5146_);
v_a_5263_ = lean_ctor_get(v___x_5171_, 0);
v_isSharedCheck_5270_ = !lean_is_exclusive(v___x_5171_);
if (v_isSharedCheck_5270_ == 0)
{
v___x_5265_ = v___x_5171_;
v_isShared_5266_ = v_isSharedCheck_5270_;
goto v_resetjp_5264_;
}
else
{
lean_inc(v_a_5263_);
lean_dec(v___x_5171_);
v___x_5265_ = lean_box(0);
v_isShared_5266_ = v_isSharedCheck_5270_;
goto v_resetjp_5264_;
}
v_resetjp_5264_:
{
lean_object* v___x_5268_; 
if (v_isShared_5266_ == 0)
{
v___x_5268_ = v___x_5265_;
goto v_reusejp_5267_;
}
else
{
lean_object* v_reuseFailAlloc_5269_; 
v_reuseFailAlloc_5269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5269_, 0, v_a_5263_);
v___x_5268_ = v_reuseFailAlloc_5269_;
goto v_reusejp_5267_;
}
v_reusejp_5267_:
{
return v___x_5268_;
}
}
}
}
else
{
lean_object* v_a_5271_; lean_object* v___x_5273_; uint8_t v_isShared_5274_; uint8_t v_isSharedCheck_5278_; 
lean_dec_ref(v___x_5158_);
lean_dec_ref(v___x_5157_);
lean_dec_ref(v___x_5155_);
lean_dec_ref(v_args2_5149_);
lean_dec_ref(v___x_5148_);
lean_dec(v_us_5146_);
v_a_5271_ = lean_ctor_get(v___x_5169_, 0);
v_isSharedCheck_5278_ = !lean_is_exclusive(v___x_5169_);
if (v_isSharedCheck_5278_ == 0)
{
v___x_5273_ = v___x_5169_;
v_isShared_5274_ = v_isSharedCheck_5278_;
goto v_resetjp_5272_;
}
else
{
lean_inc(v_a_5271_);
lean_dec(v___x_5169_);
v___x_5273_ = lean_box(0);
v_isShared_5274_ = v_isSharedCheck_5278_;
goto v_resetjp_5272_;
}
v_resetjp_5272_:
{
lean_object* v___x_5276_; 
if (v_isShared_5274_ == 0)
{
v___x_5276_ = v___x_5273_;
goto v_reusejp_5275_;
}
else
{
lean_object* v_reuseFailAlloc_5277_; 
v_reuseFailAlloc_5277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5277_, 0, v_a_5271_);
v___x_5276_ = v_reuseFailAlloc_5277_;
goto v_reusejp_5275_;
}
v_reusejp_5275_:
{
return v___x_5276_;
}
}
}
}
else
{
lean_object* v___x_5279_; lean_object* v___x_5281_; 
lean_dec(v___x_5167_);
lean_dec(v_a_5160_);
lean_dec_ref(v___x_5158_);
lean_dec_ref(v___x_5157_);
lean_dec_ref(v___x_5155_);
lean_dec_ref(v_args2_5149_);
lean_dec_ref(v___x_5148_);
lean_dec(v_us_5146_);
v___x_5279_ = lean_box(0);
if (v_isShared_5166_ == 0)
{
lean_ctor_set(v___x_5165_, 0, v___x_5279_);
v___x_5281_ = v___x_5165_;
goto v_reusejp_5280_;
}
else
{
lean_object* v_reuseFailAlloc_5282_; 
v_reuseFailAlloc_5282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5282_, 0, v___x_5279_);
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
lean_object* v_a_5284_; lean_object* v___x_5286_; uint8_t v_isShared_5287_; uint8_t v_isSharedCheck_5291_; 
lean_dec(v_a_5160_);
lean_dec_ref(v___x_5158_);
lean_dec_ref(v___x_5157_);
lean_dec_ref(v___x_5155_);
lean_dec_ref(v_args2_5149_);
lean_dec_ref(v___x_5148_);
lean_dec(v_us_5146_);
v_a_5284_ = lean_ctor_get(v___x_5162_, 0);
v_isSharedCheck_5291_ = !lean_is_exclusive(v___x_5162_);
if (v_isSharedCheck_5291_ == 0)
{
v___x_5286_ = v___x_5162_;
v_isShared_5287_ = v_isSharedCheck_5291_;
goto v_resetjp_5285_;
}
else
{
lean_inc(v_a_5284_);
lean_dec(v___x_5162_);
v___x_5286_ = lean_box(0);
v_isShared_5287_ = v_isSharedCheck_5291_;
goto v_resetjp_5285_;
}
v_resetjp_5285_:
{
lean_object* v___x_5289_; 
if (v_isShared_5287_ == 0)
{
v___x_5289_ = v___x_5286_;
goto v_reusejp_5288_;
}
else
{
lean_object* v_reuseFailAlloc_5290_; 
v_reuseFailAlloc_5290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5290_, 0, v_a_5284_);
v___x_5289_ = v_reuseFailAlloc_5290_;
goto v_reusejp_5288_;
}
v_reusejp_5288_:
{
return v___x_5289_;
}
}
}
}
else
{
lean_object* v_a_5292_; lean_object* v___x_5294_; uint8_t v_isShared_5295_; uint8_t v_isSharedCheck_5299_; 
lean_dec_ref(v___x_5158_);
lean_dec_ref(v___x_5157_);
lean_dec_ref(v___x_5155_);
lean_dec_ref(v_args2_5149_);
lean_dec_ref(v___x_5148_);
lean_dec(v_us_5146_);
v_a_5292_ = lean_ctor_get(v___x_5159_, 0);
v_isSharedCheck_5299_ = !lean_is_exclusive(v___x_5159_);
if (v_isSharedCheck_5299_ == 0)
{
v___x_5294_ = v___x_5159_;
v_isShared_5295_ = v_isSharedCheck_5299_;
goto v_resetjp_5293_;
}
else
{
lean_inc(v_a_5292_);
lean_dec(v___x_5159_);
v___x_5294_ = lean_box(0);
v_isShared_5295_ = v_isSharedCheck_5299_;
goto v_resetjp_5293_;
}
v_resetjp_5293_:
{
lean_object* v___x_5297_; 
if (v_isShared_5295_ == 0)
{
v___x_5297_ = v___x_5294_;
goto v_reusejp_5296_;
}
else
{
lean_object* v_reuseFailAlloc_5298_; 
v_reuseFailAlloc_5298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5298_, 0, v_a_5292_);
v___x_5297_ = v_reuseFailAlloc_5298_;
goto v_reusejp_5296_;
}
v_reusejp_5296_:
{
return v___x_5297_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0___boxed(lean_object* v___x_5300_, lean_object* v_numParams_5301_, lean_object* v_name_5302_, lean_object* v_us_5303_, lean_object* v_args1_5304_, lean_object* v___x_5305_, lean_object* v_args2_5306_, lean_object* v___y_5307_, lean_object* v___y_5308_, lean_object* v___y_5309_, lean_object* v___y_5310_, lean_object* v___y_5311_){
_start:
{
lean_object* v_res_5312_; 
v_res_5312_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0(v___x_5300_, v_numParams_5301_, v_name_5302_, v_us_5303_, v_args1_5304_, v___x_5305_, v_args2_5306_, v___y_5307_, v___y_5308_, v___y_5309_, v___y_5310_);
lean_dec(v___y_5310_);
lean_dec_ref(v___y_5309_);
lean_dec(v___y_5308_);
lean_dec_ref(v___y_5307_);
lean_dec_ref(v_args1_5304_);
return v_res_5312_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1(lean_object* v_numParams_5313_, lean_object* v_name_5314_, lean_object* v_us_5315_, lean_object* v_ctorVal_5316_, lean_object* v_a_5317_, lean_object* v_args1_5318_, lean_object* v_x_5319_, lean_object* v___y_5320_, lean_object* v___y_5321_, lean_object* v___y_5322_, lean_object* v___y_5323_){
_start:
{
lean_object* v___x_5325_; lean_object* v___x_5326_; lean_object* v___f_5327_; lean_object* v___x_5328_; lean_object* v___x_5329_; lean_object* v___x_5330_; 
v___x_5325_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_5313_);
lean_inc_ref_n(v_args1_5318_, 3);
v___x_5326_ = l_Array_toSubarray___redArg(v_args1_5318_, v___x_5325_, v_numParams_5313_);
v___f_5327_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__0___boxed), 12, 6);
lean_closure_set(v___f_5327_, 0, v___x_5325_);
lean_closure_set(v___f_5327_, 1, v_numParams_5313_);
lean_closure_set(v___f_5327_, 2, v_name_5314_);
lean_closure_set(v___f_5327_, 3, v_us_5315_);
lean_closure_set(v___f_5327_, 4, v_args1_5318_);
lean_closure_set(v___f_5327_, 5, v___x_5326_);
v___x_5328_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v___x_5329_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f_mkArgs2___boxed), 11, 6);
lean_closure_set(v___x_5329_, 0, v_ctorVal_5316_);
lean_closure_set(v___x_5329_, 1, v_args1_5318_);
lean_closure_set(v___x_5329_, 2, v___f_5327_);
lean_closure_set(v___x_5329_, 3, v___x_5325_);
lean_closure_set(v___x_5329_, 4, v_a_5317_);
lean_closure_set(v___x_5329_, 5, v___x_5328_);
v___x_5330_ = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__4___redArg(v_args1_5318_, v___x_5329_, v___y_5320_, v___y_5321_, v___y_5322_, v___y_5323_);
return v___x_5330_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1___boxed(lean_object* v_numParams_5331_, lean_object* v_name_5332_, lean_object* v_us_5333_, lean_object* v_ctorVal_5334_, lean_object* v_a_5335_, lean_object* v_args1_5336_, lean_object* v_x_5337_, lean_object* v___y_5338_, lean_object* v___y_5339_, lean_object* v___y_5340_, lean_object* v___y_5341_, lean_object* v___y_5342_){
_start:
{
lean_object* v_res_5343_; 
v_res_5343_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1(v_numParams_5331_, v_name_5332_, v_us_5333_, v_ctorVal_5334_, v_a_5335_, v_args1_5336_, v_x_5337_, v___y_5338_, v___y_5339_, v___y_5340_, v___y_5341_);
lean_dec(v___y_5341_);
lean_dec_ref(v___y_5340_);
lean_dec(v___y_5339_);
lean_dec_ref(v___y_5338_);
lean_dec_ref(v_x_5337_);
return v_res_5343_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f(lean_object* v_ctorVal_5344_, lean_object* v_a_5345_, lean_object* v_a_5346_, lean_object* v_a_5347_, lean_object* v_a_5348_){
_start:
{
lean_object* v_toConstantVal_5350_; lean_object* v_numParams_5351_; lean_object* v_name_5352_; lean_object* v_levelParams_5353_; lean_object* v_type_5354_; lean_object* v___x_5355_; lean_object* v_us_5356_; lean_object* v___x_5357_; 
v_toConstantVal_5350_ = lean_ctor_get(v_ctorVal_5344_, 0);
v_numParams_5351_ = lean_ctor_get(v_ctorVal_5344_, 3);
lean_inc(v_numParams_5351_);
v_name_5352_ = lean_ctor_get(v_toConstantVal_5350_, 0);
lean_inc(v_name_5352_);
v_levelParams_5353_ = lean_ctor_get(v_toConstantVal_5350_, 1);
v_type_5354_ = lean_ctor_get(v_toConstantVal_5350_, 2);
v___x_5355_ = lean_box(0);
lean_inc(v_levelParams_5353_);
v_us_5356_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveEqTheorem_spec__0(v_levelParams_5353_, v___x_5355_);
lean_inc_ref(v_type_5354_);
v___x_5357_ = l_Lean_Meta_elimOptParam(v_type_5354_, v_a_5347_, v_a_5348_);
if (lean_ptr_tag(v___x_5357_) == 0)
{
lean_object* v_a_5358_; lean_object* v___f_5359_; uint8_t v___x_5360_; lean_object* v___x_5361_; 
v_a_5358_ = lean_ctor_get(v___x_5357_, 0);
lean_inc_n(v_a_5358_, 2);
lean_dec_ref_known(v___x_5357_, 1);
v___f_5359_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___lam__1___boxed), 12, 5);
lean_closure_set(v___f_5359_, 0, v_numParams_5351_);
lean_closure_set(v___f_5359_, 1, v_name_5352_);
lean_closure_set(v___f_5359_, 2, v_us_5356_);
lean_closure_set(v___f_5359_, 3, v_ctorVal_5344_);
lean_closure_set(v___f_5359_, 4, v_a_5358_);
v___x_5360_ = 0;
v___x_5361_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg(v_a_5358_, v___f_5359_, v___x_5360_, v_a_5345_, v_a_5346_, v_a_5347_, v_a_5348_);
return v___x_5361_;
}
else
{
lean_object* v_a_5362_; lean_object* v___x_5364_; uint8_t v_isShared_5365_; uint8_t v_isSharedCheck_5369_; 
lean_dec(v_us_5356_);
lean_dec(v_name_5352_);
lean_dec(v_numParams_5351_);
lean_dec_ref(v_ctorVal_5344_);
v_a_5362_ = lean_ctor_get(v___x_5357_, 0);
v_isSharedCheck_5369_ = !lean_is_exclusive(v___x_5357_);
if (v_isSharedCheck_5369_ == 0)
{
v___x_5364_ = v___x_5357_;
v_isShared_5365_ = v_isSharedCheck_5369_;
goto v_resetjp_5363_;
}
else
{
lean_inc(v_a_5362_);
lean_dec(v___x_5357_);
v___x_5364_ = lean_box(0);
v_isShared_5365_ = v_isSharedCheck_5369_;
goto v_resetjp_5363_;
}
v_resetjp_5363_:
{
lean_object* v___x_5367_; 
if (v_isShared_5365_ == 0)
{
v___x_5367_ = v___x_5364_;
goto v_reusejp_5366_;
}
else
{
lean_object* v_reuseFailAlloc_5368_; 
v_reuseFailAlloc_5368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5368_, 0, v_a_5362_);
v___x_5367_ = v_reuseFailAlloc_5368_;
goto v_reusejp_5366_;
}
v_reusejp_5366_:
{
return v___x_5367_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f___boxed(lean_object* v_ctorVal_5370_, lean_object* v_a_5371_, lean_object* v_a_5372_, lean_object* v_a_5373_, lean_object* v_a_5374_, lean_object* v_a_5375_){
_start:
{
lean_object* v_res_5376_; 
v_res_5376_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f(v_ctorVal_5370_, v_a_5371_, v_a_5372_, v_a_5373_, v_a_5374_);
lean_dec(v_a_5374_);
lean_dec_ref(v_a_5373_);
lean_dec(v_a_5372_);
lean_dec_ref(v_a_5371_);
return v_res_5376_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1(void){
_start:
{
lean_object* v___x_5378_; lean_object* v___x_5379_; 
v___x_5378_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__0));
v___x_5379_ = l_Lean_stringToMessageData(v___x_5378_);
return v___x_5379_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(lean_object* v_ctorVal_5380_, lean_object* v_a_5381_, lean_object* v_a_5382_, lean_object* v_a_5383_, lean_object* v_a_5384_){
_start:
{
lean_object* v_toConstantVal_5386_; lean_object* v_name_5387_; lean_object* v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; lean_object* v___x_5391_; lean_object* v___x_5392_; lean_object* v___x_5393_; 
v_toConstantVal_5386_ = lean_ctor_get(v_ctorVal_5380_, 0);
lean_inc_ref(v_toConstantVal_5386_);
lean_dec_ref(v_ctorVal_5380_);
v_name_5387_ = lean_ctor_get(v_toConstantVal_5386_, 0);
lean_inc(v_name_5387_);
lean_dec_ref(v_toConstantVal_5386_);
v___x_5388_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___closed__1);
v___x_5389_ = l_Lean_MessageData_ofName(v_name_5387_);
v___x_5390_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5390_, 0, v___x_5388_);
lean_ctor_set(v___x_5390_, 1, v___x_5389_);
v___x_5391_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_5392_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5392_, 0, v___x_5390_);
lean_ctor_set(v___x_5392_, 1, v___x_5391_);
v___x_5393_ = l_Lean_throwError___at___00__private_Lean_Meta_Injective_0__Lean_Meta_throwInjectiveTheoremFailure_spec__0___redArg(v___x_5392_, v_a_5381_, v_a_5382_, v_a_5383_, v_a_5384_);
return v___x_5393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg___boxed(lean_object* v_ctorVal_5394_, lean_object* v_a_5395_, lean_object* v_a_5396_, lean_object* v_a_5397_, lean_object* v_a_5398_, lean_object* v_a_5399_){
_start:
{
lean_object* v_res_5400_; 
v_res_5400_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5394_, v_a_5395_, v_a_5396_, v_a_5397_, v_a_5398_);
lean_dec(v_a_5398_);
lean_dec_ref(v_a_5397_);
lean_dec(v_a_5396_);
lean_dec_ref(v_a_5395_);
return v_res_5400_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj(lean_object* v_00_u03b1_5401_, lean_object* v_ctorVal_5402_, lean_object* v_a_5403_, lean_object* v_a_5404_, lean_object* v_a_5405_, lean_object* v_a_5406_){
_start:
{
lean_object* v___x_5408_; 
v___x_5408_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5402_, v_a_5403_, v_a_5404_, v_a_5405_, v_a_5406_);
return v___x_5408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___boxed(lean_object* v_00_u03b1_5409_, lean_object* v_ctorVal_5410_, lean_object* v_a_5411_, lean_object* v_a_5412_, lean_object* v_a_5413_, lean_object* v_a_5414_, lean_object* v_a_5415_){
_start:
{
lean_object* v_res_5416_; 
v_res_5416_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj(v_00_u03b1_5409_, v_ctorVal_5410_, v_a_5411_, v_a_5412_, v_a_5413_, v_a_5414_);
lean_dec(v_a_5414_);
lean_dec_ref(v_a_5413_);
lean_dec(v_a_5412_);
lean_dec_ref(v_a_5411_);
return v_res_5416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(lean_object* v_type_5417_, lean_object* v_k_5418_, uint8_t v_cleanupAnnotations_5419_, uint8_t v_whnfType_5420_, lean_object* v___y_5421_, lean_object* v___y_5422_, lean_object* v___y_5423_, lean_object* v___y_5424_){
_start:
{
lean_object* v___f_5426_; lean_object* v___x_5427_; 
v___f_5426_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_5426_, 0, v_k_5418_);
v___x_5427_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_5417_, v___f_5426_, v_cleanupAnnotations_5419_, v_whnfType_5420_, v___y_5421_, v___y_5422_, v___y_5423_, v___y_5424_);
if (lean_ptr_tag(v___x_5427_) == 0)
{
lean_object* v_a_5428_; lean_object* v___x_5430_; uint8_t v_isShared_5431_; uint8_t v_isSharedCheck_5435_; 
v_a_5428_ = lean_ctor_get(v___x_5427_, 0);
v_isSharedCheck_5435_ = !lean_is_exclusive(v___x_5427_);
if (v_isSharedCheck_5435_ == 0)
{
v___x_5430_ = v___x_5427_;
v_isShared_5431_ = v_isSharedCheck_5435_;
goto v_resetjp_5429_;
}
else
{
lean_inc(v_a_5428_);
lean_dec(v___x_5427_);
v___x_5430_ = lean_box(0);
v_isShared_5431_ = v_isSharedCheck_5435_;
goto v_resetjp_5429_;
}
v_resetjp_5429_:
{
lean_object* v___x_5433_; 
if (v_isShared_5431_ == 0)
{
v___x_5433_ = v___x_5430_;
goto v_reusejp_5432_;
}
else
{
lean_object* v_reuseFailAlloc_5434_; 
v_reuseFailAlloc_5434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5434_, 0, v_a_5428_);
v___x_5433_ = v_reuseFailAlloc_5434_;
goto v_reusejp_5432_;
}
v_reusejp_5432_:
{
return v___x_5433_;
}
}
}
else
{
lean_object* v_a_5436_; lean_object* v___x_5438_; uint8_t v_isShared_5439_; uint8_t v_isSharedCheck_5443_; 
v_a_5436_ = lean_ctor_get(v___x_5427_, 0);
v_isSharedCheck_5443_ = !lean_is_exclusive(v___x_5427_);
if (v_isSharedCheck_5443_ == 0)
{
v___x_5438_ = v___x_5427_;
v_isShared_5439_ = v_isSharedCheck_5443_;
goto v_resetjp_5437_;
}
else
{
lean_inc(v_a_5436_);
lean_dec(v___x_5427_);
v___x_5438_ = lean_box(0);
v_isShared_5439_ = v_isSharedCheck_5443_;
goto v_resetjp_5437_;
}
v_resetjp_5437_:
{
lean_object* v___x_5441_; 
if (v_isShared_5439_ == 0)
{
v___x_5441_ = v___x_5438_;
goto v_reusejp_5440_;
}
else
{
lean_object* v_reuseFailAlloc_5442_; 
v_reuseFailAlloc_5442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5442_, 0, v_a_5436_);
v___x_5441_ = v_reuseFailAlloc_5442_;
goto v_reusejp_5440_;
}
v_reusejp_5440_:
{
return v___x_5441_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg___boxed(lean_object* v_type_5444_, lean_object* v_k_5445_, lean_object* v_cleanupAnnotations_5446_, lean_object* v_whnfType_5447_, lean_object* v___y_5448_, lean_object* v___y_5449_, lean_object* v___y_5450_, lean_object* v___y_5451_, lean_object* v___y_5452_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_5453_; uint8_t v_whnfType_boxed_5454_; lean_object* v_res_5455_; 
v_cleanupAnnotations_boxed_5453_ = lean_unbox(v_cleanupAnnotations_5446_);
v_whnfType_boxed_5454_ = lean_unbox(v_whnfType_5447_);
v_res_5455_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(v_type_5444_, v_k_5445_, v_cleanupAnnotations_boxed_5453_, v_whnfType_boxed_5454_, v___y_5448_, v___y_5449_, v___y_5450_, v___y_5451_);
lean_dec(v___y_5451_);
lean_dec_ref(v___y_5450_);
lean_dec(v___y_5449_);
lean_dec_ref(v___y_5448_);
return v_res_5455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1(lean_object* v_00_u03b1_5456_, lean_object* v_type_5457_, lean_object* v_k_5458_, uint8_t v_cleanupAnnotations_5459_, uint8_t v_whnfType_5460_, lean_object* v___y_5461_, lean_object* v___y_5462_, lean_object* v___y_5463_, lean_object* v___y_5464_){
_start:
{
lean_object* v___x_5466_; 
v___x_5466_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(v_type_5457_, v_k_5458_, v_cleanupAnnotations_5459_, v_whnfType_5460_, v___y_5461_, v___y_5462_, v___y_5463_, v___y_5464_);
return v___x_5466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___boxed(lean_object* v_00_u03b1_5467_, lean_object* v_type_5468_, lean_object* v_k_5469_, lean_object* v_cleanupAnnotations_5470_, lean_object* v_whnfType_5471_, lean_object* v___y_5472_, lean_object* v___y_5473_, lean_object* v___y_5474_, lean_object* v___y_5475_, lean_object* v___y_5476_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_5477_; uint8_t v_whnfType_boxed_5478_; lean_object* v_res_5479_; 
v_cleanupAnnotations_boxed_5477_ = lean_unbox(v_cleanupAnnotations_5470_);
v_whnfType_boxed_5478_ = lean_unbox(v_whnfType_5471_);
v_res_5479_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1(v_00_u03b1_5467_, v_type_5468_, v_k_5469_, v_cleanupAnnotations_boxed_5477_, v_whnfType_boxed_5478_, v___y_5472_, v___y_5473_, v___y_5474_, v___y_5475_);
lean_dec(v___y_5475_);
lean_dec_ref(v___y_5474_);
lean_dec(v___y_5473_);
lean_dec_ref(v___y_5472_);
return v_res_5479_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0(lean_object* v_ctorVal_5480_, size_t v_sz_5481_, size_t v_i_5482_, lean_object* v_bs_5483_, lean_object* v___y_5484_, lean_object* v___y_5485_, lean_object* v___y_5486_, lean_object* v___y_5487_){
_start:
{
uint8_t v___x_5489_; 
v___x_5489_ = lean_usize_dec_lt(v_i_5482_, v_sz_5481_);
if (v___x_5489_ == 0)
{
lean_object* v___x_5490_; 
lean_dec_ref(v_ctorVal_5480_);
v___x_5490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5490_, 0, v_bs_5483_);
return v___x_5490_;
}
else
{
lean_object* v_v_5491_; lean_object* v___x_5492_; lean_object* v_bs_x27_5493_; lean_object* v_a_5495_; lean_object* v___y_5501_; lean_object* v_lhs_5512_; lean_object* v_rhs_5513_; lean_object* v___x_5515_; 
v_v_5491_ = lean_array_uget(v_bs_5483_, v_i_5482_);
v___x_5492_ = lean_unsigned_to_nat(0u);
v_bs_x27_5493_ = lean_array_uset(v_bs_5483_, v_i_5482_, v___x_5492_);
v___x_5515_ = lean_infer_type(v_v_5491_, v___y_5484_, v___y_5485_, v___y_5486_, v___y_5487_);
if (lean_ptr_tag(v___x_5515_) == 0)
{
lean_object* v_a_5516_; lean_object* v___x_5517_; 
v_a_5516_ = lean_ctor_get(v___x_5515_, 0);
lean_inc(v_a_5516_);
lean_dec_ref_known(v___x_5515_, 1);
v___x_5517_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_a_5516_, v___y_5485_);
if (lean_ptr_tag(v___x_5517_) == 0)
{
lean_object* v_a_5518_; lean_object* v___x_5519_; uint8_t v___x_5520_; 
v_a_5518_ = lean_ctor_get(v___x_5517_, 0);
lean_inc(v_a_5518_);
lean_dec_ref_known(v___x_5517_, 1);
v___x_5519_ = l_Lean_Expr_cleanupAnnotations(v_a_5518_);
lean_dec(v_a_5518_);
v___x_5520_ = l_Lean_Expr_isApp(v___x_5519_);
if (v___x_5520_ == 0)
{
lean_object* v___x_5521_; 
lean_dec_ref(v___x_5519_);
lean_inc_ref(v_ctorVal_5480_);
v___x_5521_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5480_, v___y_5484_, v___y_5485_, v___y_5486_, v___y_5487_);
v___y_5501_ = v___x_5521_;
goto v___jp_5500_;
}
else
{
lean_object* v___x_5522_; uint8_t v___x_5523_; 
v___x_5522_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5519_);
v___x_5523_ = l_Lean_Expr_isApp(v___x_5522_);
if (v___x_5523_ == 0)
{
lean_object* v___x_5524_; 
lean_dec_ref(v___x_5522_);
lean_dec_ref(v___x_5519_);
lean_inc_ref(v_ctorVal_5480_);
v___x_5524_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5480_, v___y_5484_, v___y_5485_, v___y_5486_, v___y_5487_);
v___y_5501_ = v___x_5524_;
goto v___jp_5500_;
}
else
{
lean_object* v___x_5525_; uint8_t v___x_5526_; 
v___x_5525_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5522_);
v___x_5526_ = l_Lean_Expr_isApp(v___x_5525_);
if (v___x_5526_ == 0)
{
lean_object* v___x_5527_; 
lean_dec_ref(v___x_5525_);
lean_dec_ref(v___x_5522_);
lean_dec_ref(v___x_5519_);
lean_inc_ref(v_ctorVal_5480_);
v___x_5527_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5480_, v___y_5484_, v___y_5485_, v___y_5486_, v___y_5487_);
v___y_5501_ = v___x_5527_;
goto v___jp_5500_;
}
else
{
lean_object* v_arg_5528_; lean_object* v___x_5529_; lean_object* v___x_5530_; uint8_t v___x_5531_; 
v_arg_5528_ = lean_ctor_get(v___x_5519_, 1);
lean_inc_ref(v_arg_5528_);
lean_dec_ref(v___x_5519_);
v___x_5529_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5525_);
v___x_5530_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__1));
v___x_5531_ = l_Lean_Expr_isConstOf(v___x_5529_, v___x_5530_);
if (v___x_5531_ == 0)
{
uint8_t v___x_5532_; 
lean_dec_ref(v___x_5522_);
v___x_5532_ = l_Lean_Expr_isApp(v___x_5529_);
if (v___x_5532_ == 0)
{
lean_object* v___x_5533_; 
lean_dec_ref(v___x_5529_);
lean_dec_ref(v_arg_5528_);
lean_dec_ref(v___x_5525_);
lean_inc_ref(v_ctorVal_5480_);
v___x_5533_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5480_, v___y_5484_, v___y_5485_, v___y_5486_, v___y_5487_);
v___y_5501_ = v___x_5533_;
goto v___jp_5500_;
}
else
{
lean_object* v___x_5534_; lean_object* v___x_5535_; uint8_t v___x_5536_; 
v___x_5534_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5529_);
lean_dec_ref(v___x_5529_);
v___x_5535_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem_spec__0___closed__3));
v___x_5536_ = l_Lean_Expr_isConstOf(v___x_5534_, v___x_5535_);
lean_dec_ref(v___x_5534_);
if (v___x_5536_ == 0)
{
lean_object* v___x_5537_; 
lean_dec_ref(v_arg_5528_);
lean_dec_ref(v___x_5525_);
lean_inc_ref(v_ctorVal_5480_);
v___x_5537_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5480_, v___y_5484_, v___y_5485_, v___y_5486_, v___y_5487_);
v___y_5501_ = v___x_5537_;
goto v___jp_5500_;
}
else
{
lean_object* v_arg_5538_; 
v_arg_5538_ = lean_ctor_get(v___x_5525_, 1);
lean_inc_ref(v_arg_5538_);
lean_dec_ref(v___x_5525_);
v_lhs_5512_ = v_arg_5538_;
v_rhs_5513_ = v_arg_5528_;
goto v___jp_5511_;
}
}
}
else
{
lean_object* v_arg_5539_; 
lean_dec_ref(v___x_5529_);
lean_dec_ref(v___x_5525_);
v_arg_5539_ = lean_ctor_get(v___x_5522_, 1);
lean_inc_ref(v_arg_5539_);
lean_dec_ref(v___x_5522_);
v_lhs_5512_ = v_arg_5539_;
v_rhs_5513_ = v_arg_5528_;
goto v___jp_5511_;
}
}
}
}
}
else
{
lean_object* v_a_5540_; lean_object* v___x_5542_; uint8_t v_isShared_5543_; uint8_t v_isSharedCheck_5547_; 
lean_dec_ref(v_bs_x27_5493_);
lean_dec_ref(v_ctorVal_5480_);
v_a_5540_ = lean_ctor_get(v___x_5517_, 0);
v_isSharedCheck_5547_ = !lean_is_exclusive(v___x_5517_);
if (v_isSharedCheck_5547_ == 0)
{
v___x_5542_ = v___x_5517_;
v_isShared_5543_ = v_isSharedCheck_5547_;
goto v_resetjp_5541_;
}
else
{
lean_inc(v_a_5540_);
lean_dec(v___x_5517_);
v___x_5542_ = lean_box(0);
v_isShared_5543_ = v_isSharedCheck_5547_;
goto v_resetjp_5541_;
}
v_resetjp_5541_:
{
lean_object* v___x_5545_; 
if (v_isShared_5543_ == 0)
{
v___x_5545_ = v___x_5542_;
goto v_reusejp_5544_;
}
else
{
lean_object* v_reuseFailAlloc_5546_; 
v_reuseFailAlloc_5546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5546_, 0, v_a_5540_);
v___x_5545_ = v_reuseFailAlloc_5546_;
goto v_reusejp_5544_;
}
v_reusejp_5544_:
{
return v___x_5545_;
}
}
}
}
else
{
lean_object* v_a_5548_; lean_object* v___x_5550_; uint8_t v_isShared_5551_; uint8_t v_isSharedCheck_5555_; 
lean_dec_ref(v_bs_x27_5493_);
lean_dec_ref(v_ctorVal_5480_);
v_a_5548_ = lean_ctor_get(v___x_5515_, 0);
v_isSharedCheck_5555_ = !lean_is_exclusive(v___x_5515_);
if (v_isSharedCheck_5555_ == 0)
{
v___x_5550_ = v___x_5515_;
v_isShared_5551_ = v_isSharedCheck_5555_;
goto v_resetjp_5549_;
}
else
{
lean_inc(v_a_5548_);
lean_dec(v___x_5515_);
v___x_5550_ = lean_box(0);
v_isShared_5551_ = v_isSharedCheck_5555_;
goto v_resetjp_5549_;
}
v_resetjp_5549_:
{
lean_object* v___x_5553_; 
if (v_isShared_5551_ == 0)
{
v___x_5553_ = v___x_5550_;
goto v_reusejp_5552_;
}
else
{
lean_object* v_reuseFailAlloc_5554_; 
v_reuseFailAlloc_5554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5554_, 0, v_a_5548_);
v___x_5553_ = v_reuseFailAlloc_5554_;
goto v_reusejp_5552_;
}
v_reusejp_5552_:
{
return v___x_5553_;
}
}
}
v___jp_5494_:
{
size_t v___x_5496_; size_t v___x_5497_; lean_object* v___x_5498_; 
v___x_5496_ = ((size_t)1ULL);
v___x_5497_ = lean_usize_add(v_i_5482_, v___x_5496_);
v___x_5498_ = lean_array_uset(v_bs_x27_5493_, v_i_5482_, v_a_5495_);
v_i_5482_ = v___x_5497_;
v_bs_5483_ = v___x_5498_;
goto _start;
}
v___jp_5500_:
{
if (lean_ptr_tag(v___y_5501_) == 0)
{
lean_object* v_a_5502_; 
v_a_5502_ = lean_ctor_get(v___y_5501_, 0);
lean_inc(v_a_5502_);
lean_dec_ref_known(v___y_5501_, 1);
v_a_5495_ = v_a_5502_;
goto v___jp_5494_;
}
else
{
lean_object* v_a_5503_; lean_object* v___x_5505_; uint8_t v_isShared_5506_; uint8_t v_isSharedCheck_5510_; 
lean_dec_ref(v_bs_x27_5493_);
lean_dec_ref(v_ctorVal_5480_);
v_a_5503_ = lean_ctor_get(v___y_5501_, 0);
v_isSharedCheck_5510_ = !lean_is_exclusive(v___y_5501_);
if (v_isSharedCheck_5510_ == 0)
{
v___x_5505_ = v___y_5501_;
v_isShared_5506_ = v_isSharedCheck_5510_;
goto v_resetjp_5504_;
}
else
{
lean_inc(v_a_5503_);
lean_dec(v___y_5501_);
v___x_5505_ = lean_box(0);
v_isShared_5506_ = v_isSharedCheck_5510_;
goto v_resetjp_5504_;
}
v_resetjp_5504_:
{
lean_object* v___x_5508_; 
if (v_isShared_5506_ == 0)
{
v___x_5508_ = v___x_5505_;
goto v_reusejp_5507_;
}
else
{
lean_object* v_reuseFailAlloc_5509_; 
v_reuseFailAlloc_5509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5509_, 0, v_a_5503_);
v___x_5508_ = v_reuseFailAlloc_5509_;
goto v_reusejp_5507_;
}
v_reusejp_5507_:
{
return v___x_5508_;
}
}
}
}
v___jp_5511_:
{
lean_object* v___x_5514_; 
v___x_5514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5514_, 0, v_lhs_5512_);
lean_ctor_set(v___x_5514_, 1, v_rhs_5513_);
v_a_5495_ = v___x_5514_;
goto v___jp_5494_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0___boxed(lean_object* v_ctorVal_5556_, lean_object* v_sz_5557_, lean_object* v_i_5558_, lean_object* v_bs_5559_, lean_object* v___y_5560_, lean_object* v___y_5561_, lean_object* v___y_5562_, lean_object* v___y_5563_, lean_object* v___y_5564_){
_start:
{
size_t v_sz_boxed_5565_; size_t v_i_boxed_5566_; lean_object* v_res_5567_; 
v_sz_boxed_5565_ = lean_unbox_usize(v_sz_5557_);
lean_dec(v_sz_5557_);
v_i_boxed_5566_ = lean_unbox_usize(v_i_5558_);
lean_dec(v_i_5558_);
v_res_5567_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0(v_ctorVal_5556_, v_sz_boxed_5565_, v_i_boxed_5566_, v_bs_5559_, v___y_5560_, v___y_5561_, v___y_5562_, v___y_5563_);
lean_dec(v___y_5563_);
lean_dec_ref(v___y_5562_);
lean_dec(v___y_5561_);
lean_dec_ref(v___y_5560_);
return v_res_5567_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1(void){
_start:
{
lean_object* v___x_5569_; lean_object* v___x_5570_; 
v___x_5569_ = lean_unsigned_to_nat(0u);
v___x_5570_ = l_Lean_Level_ofNat(v___x_5569_);
return v___x_5570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0(lean_object* v_ctorVal_5571_, lean_object* v_us_5572_, lean_object* v_numIndices_5573_, lean_object* v_xs_5574_, lean_object* v_type_5575_, lean_object* v___y_5576_, lean_object* v___y_5577_, lean_object* v___y_5578_, lean_object* v___y_5579_){
_start:
{
lean_object* v_toConstantVal_5581_; lean_object* v_induct_5582_; lean_object* v_numParams_5583_; lean_object* v___x_5584_; lean_object* v_noConfusionName_5585_; lean_object* v___x_5586_; lean_object* v___x_5587_; lean_object* v___x_5588_; lean_object* v_noConfusion_5589_; lean_object* v_noConfusion_5590_; lean_object* v_lower_5592_; lean_object* v_upper_5593_; lean_object* v___x_5700_; lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5703_; lean_object* v_n_5704_; uint8_t v___x_5705_; 
v_toConstantVal_5581_ = lean_ctor_get(v_ctorVal_5571_, 0);
v_induct_5582_ = lean_ctor_get(v_ctorVal_5571_, 1);
v_numParams_5583_ = lean_ctor_get(v_ctorVal_5571_, 3);
v___x_5584_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__0));
lean_inc(v_induct_5582_);
v_noConfusionName_5585_ = l_Lean_Name_str___override(v_induct_5582_, v___x_5584_);
v___x_5586_ = lean_unsigned_to_nat(0u);
v___x_5587_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___closed__1);
v___x_5588_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5588_, 0, v___x_5587_);
lean_ctor_set(v___x_5588_, 1, v_us_5572_);
v_noConfusion_5589_ = l_Lean_mkConst(v_noConfusionName_5585_, v___x_5588_);
v_noConfusion_5590_ = l_Lean_Expr_app___override(v_noConfusion_5589_, v_type_5575_);
v___x_5700_ = lean_array_get_size(v_xs_5574_);
v___x_5701_ = lean_nat_sub(v___x_5700_, v_numParams_5583_);
v___x_5702_ = lean_nat_sub(v___x_5701_, v_numIndices_5573_);
lean_dec(v___x_5701_);
v___x_5703_ = lean_unsigned_to_nat(1u);
v_n_5704_ = lean_nat_sub(v___x_5702_, v___x_5703_);
lean_dec(v___x_5702_);
v___x_5705_ = lean_nat_dec_le(v_n_5704_, v___x_5586_);
if (v___x_5705_ == 0)
{
v_lower_5592_ = v_n_5704_;
v_upper_5593_ = v___x_5700_;
goto v___jp_5591_;
}
else
{
lean_dec(v_n_5704_);
v_lower_5592_ = v___x_5586_;
v_upper_5593_ = v___x_5700_;
goto v___jp_5591_;
}
v___jp_5591_:
{
lean_object* v___x_5594_; lean_object* v___x_5595_; lean_object* v_eqs_5596_; size_t v_sz_5597_; size_t v___x_5598_; lean_object* v___x_5599_; 
lean_inc_ref(v_xs_5574_);
v___x_5594_ = l_Array_toSubarray___redArg(v_xs_5574_, v_lower_5592_, v_upper_5593_);
v___x_5595_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_elimOptParam_spec__0_spec__0___lam__1___closed__0));
v_eqs_5596_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_getCtorAppIndices_x3f_spec__0___redArg(v___x_5594_, v___x_5595_);
v_sz_5597_ = lean_array_size(v_eqs_5596_);
v___x_5598_ = ((size_t)0ULL);
lean_inc_ref(v_eqs_5596_);
lean_inc_ref(v_ctorVal_5571_);
v___x_5599_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__0(v_ctorVal_5571_, v_sz_5597_, v___x_5598_, v_eqs_5596_, v___y_5576_, v___y_5577_, v___y_5578_, v___y_5579_);
if (lean_ptr_tag(v___x_5599_) == 0)
{
lean_object* v_a_5600_; lean_object* v___x_5601_; lean_object* v_fst_5602_; lean_object* v_snd_5603_; lean_object* v___x_5604_; lean_object* v___x_5605_; lean_object* v___x_5606_; lean_object* v___x_5607_; 
v_a_5600_ = lean_ctor_get(v___x_5599_, 0);
lean_inc(v_a_5600_);
lean_dec_ref_known(v___x_5599_, 1);
v___x_5601_ = l_Array_unzip___redArg(v_a_5600_);
lean_dec(v_a_5600_);
v_fst_5602_ = lean_ctor_get(v___x_5601_, 0);
lean_inc(v_fst_5602_);
v_snd_5603_ = lean_ctor_get(v___x_5601_, 1);
lean_inc(v_snd_5603_);
lean_dec_ref(v___x_5601_);
v___x_5604_ = l_Lean_mkAppN(v_noConfusion_5590_, v_fst_5602_);
lean_dec(v_fst_5602_);
v___x_5605_ = l_Lean_mkAppN(v___x_5604_, v_snd_5603_);
lean_dec(v_snd_5603_);
v___x_5606_ = l_Lean_mkAppN(v___x_5605_, v_eqs_5596_);
lean_dec_ref(v_eqs_5596_);
lean_inc_ref(v___x_5606_);
v___x_5607_ = lean_infer_type(v___x_5606_, v___y_5576_, v___y_5577_, v___y_5578_, v___y_5579_);
if (lean_ptr_tag(v___x_5607_) == 0)
{
lean_object* v_a_5608_; lean_object* v___x_5609_; 
v_a_5608_ = lean_ctor_get(v___x_5607_, 0);
lean_inc(v_a_5608_);
lean_dec_ref_known(v___x_5607_, 1);
v___x_5609_ = lean_whnf(v_a_5608_, v___y_5576_, v___y_5577_, v___y_5578_, v___y_5579_);
if (lean_ptr_tag(v___x_5609_) == 0)
{
lean_object* v_a_5610_; 
v_a_5610_ = lean_ctor_get(v___x_5609_, 0);
lean_inc(v_a_5610_);
lean_dec_ref_known(v___x_5609_, 1);
if (lean_obj_tag(v_a_5610_) == 7)
{
lean_object* v_binderType_5611_; lean_object* v___x_5612_; lean_object* v___x_5613_; 
lean_inc_ref(v_toConstantVal_5581_);
lean_dec_ref(v_ctorVal_5571_);
v_binderType_5611_ = lean_ctor_get(v_a_5610_, 1);
lean_inc_ref(v_binderType_5611_);
lean_dec_ref_known(v_a_5610_, 3);
v___x_5612_ = lean_box(0);
v___x_5613_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_binderType_5611_, v___x_5612_, v___y_5576_, v___y_5577_, v___y_5578_, v___y_5579_);
if (lean_ptr_tag(v___x_5613_) == 0)
{
lean_object* v_a_5614_; lean_object* v___x_5615_; lean_object* v___x_5616_; lean_object* v___x_5617_; 
v_a_5614_ = lean_ctor_get(v___x_5613_, 0);
lean_inc_n(v_a_5614_, 2);
lean_dec_ref_known(v___x_5613_, 1);
v___x_5615_ = l_Lean_Expr_app___override(v___x_5606_, v_a_5614_);
v___x_5616_ = l_Lean_Expr_mvarId_x21(v_a_5614_);
lean_dec(v_a_5614_);
v___x_5617_ = l_Lean_MVarId_intros(v___x_5616_, v___y_5576_, v___y_5577_, v___y_5578_, v___y_5579_);
if (lean_ptr_tag(v___x_5617_) == 0)
{
lean_object* v_a_5618_; lean_object* v_snd_5619_; lean_object* v_name_5620_; lean_object* v___x_5621_; 
v_a_5618_ = lean_ctor_get(v___x_5617_, 0);
lean_inc(v_a_5618_);
lean_dec_ref_known(v___x_5617_, 1);
v_snd_5619_ = lean_ctor_get(v_a_5618_, 1);
lean_inc(v_snd_5619_);
lean_dec(v_a_5618_);
v_name_5620_ = lean_ctor_get(v_toConstantVal_5581_, 0);
lean_inc(v_name_5620_);
lean_dec_ref(v_toConstantVal_5581_);
v___x_5621_ = l___private_Lean_Meta_Injective_0__Lean_Meta_splitAndAssumption(v_snd_5619_, v_name_5620_, v___y_5576_, v___y_5577_, v___y_5578_, v___y_5579_);
if (lean_ptr_tag(v___x_5621_) == 0)
{
lean_object* v___x_5622_; lean_object* v_a_5623_; lean_object* v___x_5625_; uint8_t v_isShared_5626_; uint8_t v_isSharedCheck_5650_; 
lean_dec_ref_known(v___x_5621_, 1);
v___x_5622_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkCtorEqBySubst_spec__1___redArg(v___x_5615_, v___y_5577_);
v_a_5623_ = lean_ctor_get(v___x_5622_, 0);
v_isSharedCheck_5650_ = !lean_is_exclusive(v___x_5622_);
if (v_isSharedCheck_5650_ == 0)
{
v___x_5625_ = v___x_5622_;
v_isShared_5626_ = v_isSharedCheck_5650_;
goto v_resetjp_5624_;
}
else
{
lean_inc(v_a_5623_);
lean_dec(v___x_5622_);
v___x_5625_ = lean_box(0);
v_isShared_5626_ = v_isSharedCheck_5650_;
goto v_resetjp_5624_;
}
v_resetjp_5624_:
{
uint8_t v___x_5627_; uint8_t v___x_5628_; uint8_t v___x_5629_; lean_object* v___x_5630_; 
v___x_5627_ = 0;
v___x_5628_ = 1;
v___x_5629_ = 1;
v___x_5630_ = l_Lean_Meta_mkLambdaFVars(v_xs_5574_, v_a_5623_, v___x_5627_, v___x_5628_, v___x_5627_, v___x_5628_, v___x_5629_, v___y_5576_, v___y_5577_, v___y_5578_, v___y_5579_);
lean_dec_ref(v_xs_5574_);
if (lean_ptr_tag(v___x_5630_) == 0)
{
lean_object* v_a_5631_; lean_object* v___x_5633_; uint8_t v_isShared_5634_; uint8_t v_isSharedCheck_5641_; 
v_a_5631_ = lean_ctor_get(v___x_5630_, 0);
v_isSharedCheck_5641_ = !lean_is_exclusive(v___x_5630_);
if (v_isSharedCheck_5641_ == 0)
{
v___x_5633_ = v___x_5630_;
v_isShared_5634_ = v_isSharedCheck_5641_;
goto v_resetjp_5632_;
}
else
{
lean_inc(v_a_5631_);
lean_dec(v___x_5630_);
v___x_5633_ = lean_box(0);
v_isShared_5634_ = v_isSharedCheck_5641_;
goto v_resetjp_5632_;
}
v_resetjp_5632_:
{
lean_object* v___x_5636_; 
if (v_isShared_5626_ == 0)
{
lean_ctor_set_tag(v___x_5625_, 1);
lean_ctor_set(v___x_5625_, 0, v_a_5631_);
v___x_5636_ = v___x_5625_;
goto v_reusejp_5635_;
}
else
{
lean_object* v_reuseFailAlloc_5640_; 
v_reuseFailAlloc_5640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5640_, 0, v_a_5631_);
v___x_5636_ = v_reuseFailAlloc_5640_;
goto v_reusejp_5635_;
}
v_reusejp_5635_:
{
lean_object* v___x_5638_; 
if (v_isShared_5634_ == 0)
{
lean_ctor_set(v___x_5633_, 0, v___x_5636_);
v___x_5638_ = v___x_5633_;
goto v_reusejp_5637_;
}
else
{
lean_object* v_reuseFailAlloc_5639_; 
v_reuseFailAlloc_5639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5639_, 0, v___x_5636_);
v___x_5638_ = v_reuseFailAlloc_5639_;
goto v_reusejp_5637_;
}
v_reusejp_5637_:
{
return v___x_5638_;
}
}
}
}
else
{
lean_object* v_a_5642_; lean_object* v___x_5644_; uint8_t v_isShared_5645_; uint8_t v_isSharedCheck_5649_; 
lean_del_object(v___x_5625_);
v_a_5642_ = lean_ctor_get(v___x_5630_, 0);
v_isSharedCheck_5649_ = !lean_is_exclusive(v___x_5630_);
if (v_isSharedCheck_5649_ == 0)
{
v___x_5644_ = v___x_5630_;
v_isShared_5645_ = v_isSharedCheck_5649_;
goto v_resetjp_5643_;
}
else
{
lean_inc(v_a_5642_);
lean_dec(v___x_5630_);
v___x_5644_ = lean_box(0);
v_isShared_5645_ = v_isSharedCheck_5649_;
goto v_resetjp_5643_;
}
v_resetjp_5643_:
{
lean_object* v___x_5647_; 
if (v_isShared_5645_ == 0)
{
v___x_5647_ = v___x_5644_;
goto v_reusejp_5646_;
}
else
{
lean_object* v_reuseFailAlloc_5648_; 
v_reuseFailAlloc_5648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5648_, 0, v_a_5642_);
v___x_5647_ = v_reuseFailAlloc_5648_;
goto v_reusejp_5646_;
}
v_reusejp_5646_:
{
return v___x_5647_;
}
}
}
}
}
else
{
lean_object* v_a_5651_; lean_object* v___x_5653_; uint8_t v_isShared_5654_; uint8_t v_isSharedCheck_5658_; 
lean_dec_ref(v___x_5615_);
lean_dec_ref(v_xs_5574_);
v_a_5651_ = lean_ctor_get(v___x_5621_, 0);
v_isSharedCheck_5658_ = !lean_is_exclusive(v___x_5621_);
if (v_isSharedCheck_5658_ == 0)
{
v___x_5653_ = v___x_5621_;
v_isShared_5654_ = v_isSharedCheck_5658_;
goto v_resetjp_5652_;
}
else
{
lean_inc(v_a_5651_);
lean_dec(v___x_5621_);
v___x_5653_ = lean_box(0);
v_isShared_5654_ = v_isSharedCheck_5658_;
goto v_resetjp_5652_;
}
v_resetjp_5652_:
{
lean_object* v___x_5656_; 
if (v_isShared_5654_ == 0)
{
v___x_5656_ = v___x_5653_;
goto v_reusejp_5655_;
}
else
{
lean_object* v_reuseFailAlloc_5657_; 
v_reuseFailAlloc_5657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5657_, 0, v_a_5651_);
v___x_5656_ = v_reuseFailAlloc_5657_;
goto v_reusejp_5655_;
}
v_reusejp_5655_:
{
return v___x_5656_;
}
}
}
}
else
{
lean_object* v_a_5659_; lean_object* v___x_5661_; uint8_t v_isShared_5662_; uint8_t v_isSharedCheck_5666_; 
lean_dec_ref(v___x_5615_);
lean_dec_ref(v_toConstantVal_5581_);
lean_dec_ref(v_xs_5574_);
v_a_5659_ = lean_ctor_get(v___x_5617_, 0);
v_isSharedCheck_5666_ = !lean_is_exclusive(v___x_5617_);
if (v_isSharedCheck_5666_ == 0)
{
v___x_5661_ = v___x_5617_;
v_isShared_5662_ = v_isSharedCheck_5666_;
goto v_resetjp_5660_;
}
else
{
lean_inc(v_a_5659_);
lean_dec(v___x_5617_);
v___x_5661_ = lean_box(0);
v_isShared_5662_ = v_isSharedCheck_5666_;
goto v_resetjp_5660_;
}
v_resetjp_5660_:
{
lean_object* v___x_5664_; 
if (v_isShared_5662_ == 0)
{
v___x_5664_ = v___x_5661_;
goto v_reusejp_5663_;
}
else
{
lean_object* v_reuseFailAlloc_5665_; 
v_reuseFailAlloc_5665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5665_, 0, v_a_5659_);
v___x_5664_ = v_reuseFailAlloc_5665_;
goto v_reusejp_5663_;
}
v_reusejp_5663_:
{
return v___x_5664_;
}
}
}
}
else
{
lean_object* v_a_5667_; lean_object* v___x_5669_; uint8_t v_isShared_5670_; uint8_t v_isSharedCheck_5674_; 
lean_dec_ref(v___x_5606_);
lean_dec_ref(v_toConstantVal_5581_);
lean_dec_ref(v_xs_5574_);
v_a_5667_ = lean_ctor_get(v___x_5613_, 0);
v_isSharedCheck_5674_ = !lean_is_exclusive(v___x_5613_);
if (v_isSharedCheck_5674_ == 0)
{
v___x_5669_ = v___x_5613_;
v_isShared_5670_ = v_isSharedCheck_5674_;
goto v_resetjp_5668_;
}
else
{
lean_inc(v_a_5667_);
lean_dec(v___x_5613_);
v___x_5669_ = lean_box(0);
v_isShared_5670_ = v_isSharedCheck_5674_;
goto v_resetjp_5668_;
}
v_resetjp_5668_:
{
lean_object* v___x_5672_; 
if (v_isShared_5670_ == 0)
{
v___x_5672_ = v___x_5669_;
goto v_reusejp_5671_;
}
else
{
lean_object* v_reuseFailAlloc_5673_; 
v_reuseFailAlloc_5673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5673_, 0, v_a_5667_);
v___x_5672_ = v_reuseFailAlloc_5673_;
goto v_reusejp_5671_;
}
v_reusejp_5671_:
{
return v___x_5672_;
}
}
}
}
else
{
lean_object* v___x_5675_; 
lean_dec(v_a_5610_);
lean_dec_ref(v___x_5606_);
lean_dec_ref(v_xs_5574_);
v___x_5675_ = l___private_Lean_Meta_Injective_0__Lean_Meta_failedToGenHInj___redArg(v_ctorVal_5571_, v___y_5576_, v___y_5577_, v___y_5578_, v___y_5579_);
return v___x_5675_;
}
}
else
{
lean_object* v_a_5676_; lean_object* v___x_5678_; uint8_t v_isShared_5679_; uint8_t v_isSharedCheck_5683_; 
lean_dec_ref(v___x_5606_);
lean_dec_ref(v_xs_5574_);
lean_dec_ref(v_ctorVal_5571_);
v_a_5676_ = lean_ctor_get(v___x_5609_, 0);
v_isSharedCheck_5683_ = !lean_is_exclusive(v___x_5609_);
if (v_isSharedCheck_5683_ == 0)
{
v___x_5678_ = v___x_5609_;
v_isShared_5679_ = v_isSharedCheck_5683_;
goto v_resetjp_5677_;
}
else
{
lean_inc(v_a_5676_);
lean_dec(v___x_5609_);
v___x_5678_ = lean_box(0);
v_isShared_5679_ = v_isSharedCheck_5683_;
goto v_resetjp_5677_;
}
v_resetjp_5677_:
{
lean_object* v___x_5681_; 
if (v_isShared_5679_ == 0)
{
v___x_5681_ = v___x_5678_;
goto v_reusejp_5680_;
}
else
{
lean_object* v_reuseFailAlloc_5682_; 
v_reuseFailAlloc_5682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5682_, 0, v_a_5676_);
v___x_5681_ = v_reuseFailAlloc_5682_;
goto v_reusejp_5680_;
}
v_reusejp_5680_:
{
return v___x_5681_;
}
}
}
}
else
{
lean_object* v_a_5684_; lean_object* v___x_5686_; uint8_t v_isShared_5687_; uint8_t v_isSharedCheck_5691_; 
lean_dec_ref(v___x_5606_);
lean_dec_ref(v_xs_5574_);
lean_dec_ref(v_ctorVal_5571_);
v_a_5684_ = lean_ctor_get(v___x_5607_, 0);
v_isSharedCheck_5691_ = !lean_is_exclusive(v___x_5607_);
if (v_isSharedCheck_5691_ == 0)
{
v___x_5686_ = v___x_5607_;
v_isShared_5687_ = v_isSharedCheck_5691_;
goto v_resetjp_5685_;
}
else
{
lean_inc(v_a_5684_);
lean_dec(v___x_5607_);
v___x_5686_ = lean_box(0);
v_isShared_5687_ = v_isSharedCheck_5691_;
goto v_resetjp_5685_;
}
v_resetjp_5685_:
{
lean_object* v___x_5689_; 
if (v_isShared_5687_ == 0)
{
v___x_5689_ = v___x_5686_;
goto v_reusejp_5688_;
}
else
{
lean_object* v_reuseFailAlloc_5690_; 
v_reuseFailAlloc_5690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5690_, 0, v_a_5684_);
v___x_5689_ = v_reuseFailAlloc_5690_;
goto v_reusejp_5688_;
}
v_reusejp_5688_:
{
return v___x_5689_;
}
}
}
}
else
{
lean_object* v_a_5692_; lean_object* v___x_5694_; uint8_t v_isShared_5695_; uint8_t v_isSharedCheck_5699_; 
lean_dec_ref(v_eqs_5596_);
lean_dec_ref(v_noConfusion_5590_);
lean_dec_ref(v_xs_5574_);
lean_dec_ref(v_ctorVal_5571_);
v_a_5692_ = lean_ctor_get(v___x_5599_, 0);
v_isSharedCheck_5699_ = !lean_is_exclusive(v___x_5599_);
if (v_isSharedCheck_5699_ == 0)
{
v___x_5694_ = v___x_5599_;
v_isShared_5695_ = v_isSharedCheck_5699_;
goto v_resetjp_5693_;
}
else
{
lean_inc(v_a_5692_);
lean_dec(v___x_5599_);
v___x_5694_ = lean_box(0);
v_isShared_5695_ = v_isSharedCheck_5699_;
goto v_resetjp_5693_;
}
v_resetjp_5693_:
{
lean_object* v___x_5697_; 
if (v_isShared_5695_ == 0)
{
v___x_5697_ = v___x_5694_;
goto v_reusejp_5696_;
}
else
{
lean_object* v_reuseFailAlloc_5698_; 
v_reuseFailAlloc_5698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5698_, 0, v_a_5692_);
v___x_5697_ = v_reuseFailAlloc_5698_;
goto v_reusejp_5696_;
}
v_reusejp_5696_:
{
return v___x_5697_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___boxed(lean_object* v_ctorVal_5706_, lean_object* v_us_5707_, lean_object* v_numIndices_5708_, lean_object* v_xs_5709_, lean_object* v_type_5710_, lean_object* v___y_5711_, lean_object* v___y_5712_, lean_object* v___y_5713_, lean_object* v___y_5714_, lean_object* v___y_5715_){
_start:
{
lean_object* v_res_5716_; 
v_res_5716_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0(v_ctorVal_5706_, v_us_5707_, v_numIndices_5708_, v_xs_5709_, v_type_5710_, v___y_5711_, v___y_5712_, v___y_5713_, v___y_5714_);
lean_dec(v___y_5714_);
lean_dec_ref(v___y_5713_);
lean_dec(v___y_5712_);
lean_dec_ref(v___y_5711_);
lean_dec(v_numIndices_5708_);
return v_res_5716_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f(lean_object* v_ctorVal_5717_, lean_object* v_typeInfo_5718_, lean_object* v_a_5719_, lean_object* v_a_5720_, lean_object* v_a_5721_, lean_object* v_a_5722_){
_start:
{
lean_object* v_thmType_5724_; lean_object* v_us_5725_; lean_object* v_numIndices_5726_; lean_object* v___f_5727_; uint8_t v___x_5728_; lean_object* v___x_5729_; 
v_thmType_5724_ = lean_ctor_get(v_typeInfo_5718_, 0);
lean_inc_ref(v_thmType_5724_);
v_us_5725_ = lean_ctor_get(v_typeInfo_5718_, 1);
lean_inc(v_us_5725_);
v_numIndices_5726_ = lean_ctor_get(v_typeInfo_5718_, 2);
lean_inc(v_numIndices_5726_);
lean_dec_ref(v_typeInfo_5718_);
v___f_5727_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___lam__0___boxed), 10, 3);
lean_closure_set(v___f_5727_, 0, v_ctorVal_5717_);
lean_closure_set(v___f_5727_, 1, v_us_5725_);
lean_closure_set(v___f_5727_, 2, v_numIndices_5726_);
v___x_5728_ = 0;
v___x_5729_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f_spec__1___redArg(v_thmType_5724_, v___f_5727_, v___x_5728_, v___x_5728_, v_a_5719_, v_a_5720_, v_a_5721_, v_a_5722_);
return v___x_5729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f___boxed(lean_object* v_ctorVal_5730_, lean_object* v_typeInfo_5731_, lean_object* v_a_5732_, lean_object* v_a_5733_, lean_object* v_a_5734_, lean_object* v_a_5735_, lean_object* v_a_5736_){
_start:
{
lean_object* v_res_5737_; 
v_res_5737_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f(v_ctorVal_5730_, v_typeInfo_5731_, v_a_5732_, v_a_5733_, v_a_5734_, v_a_5735_);
lean_dec(v_a_5735_);
lean_dec_ref(v_a_5734_);
lean_dec(v_a_5733_);
lean_dec_ref(v_a_5732_);
return v_res_5737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHInjectiveTheoremNameFor(lean_object* v_ctorName_5740_){
_start:
{
lean_object* v___x_5741_; lean_object* v___x_5742_; 
v___x_5741_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_5742_ = l_Lean_Name_str___override(v_ctorName_5740_, v___x_5741_);
return v___x_5742_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f(lean_object* v_thmName_5743_, lean_object* v_ctorVal_5744_, lean_object* v_a_5745_, lean_object* v_a_5746_, lean_object* v_a_5747_, lean_object* v_a_5748_){
_start:
{
lean_object* v___x_5750_; 
lean_inc_ref(v_ctorVal_5744_);
v___x_5750_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjType_x3f(v_ctorVal_5744_, v_a_5745_, v_a_5746_, v_a_5747_, v_a_5748_);
if (lean_ptr_tag(v___x_5750_) == 0)
{
lean_object* v_a_5751_; lean_object* v___x_5753_; uint8_t v_isShared_5754_; uint8_t v_isSharedCheck_5812_; 
v_a_5751_ = lean_ctor_get(v___x_5750_, 0);
v_isSharedCheck_5812_ = !lean_is_exclusive(v___x_5750_);
if (v_isSharedCheck_5812_ == 0)
{
v___x_5753_ = v___x_5750_;
v_isShared_5754_ = v_isSharedCheck_5812_;
goto v_resetjp_5752_;
}
else
{
lean_inc(v_a_5751_);
lean_dec(v___x_5750_);
v___x_5753_ = lean_box(0);
v_isShared_5754_ = v_isSharedCheck_5812_;
goto v_resetjp_5752_;
}
v_resetjp_5752_:
{
if (lean_obj_tag(v_a_5751_) == 1)
{
lean_object* v_val_5755_; lean_object* v___x_5756_; 
lean_del_object(v___x_5753_);
v_val_5755_ = lean_ctor_get(v_a_5751_, 0);
lean_inc_n(v_val_5755_, 2);
lean_dec_ref_known(v_a_5751_, 1);
lean_inc_ref(v_ctorVal_5744_);
v___x_5756_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheoremValue_x3f(v_ctorVal_5744_, v_val_5755_, v_a_5745_, v_a_5746_, v_a_5747_, v_a_5748_);
if (lean_ptr_tag(v___x_5756_) == 0)
{
lean_object* v_a_5757_; lean_object* v___x_5759_; uint8_t v_isShared_5760_; uint8_t v_isSharedCheck_5799_; 
v_a_5757_ = lean_ctor_get(v___x_5756_, 0);
v_isSharedCheck_5799_ = !lean_is_exclusive(v___x_5756_);
if (v_isSharedCheck_5799_ == 0)
{
v___x_5759_ = v___x_5756_;
v_isShared_5760_ = v_isSharedCheck_5799_;
goto v_resetjp_5758_;
}
else
{
lean_inc(v_a_5757_);
lean_dec(v___x_5756_);
v___x_5759_ = lean_box(0);
v_isShared_5760_ = v_isSharedCheck_5799_;
goto v_resetjp_5758_;
}
v_resetjp_5758_:
{
if (lean_obj_tag(v_a_5757_) == 1)
{
lean_object* v_toConstantVal_5761_; lean_object* v_val_5762_; lean_object* v___x_5764_; uint8_t v_isShared_5765_; uint8_t v_isSharedCheck_5794_; 
v_toConstantVal_5761_ = lean_ctor_get(v_ctorVal_5744_, 0);
lean_inc_ref(v_toConstantVal_5761_);
lean_dec_ref(v_ctorVal_5744_);
v_val_5762_ = lean_ctor_get(v_a_5757_, 0);
v_isSharedCheck_5794_ = !lean_is_exclusive(v_a_5757_);
if (v_isSharedCheck_5794_ == 0)
{
v___x_5764_ = v_a_5757_;
v_isShared_5765_ = v_isSharedCheck_5794_;
goto v_resetjp_5763_;
}
else
{
lean_inc(v_val_5762_);
lean_dec(v_a_5757_);
v___x_5764_ = lean_box(0);
v_isShared_5765_ = v_isSharedCheck_5794_;
goto v_resetjp_5763_;
}
v_resetjp_5763_:
{
lean_object* v_levelParams_5766_; lean_object* v___x_5768_; uint8_t v_isShared_5769_; uint8_t v_isSharedCheck_5791_; 
v_levelParams_5766_ = lean_ctor_get(v_toConstantVal_5761_, 1);
v_isSharedCheck_5791_ = !lean_is_exclusive(v_toConstantVal_5761_);
if (v_isSharedCheck_5791_ == 0)
{
lean_object* v_unused_5792_; lean_object* v_unused_5793_; 
v_unused_5792_ = lean_ctor_get(v_toConstantVal_5761_, 2);
lean_dec(v_unused_5792_);
v_unused_5793_ = lean_ctor_get(v_toConstantVal_5761_, 0);
lean_dec(v_unused_5793_);
v___x_5768_ = v_toConstantVal_5761_;
v_isShared_5769_ = v_isSharedCheck_5791_;
goto v_resetjp_5767_;
}
else
{
lean_inc(v_levelParams_5766_);
lean_dec(v_toConstantVal_5761_);
v___x_5768_ = lean_box(0);
v_isShared_5769_ = v_isSharedCheck_5791_;
goto v_resetjp_5767_;
}
v_resetjp_5767_:
{
lean_object* v_thmType_5770_; lean_object* v___x_5772_; uint8_t v_isShared_5773_; uint8_t v_isSharedCheck_5788_; 
v_thmType_5770_ = lean_ctor_get(v_val_5755_, 0);
v_isSharedCheck_5788_ = !lean_is_exclusive(v_val_5755_);
if (v_isSharedCheck_5788_ == 0)
{
lean_object* v_unused_5789_; lean_object* v_unused_5790_; 
v_unused_5789_ = lean_ctor_get(v_val_5755_, 2);
lean_dec(v_unused_5789_);
v_unused_5790_ = lean_ctor_get(v_val_5755_, 1);
lean_dec(v_unused_5790_);
v___x_5772_ = v_val_5755_;
v_isShared_5773_ = v_isSharedCheck_5788_;
goto v_resetjp_5771_;
}
else
{
lean_inc(v_thmType_5770_);
lean_dec(v_val_5755_);
v___x_5772_ = lean_box(0);
v_isShared_5773_ = v_isSharedCheck_5788_;
goto v_resetjp_5771_;
}
v_resetjp_5771_:
{
lean_object* v___x_5775_; 
lean_inc(v_thmName_5743_);
if (v_isShared_5769_ == 0)
{
lean_ctor_set(v___x_5768_, 2, v_thmType_5770_);
lean_ctor_set(v___x_5768_, 0, v_thmName_5743_);
v___x_5775_ = v___x_5768_;
goto v_reusejp_5774_;
}
else
{
lean_object* v_reuseFailAlloc_5787_; 
v_reuseFailAlloc_5787_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5787_, 0, v_thmName_5743_);
lean_ctor_set(v_reuseFailAlloc_5787_, 1, v_levelParams_5766_);
lean_ctor_set(v_reuseFailAlloc_5787_, 2, v_thmType_5770_);
v___x_5775_ = v_reuseFailAlloc_5787_;
goto v_reusejp_5774_;
}
v_reusejp_5774_:
{
lean_object* v___x_5776_; lean_object* v___x_5777_; lean_object* v___x_5779_; 
v___x_5776_ = lean_box(0);
v___x_5777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5777_, 0, v_thmName_5743_);
lean_ctor_set(v___x_5777_, 1, v___x_5776_);
if (v_isShared_5773_ == 0)
{
lean_ctor_set(v___x_5772_, 2, v___x_5777_);
lean_ctor_set(v___x_5772_, 1, v_val_5762_);
lean_ctor_set(v___x_5772_, 0, v___x_5775_);
v___x_5779_ = v___x_5772_;
goto v_reusejp_5778_;
}
else
{
lean_object* v_reuseFailAlloc_5786_; 
v_reuseFailAlloc_5786_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5786_, 0, v___x_5775_);
lean_ctor_set(v_reuseFailAlloc_5786_, 1, v_val_5762_);
lean_ctor_set(v_reuseFailAlloc_5786_, 2, v___x_5777_);
v___x_5779_ = v_reuseFailAlloc_5786_;
goto v_reusejp_5778_;
}
v_reusejp_5778_:
{
lean_object* v___x_5781_; 
if (v_isShared_5765_ == 0)
{
lean_ctor_set(v___x_5764_, 0, v___x_5779_);
v___x_5781_ = v___x_5764_;
goto v_reusejp_5780_;
}
else
{
lean_object* v_reuseFailAlloc_5785_; 
v_reuseFailAlloc_5785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5785_, 0, v___x_5779_);
v___x_5781_ = v_reuseFailAlloc_5785_;
goto v_reusejp_5780_;
}
v_reusejp_5780_:
{
lean_object* v___x_5783_; 
if (v_isShared_5760_ == 0)
{
lean_ctor_set(v___x_5759_, 0, v___x_5781_);
v___x_5783_ = v___x_5759_;
goto v_reusejp_5782_;
}
else
{
lean_object* v_reuseFailAlloc_5784_; 
v_reuseFailAlloc_5784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5784_, 0, v___x_5781_);
v___x_5783_ = v_reuseFailAlloc_5784_;
goto v_reusejp_5782_;
}
v_reusejp_5782_:
{
return v___x_5783_;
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
lean_object* v___x_5795_; lean_object* v___x_5797_; 
lean_dec(v_a_5757_);
lean_dec(v_val_5755_);
lean_dec_ref(v_ctorVal_5744_);
lean_dec(v_thmName_5743_);
v___x_5795_ = lean_box(0);
if (v_isShared_5760_ == 0)
{
lean_ctor_set(v___x_5759_, 0, v___x_5795_);
v___x_5797_ = v___x_5759_;
goto v_reusejp_5796_;
}
else
{
lean_object* v_reuseFailAlloc_5798_; 
v_reuseFailAlloc_5798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5798_, 0, v___x_5795_);
v___x_5797_ = v_reuseFailAlloc_5798_;
goto v_reusejp_5796_;
}
v_reusejp_5796_:
{
return v___x_5797_;
}
}
}
}
else
{
lean_object* v_a_5800_; lean_object* v___x_5802_; uint8_t v_isShared_5803_; uint8_t v_isSharedCheck_5807_; 
lean_dec(v_val_5755_);
lean_dec_ref(v_ctorVal_5744_);
lean_dec(v_thmName_5743_);
v_a_5800_ = lean_ctor_get(v___x_5756_, 0);
v_isSharedCheck_5807_ = !lean_is_exclusive(v___x_5756_);
if (v_isSharedCheck_5807_ == 0)
{
v___x_5802_ = v___x_5756_;
v_isShared_5803_ = v_isSharedCheck_5807_;
goto v_resetjp_5801_;
}
else
{
lean_inc(v_a_5800_);
lean_dec(v___x_5756_);
v___x_5802_ = lean_box(0);
v_isShared_5803_ = v_isSharedCheck_5807_;
goto v_resetjp_5801_;
}
v_resetjp_5801_:
{
lean_object* v___x_5805_; 
if (v_isShared_5803_ == 0)
{
v___x_5805_ = v___x_5802_;
goto v_reusejp_5804_;
}
else
{
lean_object* v_reuseFailAlloc_5806_; 
v_reuseFailAlloc_5806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5806_, 0, v_a_5800_);
v___x_5805_ = v_reuseFailAlloc_5806_;
goto v_reusejp_5804_;
}
v_reusejp_5804_:
{
return v___x_5805_;
}
}
}
}
else
{
lean_object* v___x_5808_; lean_object* v___x_5810_; 
lean_dec(v_a_5751_);
lean_dec_ref(v_ctorVal_5744_);
lean_dec(v_thmName_5743_);
v___x_5808_ = lean_box(0);
if (v_isShared_5754_ == 0)
{
lean_ctor_set(v___x_5753_, 0, v___x_5808_);
v___x_5810_ = v___x_5753_;
goto v_reusejp_5809_;
}
else
{
lean_object* v_reuseFailAlloc_5811_; 
v_reuseFailAlloc_5811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5811_, 0, v___x_5808_);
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
lean_object* v_a_5813_; lean_object* v___x_5815_; uint8_t v_isShared_5816_; uint8_t v_isSharedCheck_5820_; 
lean_dec_ref(v_ctorVal_5744_);
lean_dec(v_thmName_5743_);
v_a_5813_ = lean_ctor_get(v___x_5750_, 0);
v_isSharedCheck_5820_ = !lean_is_exclusive(v___x_5750_);
if (v_isSharedCheck_5820_ == 0)
{
v___x_5815_ = v___x_5750_;
v_isShared_5816_ = v_isSharedCheck_5820_;
goto v_resetjp_5814_;
}
else
{
lean_inc(v_a_5813_);
lean_dec(v___x_5750_);
v___x_5815_ = lean_box(0);
v_isShared_5816_ = v_isSharedCheck_5820_;
goto v_resetjp_5814_;
}
v_resetjp_5814_:
{
lean_object* v___x_5818_; 
if (v_isShared_5816_ == 0)
{
v___x_5818_ = v___x_5815_;
goto v_reusejp_5817_;
}
else
{
lean_object* v_reuseFailAlloc_5819_; 
v_reuseFailAlloc_5819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5819_, 0, v_a_5813_);
v___x_5818_ = v_reuseFailAlloc_5819_;
goto v_reusejp_5817_;
}
v_reusejp_5817_:
{
return v___x_5818_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f___boxed(lean_object* v_thmName_5821_, lean_object* v_ctorVal_5822_, lean_object* v_a_5823_, lean_object* v_a_5824_, lean_object* v_a_5825_, lean_object* v_a_5826_, lean_object* v_a_5827_){
_start:
{
lean_object* v_res_5828_; 
v_res_5828_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f(v_thmName_5821_, v_ctorVal_5822_, v_a_5823_, v_a_5824_, v_a_5825_, v_a_5826_);
lean_dec(v_a_5826_);
lean_dec_ref(v_a_5825_);
lean_dec(v_a_5824_);
lean_dec_ref(v_a_5823_);
return v_res_5828_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(lean_object* v_x_5829_){
_start:
{
lean_object* v___x_5830_; uint8_t v___x_5831_; 
v___x_5830_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_5831_ = lean_string_dec_eq(v_x_5829_, v___x_5830_);
return v___x_5831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object* v_x_5832_){
_start:
{
uint8_t v_res_5833_; lean_object* v_r_5834_; 
v_res_5833_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(v_x_5832_);
lean_dec_ref(v_x_5832_);
v_r_5834_ = lean_box(v_res_5833_);
return v_r_5834_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(lean_object* v_env_5835_, lean_object* v_n_5836_){
_start:
{
if (lean_obj_tag(v_n_5836_) == 1)
{
lean_object* v_pre_5837_; lean_object* v_str_5838_; lean_object* v___x_5839_; uint8_t v___x_5840_; 
v_pre_5837_ = lean_ctor_get(v_n_5836_, 0);
v_str_5838_ = lean_ctor_get(v_n_5836_, 1);
v___x_5839_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_5840_ = lean_string_dec_eq(v_str_5838_, v___x_5839_);
if (v___x_5840_ == 0)
{
return v___x_5840_;
}
else
{
uint8_t v___x_5841_; lean_object* v___x_5842_; 
v___x_5841_ = 0;
v___x_5842_ = l_Lean_Environment_find_x3f(v_env_5835_, v_pre_5837_, v___x_5841_);
if (lean_obj_tag(v___x_5842_) == 1)
{
lean_object* v_val_5843_; 
v_val_5843_ = lean_ctor_get(v___x_5842_, 0);
lean_inc(v_val_5843_);
lean_dec_ref_known(v___x_5842_, 1);
if (lean_obj_tag(v_val_5843_) == 6)
{
lean_object* v_val_5844_; lean_object* v_induct_5845_; lean_object* v___x_5846_; 
v_val_5844_ = lean_ctor_get(v_val_5843_, 0);
lean_inc_ref(v_val_5844_);
lean_dec_ref_known(v_val_5843_, 1);
v_induct_5845_ = lean_ctor_get(v_val_5844_, 1);
lean_inc(v_induct_5845_);
lean_dec_ref(v_val_5844_);
v___x_5846_ = l_Lean_Environment_find_x3f(v_env_5835_, v_induct_5845_, v___x_5841_);
lean_dec(v_induct_5845_);
if (lean_obj_tag(v___x_5846_) == 1)
{
lean_object* v_val_5847_; 
v_val_5847_ = lean_ctor_get(v___x_5846_, 0);
lean_inc(v_val_5847_);
lean_dec_ref_known(v___x_5846_, 1);
if (lean_obj_tag(v_val_5847_) == 5)
{
lean_object* v_val_5848_; uint8_t v_hasLargeElim_5849_; 
v_val_5848_ = lean_ctor_get(v_val_5847_, 0);
lean_inc_ref(v_val_5848_);
lean_dec_ref_known(v_val_5847_, 1);
v_hasLargeElim_5849_ = lean_ctor_get_uint8(v_val_5848_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_5848_);
if (v_hasLargeElim_5849_ == 1)
{
return v_hasLargeElim_5849_;
}
else
{
return v___x_5841_;
}
}
else
{
lean_dec(v_val_5847_);
return v___x_5841_;
}
}
else
{
lean_dec(v___x_5846_);
return v___x_5841_;
}
}
else
{
lean_dec(v_val_5843_);
return v___x_5841_;
}
}
else
{
lean_dec(v___x_5842_);
return v___x_5841_;
}
}
}
else
{
uint8_t v___x_5850_; 
v___x_5850_ = 0;
return v___x_5850_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object* v_env_5851_, lean_object* v_n_5852_){
_start:
{
uint8_t v_res_5853_; lean_object* v_r_5854_; 
v_res_5853_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(v_env_5851_, v_n_5852_);
lean_dec(v_n_5852_);
lean_dec_ref(v_env_5851_);
v_r_5854_ = lean_box(v_res_5853_);
return v_r_5854_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_5858_; lean_object* v___f_5859_; lean_object* v___x_5860_; 
v___f_5858_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_));
v___f_5859_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_));
v___x_5860_ = l_Lean_registerReservedNamePredicate(v___f_5858_, v___f_5859_);
return v___x_5860_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2____boxed(lean_object* v_a_5861_){
_start:
{
lean_object* v_res_5862_; 
v_res_5862_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_2182100903____hygCtx___hyg_2_();
return v_res_5862_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(lean_object* v_thm_5863_, lean_object* v___y_5864_){
_start:
{
lean_object* v___x_5866_; lean_object* v_env_5867_; lean_object* v_toConstantVal_5868_; lean_object* v_value_5869_; lean_object* v_all_5870_; lean_object* v_type_5877_; uint8_t v___x_5878_; 
v___x_5866_ = lean_st_ref_get(v___y_5864_);
v_env_5867_ = lean_ctor_get(v___x_5866_, 0);
lean_inc_ref_n(v_env_5867_, 2);
lean_dec(v___x_5866_);
v_toConstantVal_5868_ = lean_ctor_get(v_thm_5863_, 0);
v_value_5869_ = lean_ctor_get(v_thm_5863_, 1);
v_all_5870_ = lean_ctor_get(v_thm_5863_, 2);
v_type_5877_ = lean_ctor_get(v_toConstantVal_5868_, 2);
v___x_5878_ = l_Lean_Environment_hasUnsafe(v_env_5867_, v_type_5877_);
if (v___x_5878_ == 0)
{
uint8_t v___x_5879_; 
v___x_5879_ = l_Lean_Environment_hasUnsafe(v_env_5867_, v_value_5869_);
if (v___x_5879_ == 0)
{
lean_object* v___x_5880_; lean_object* v___x_5881_; 
v___x_5880_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5880_, 0, v_thm_5863_);
v___x_5881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5881_, 0, v___x_5880_);
return v___x_5881_;
}
else
{
lean_inc(v_all_5870_);
lean_inc_ref(v_value_5869_);
lean_inc_ref(v_toConstantVal_5868_);
lean_dec_ref(v_thm_5863_);
goto v___jp_5871_;
}
}
else
{
lean_inc(v_all_5870_);
lean_inc_ref(v_value_5869_);
lean_inc_ref(v_toConstantVal_5868_);
lean_dec_ref(v_env_5867_);
lean_dec_ref(v_thm_5863_);
goto v___jp_5871_;
}
v___jp_5871_:
{
lean_object* v___x_5872_; uint8_t v___x_5873_; lean_object* v___x_5874_; lean_object* v___x_5875_; lean_object* v___x_5876_; 
v___x_5872_ = lean_box(0);
v___x_5873_ = 0;
v___x_5874_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_5874_, 0, v_toConstantVal_5868_);
lean_ctor_set(v___x_5874_, 1, v_value_5869_);
lean_ctor_set(v___x_5874_, 2, v___x_5872_);
lean_ctor_set(v___x_5874_, 3, v_all_5870_);
lean_ctor_set_uint8(v___x_5874_, sizeof(void*)*4, v___x_5873_);
v___x_5875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5875_, 0, v___x_5874_);
v___x_5876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5876_, 0, v___x_5875_);
return v___x_5876_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v_thm_5882_, lean_object* v___y_5883_, lean_object* v___y_5884_){
_start:
{
lean_object* v_res_5885_; 
v_res_5885_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(v_thm_5882_, v___y_5883_);
lean_dec(v___y_5883_);
return v_res_5885_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1(lean_object* v_thm_5886_, lean_object* v___y_5887_, lean_object* v___y_5888_, lean_object* v___y_5889_, lean_object* v___y_5890_){
_start:
{
lean_object* v___x_5892_; 
v___x_5892_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(v_thm_5886_, v___y_5890_);
return v___x_5892_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___boxed(lean_object* v_thm_5893_, lean_object* v___y_5894_, lean_object* v___y_5895_, lean_object* v___y_5896_, lean_object* v___y_5897_, lean_object* v___y_5898_){
_start:
{
lean_object* v_res_5899_; 
v_res_5899_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1(v_thm_5893_, v___y_5894_, v___y_5895_, v___y_5896_, v___y_5897_);
lean_dec(v___y_5897_);
lean_dec_ref(v___y_5896_);
lean_dec(v___y_5895_);
lean_dec_ref(v___y_5894_);
return v_res_5899_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(lean_object* v_val_5900_, uint8_t v___x_5901_, lean_object* v___y_5902_, lean_object* v___y_5903_, lean_object* v___y_5904_, lean_object* v___y_5905_){
_start:
{
lean_object* v___x_5907_; lean_object* v_a_5908_; lean_object* v___x_5909_; 
v___x_5907_ = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__1___redArg(v_val_5900_, v___y_5905_);
v_a_5908_ = lean_ctor_get(v___x_5907_, 0);
lean_inc(v_a_5908_);
lean_dec_ref(v___x_5907_);
v___x_5909_ = l_Lean_addDecl(v_a_5908_, v___x_5901_, v___y_5904_, v___y_5905_);
return v___x_5909_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object* v_val_5910_, lean_object* v___x_5911_, lean_object* v___y_5912_, lean_object* v___y_5913_, lean_object* v___y_5914_, lean_object* v___y_5915_, lean_object* v___y_5916_){
_start:
{
uint8_t v___x_4148__boxed_5917_; lean_object* v_res_5918_; 
v___x_4148__boxed_5917_ = lean_unbox(v___x_5911_);
v_res_5918_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(v_val_5910_, v___x_4148__boxed_5917_, v___y_5912_, v___y_5913_, v___y_5914_, v___y_5915_);
lean_dec(v___y_5915_);
lean_dec_ref(v___y_5914_);
lean_dec(v___y_5913_);
lean_dec_ref(v___y_5912_);
return v_res_5918_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(lean_object* v_msg_5919_, lean_object* v_declHint_5920_, lean_object* v___y_5921_){
_start:
{
lean_object* v___x_5923_; lean_object* v___x_5924_; lean_object* v_env_5925_; uint8_t v___x_5926_; 
v___x_5923_ = lean_box(0);
v___x_5924_ = lean_st_ref_get(v___y_5921_);
v_env_5925_ = lean_ctor_get(v___x_5924_, 0);
lean_inc_ref(v_env_5925_);
lean_dec(v___x_5924_);
v___x_5926_ = l_Lean_Name_isAnonymous(v_declHint_5920_);
if (v___x_5926_ == 0)
{
uint8_t v_isExporting_5927_; 
v_isExporting_5927_ = lean_ctor_get_uint8(v_env_5925_, sizeof(void*)*13);
if (v_isExporting_5927_ == 0)
{
lean_object* v___x_5928_; 
lean_dec_ref(v_env_5925_);
lean_dec(v_declHint_5920_);
v___x_5928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5928_, 0, v_msg_5919_);
return v___x_5928_;
}
else
{
lean_object* v___x_5929_; uint8_t v___x_5930_; 
lean_inc_ref(v_env_5925_);
v___x_5929_ = l_Lean_Environment_setExporting(v_env_5925_, v___x_5926_);
v___x_5930_ = l_Lean_Environment_contains(v___x_5929_, v_declHint_5920_, v_isExporting_5927_);
if (v___x_5930_ == 0)
{
lean_object* v___x_5931_; 
lean_dec_ref(v___x_5929_);
lean_dec_ref(v_env_5925_);
lean_dec(v_declHint_5920_);
v___x_5931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5931_, 0, v_msg_5919_);
return v___x_5931_;
}
else
{
lean_object* v___x_5932_; lean_object* v___x_5933_; lean_object* v___x_5934_; lean_object* v___x_5935_; lean_object* v___x_5936_; lean_object* v___x_5937_; lean_object* v___x_5938_; lean_object* v_c_5939_; lean_object* v___x_5940_; 
v___x_5932_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1);
v___x_5933_ = lean_unsigned_to_nat(32u);
v___x_5934_ = lean_mk_empty_array_with_capacity(v___x_5933_);
lean_dec_ref(v___x_5934_);
v___x_5935_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4);
v___x_5936_ = l_Lean_Options_empty;
lean_inc_ref(v___x_5929_);
v___x_5937_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5937_, 0, v___x_5929_);
lean_ctor_set(v___x_5937_, 1, v___x_5932_);
lean_ctor_set(v___x_5937_, 2, v___x_5935_);
lean_ctor_set(v___x_5937_, 3, v___x_5936_);
lean_inc(v_declHint_5920_);
v___x_5938_ = l_Lean_MessageData_ofConstName(v_declHint_5920_, v___x_5926_);
v_c_5939_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_5939_, 0, v___x_5937_);
lean_ctor_set(v_c_5939_, 1, v___x_5938_);
v___x_5940_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_5929_, v_declHint_5920_);
lean_dec_ref(v___x_5929_);
if (!lean_is_scalar(v___x_5940_))
{
lean_object* v_val_5948_; lean_object* v___x_5950_; uint8_t v_isShared_5951_; uint8_t v_isSharedCheck_6001_; 
v_val_5948_ = lean_ctor_get(v___x_5940_, 0);
v_isSharedCheck_6001_ = !lean_is_exclusive(v___x_5940_);
if (v_isSharedCheck_6001_ == 0)
{
v___x_5950_ = v___x_5940_;
v_isShared_5951_ = v_isSharedCheck_6001_;
goto v_resetjp_5949_;
}
else
{
lean_inc(v_val_5948_);
lean_dec(v___x_5940_);
v___x_5950_ = lean_box(0);
v_isShared_5951_ = v_isSharedCheck_6001_;
goto v_resetjp_5949_;
}
v_resetjp_5949_:
{
lean_object* v___x_5952_; lean_object* v_modules_5953_; lean_object* v_moduleNames_5954_; lean_object* v_mod_5955_; uint8_t v___x_5970_; 
v___x_5952_ = l_Lean_Environment_header(v_env_5925_);
lean_dec_ref(v_env_5925_);
v_modules_5953_ = lean_ctor_get(v___x_5952_, 3);
lean_inc_ref(v_modules_5953_);
v_moduleNames_5954_ = lean_ctor_get(v___x_5952_, 4);
lean_inc_ref(v_moduleNames_5954_);
lean_dec_ref(v___x_5952_);
v_mod_5955_ = lean_array_get(v___x_5923_, v_moduleNames_5954_, v_val_5948_);
lean_dec_ref(v_moduleNames_5954_);
v___x_5970_ = l_Lean_isPrivateName(v_declHint_5920_);
lean_dec(v_declHint_5920_);
if (v___x_5970_ == 0)
{
lean_object* v___x_5971_; uint8_t v___x_5972_; 
v___x_5971_ = lean_array_get_size(v_modules_5953_);
v___x_5972_ = lean_nat_dec_lt(v_val_5948_, v___x_5971_);
if (v___x_5972_ == 0)
{
lean_dec_ref(v_modules_5953_);
lean_dec(v_val_5948_);
goto v___jp_5956_;
}
else
{
lean_object* v___x_5973_; lean_object* v_toImport_5974_; uint8_t v_isExported_5975_; 
v___x_5973_ = lean_array_fget(v_modules_5953_, v_val_5948_);
lean_dec(v_val_5948_);
lean_dec_ref(v_modules_5953_);
v_toImport_5974_ = lean_ctor_get(v___x_5973_, 0);
lean_inc_ref(v_toImport_5974_);
lean_dec(v___x_5973_);
v_isExported_5975_ = lean_ctor_get_uint8(v_toImport_5974_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_5974_);
if (v_isExported_5975_ == 0)
{
goto v___jp_5956_;
}
else
{
lean_object* v___x_5976_; lean_object* v___x_5977_; lean_object* v___x_5978_; lean_object* v___x_5979_; lean_object* v___x_5980_; lean_object* v___x_5981_; lean_object* v___x_5982_; lean_object* v___x_5983_; lean_object* v___x_5984_; lean_object* v___x_5985_; lean_object* v___x_5986_; lean_object* v___x_5987_; lean_object* v___x_5988_; lean_object* v___x_5989_; 
lean_del_object(v___x_5950_);
v___x_5976_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__16);
v___x_5977_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5977_, 0, v___x_5976_);
lean_ctor_set(v___x_5977_, 1, v_c_5939_);
v___x_5978_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__18);
v___x_5979_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5979_, 0, v___x_5977_);
lean_ctor_set(v___x_5979_, 1, v___x_5978_);
v___x_5980_ = l_Lean_MessageData_ofName(v_mod_5955_);
lean_inc_ref(v___x_5980_);
v___x_5981_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5981_, 0, v___x_5979_);
lean_ctor_set(v___x_5981_, 1, v___x_5980_);
v___x_5982_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__20);
v___x_5983_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5983_, 0, v___x_5981_);
lean_ctor_set(v___x_5983_, 1, v___x_5982_);
v___x_5984_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5984_, 0, v___x_5983_);
lean_ctor_set(v___x_5984_, 1, v___x_5980_);
v___x_5985_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__22);
v___x_5986_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5986_, 0, v___x_5984_);
lean_ctor_set(v___x_5986_, 1, v___x_5985_);
v___x_5987_ = l_Lean_MessageData_note(v___x_5986_);
v___x_5988_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5988_, 0, v_msg_5919_);
lean_ctor_set(v___x_5988_, 1, v___x_5987_);
v___x_5989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5989_, 0, v___x_5988_);
return v___x_5989_;
}
}
}
else
{
lean_object* v___x_5990_; lean_object* v___x_5991_; lean_object* v___x_5992_; lean_object* v___x_5993_; lean_object* v___x_5994_; lean_object* v___x_5995_; lean_object* v___x_5996_; lean_object* v___x_5997_; lean_object* v___x_5998_; lean_object* v___x_5999_; lean_object* v___x_6000_; 
lean_dec_ref(v_modules_5953_);
lean_del_object(v___x_5950_);
lean_dec(v_val_5948_);
v___x_5990_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_5991_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5991_, 0, v___x_5990_);
lean_ctor_set(v___x_5991_, 1, v_c_5939_);
v___x_5992_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__24);
v___x_5993_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5993_, 0, v___x_5991_);
lean_ctor_set(v___x_5993_, 1, v___x_5992_);
v___x_5994_ = l_Lean_MessageData_ofName(v_mod_5955_);
v___x_5995_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5995_, 0, v___x_5993_);
lean_ctor_set(v___x_5995_, 1, v___x_5994_);
v___x_5996_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__26);
v___x_5997_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5997_, 0, v___x_5995_);
lean_ctor_set(v___x_5997_, 1, v___x_5996_);
v___x_5998_ = l_Lean_MessageData_note(v___x_5997_);
v___x_5999_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5999_, 0, v_msg_5919_);
lean_ctor_set(v___x_5999_, 1, v___x_5998_);
v___x_6000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6000_, 0, v___x_5999_);
return v___x_6000_;
}
v___jp_5956_:
{
lean_object* v___x_5957_; lean_object* v___x_5958_; lean_object* v___x_5959_; lean_object* v___x_5960_; lean_object* v___x_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; lean_object* v___x_5966_; lean_object* v___x_5968_; 
v___x_5957_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__10);
v___x_5958_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5958_, 0, v___x_5957_);
lean_ctor_set(v___x_5958_, 1, v_c_5939_);
v___x_5959_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__12);
v___x_5960_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5960_, 0, v___x_5958_);
lean_ctor_set(v___x_5960_, 1, v___x_5959_);
v___x_5961_ = l_Lean_MessageData_ofName(v_mod_5955_);
v___x_5962_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5962_, 0, v___x_5960_);
lean_ctor_set(v___x_5962_, 1, v___x_5961_);
v___x_5963_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__14);
v___x_5964_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5964_, 0, v___x_5962_);
lean_ctor_set(v___x_5964_, 1, v___x_5963_);
v___x_5965_ = l_Lean_MessageData_note(v___x_5964_);
v___x_5966_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5966_, 0, v_msg_5919_);
lean_ctor_set(v___x_5966_, 1, v___x_5965_);
if (v_isShared_5951_ == 0)
{
lean_ctor_set_tag(v___x_5950_, 0);
lean_ctor_set(v___x_5950_, 0, v___x_5966_);
v___x_5968_ = v___x_5950_;
goto v_reusejp_5967_;
}
else
{
lean_object* v_reuseFailAlloc_5969_; 
v_reuseFailAlloc_5969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5969_, 0, v___x_5966_);
v___x_5968_ = v_reuseFailAlloc_5969_;
goto v_reusejp_5967_;
}
v_reusejp_5967_:
{
return v___x_5968_;
}
}
}
}
else
{
lean_object* v___x_5941_; lean_object* v___x_5942_; lean_object* v___x_5943_; lean_object* v___x_5944_; lean_object* v___x_5945_; lean_object* v___x_5946_; lean_object* v___x_5947_; 
lean_dec_ref(v_env_5925_);
lean_dec(v_declHint_5920_);
v___x_5941_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__6);
v___x_5942_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5942_, 0, v___x_5941_);
lean_ctor_set(v___x_5942_, 1, v_c_5939_);
v___x_5943_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__8);
v___x_5944_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5944_, 0, v___x_5942_);
lean_ctor_set(v___x_5944_, 1, v___x_5943_);
v___x_5945_ = l_Lean_MessageData_note(v___x_5944_);
v___x_5946_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5946_, 0, v_msg_5919_);
lean_ctor_set(v___x_5946_, 1, v___x_5945_);
v___x_5947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5947_, 0, v___x_5946_);
return v___x_5947_;
}
}
}
}
else
{
lean_object* v___x_6002_; 
lean_dec_ref(v_env_5925_);
lean_dec(v_declHint_5920_);
v___x_6002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6002_, 0, v_msg_5919_);
return v___x_6002_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_msg_6003_, lean_object* v_declHint_6004_, lean_object* v___y_6005_, lean_object* v___y_6006_){
_start:
{
lean_object* v_res_6007_; 
v_res_6007_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(v_msg_6003_, v_declHint_6004_, v___y_6005_);
lean_dec(v___y_6005_);
return v_res_6007_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object* v_msg_6008_, lean_object* v_declHint_6009_, lean_object* v___y_6010_, lean_object* v___y_6011_){
_start:
{
lean_object* v___x_6013_; lean_object* v_a_6014_; lean_object* v___x_6016_; uint8_t v_isShared_6017_; uint8_t v_isSharedCheck_6023_; 
v___x_6013_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(v_msg_6008_, v_declHint_6009_, v___y_6011_);
v_a_6014_ = lean_ctor_get(v___x_6013_, 0);
v_isSharedCheck_6023_ = !lean_is_exclusive(v___x_6013_);
if (v_isSharedCheck_6023_ == 0)
{
v___x_6016_ = v___x_6013_;
v_isShared_6017_ = v_isSharedCheck_6023_;
goto v_resetjp_6015_;
}
else
{
lean_inc(v_a_6014_);
lean_dec(v___x_6013_);
v___x_6016_ = lean_box(0);
v_isShared_6017_ = v_isSharedCheck_6023_;
goto v_resetjp_6015_;
}
v_resetjp_6015_:
{
lean_object* v___x_6018_; lean_object* v___x_6019_; lean_object* v___x_6021_; 
v___x_6018_ = l_Lean_unknownIdentifierMessageTag;
v___x_6019_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6019_, 0, v___x_6018_);
lean_ctor_set(v___x_6019_, 1, v_a_6014_);
if (v_isShared_6017_ == 0)
{
lean_ctor_set(v___x_6016_, 0, v___x_6019_);
v___x_6021_ = v___x_6016_;
goto v_reusejp_6020_;
}
else
{
lean_object* v_reuseFailAlloc_6022_; 
v_reuseFailAlloc_6022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6022_, 0, v___x_6019_);
v___x_6021_ = v_reuseFailAlloc_6022_;
goto v_reusejp_6020_;
}
v_reusejp_6020_:
{
return v___x_6021_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_6024_, lean_object* v_declHint_6025_, lean_object* v___y_6026_, lean_object* v___y_6027_, lean_object* v___y_6028_){
_start:
{
lean_object* v_res_6029_; 
v_res_6029_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_6024_, v_declHint_6025_, v___y_6026_, v___y_6027_);
lean_dec(v___y_6027_);
lean_dec_ref(v___y_6026_);
return v_res_6029_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9(lean_object* v_msgData_6030_, lean_object* v___y_6031_, lean_object* v___y_6032_){
_start:
{
lean_object* v___x_6034_; lean_object* v_toCold_6035_; lean_object* v_env_6036_; lean_object* v_options_6037_; uint8_t v___x_6038_; lean_object* v_env_6039_; lean_object* v___x_6040_; lean_object* v___x_6041_; lean_object* v___x_6042_; lean_object* v___x_6043_; lean_object* v___x_6044_; lean_object* v___x_6045_; lean_object* v___x_6046_; 
v___x_6034_ = lean_st_ref_get(v___y_6032_);
v_toCold_6035_ = lean_ctor_get(v___y_6031_, 0);
v_env_6036_ = lean_ctor_get(v___x_6034_, 0);
lean_inc_ref(v_env_6036_);
lean_dec(v___x_6034_);
v_options_6037_ = lean_ctor_get(v_toCold_6035_, 2);
v___x_6038_ = 0;
v_env_6039_ = l_Lean_Environment_setRecordingDeps(v_env_6036_, v___x_6038_);
v___x_6040_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__1);
v___x_6041_ = lean_unsigned_to_nat(32u);
v___x_6042_ = lean_mk_empty_array_with_capacity(v___x_6041_);
lean_dec_ref(v___x_6042_);
v___x_6043_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__4);
lean_inc_ref(v_options_6037_);
v___x_6044_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6044_, 0, v_env_6039_);
lean_ctor_set(v___x_6044_, 1, v___x_6040_);
lean_ctor_set(v___x_6044_, 2, v___x_6043_);
lean_ctor_set(v___x_6044_, 3, v_options_6037_);
v___x_6045_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_6045_, 0, v___x_6044_);
lean_ctor_set(v___x_6045_, 1, v_msgData_6030_);
v___x_6046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6046_, 0, v___x_6045_);
return v___x_6046_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9___boxed(lean_object* v_msgData_6047_, lean_object* v___y_6048_, lean_object* v___y_6049_, lean_object* v___y_6050_){
_start:
{
lean_object* v_res_6051_; 
v_res_6051_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9(v_msgData_6047_, v___y_6048_, v___y_6049_);
lean_dec(v___y_6049_);
lean_dec_ref(v___y_6048_);
return v_res_6051_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(lean_object* v_msg_6052_, lean_object* v___y_6053_, lean_object* v___y_6054_){
_start:
{
lean_object* v_ref_6056_; lean_object* v___x_6057_; lean_object* v_a_6058_; lean_object* v___x_6060_; uint8_t v_isShared_6061_; uint8_t v_isSharedCheck_6066_; 
v_ref_6056_ = lean_ctor_get(v___y_6053_, 2);
v___x_6057_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8_spec__9(v_msg_6052_, v___y_6053_, v___y_6054_);
v_a_6058_ = lean_ctor_get(v___x_6057_, 0);
v_isSharedCheck_6066_ = !lean_is_exclusive(v___x_6057_);
if (v_isSharedCheck_6066_ == 0)
{
v___x_6060_ = v___x_6057_;
v_isShared_6061_ = v_isSharedCheck_6066_;
goto v_resetjp_6059_;
}
else
{
lean_inc(v_a_6058_);
lean_dec(v___x_6057_);
v___x_6060_ = lean_box(0);
v_isShared_6061_ = v_isSharedCheck_6066_;
goto v_resetjp_6059_;
}
v_resetjp_6059_:
{
lean_object* v___x_6062_; lean_object* v___x_6064_; 
lean_inc(v_ref_6056_);
v___x_6062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6062_, 0, v_ref_6056_);
lean_ctor_set(v___x_6062_, 1, v_a_6058_);
if (v_isShared_6061_ == 0)
{
lean_ctor_set_tag(v___x_6060_, 1);
lean_ctor_set(v___x_6060_, 0, v___x_6062_);
v___x_6064_ = v___x_6060_;
goto v_reusejp_6063_;
}
else
{
lean_object* v_reuseFailAlloc_6065_; 
v_reuseFailAlloc_6065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6065_, 0, v___x_6062_);
v___x_6064_ = v_reuseFailAlloc_6065_;
goto v_reusejp_6063_;
}
v_reusejp_6063_:
{
return v___x_6064_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg___boxed(lean_object* v_msg_6067_, lean_object* v___y_6068_, lean_object* v___y_6069_, lean_object* v___y_6070_){
_start:
{
lean_object* v_res_6071_; 
v_res_6071_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(v_msg_6067_, v___y_6068_, v___y_6069_);
lean_dec(v___y_6069_);
lean_dec_ref(v___y_6068_);
return v_res_6071_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(lean_object* v_ref_6072_, lean_object* v_msg_6073_, lean_object* v___y_6074_, lean_object* v___y_6075_){
_start:
{
lean_object* v_toCold_6077_; lean_object* v_currRecDepth_6078_; lean_object* v_ref_6079_; uint16_t v_optionFlags_6080_; uint8_t v_suppressElabErrors_6081_; uint8_t v_checkDeprecated_6082_; uint8_t v_isRecordingDeps_6083_; lean_object* v_ref_6084_; lean_object* v___x_6085_; lean_object* v___x_6086_; 
v_toCold_6077_ = lean_ctor_get(v___y_6074_, 0);
v_currRecDepth_6078_ = lean_ctor_get(v___y_6074_, 1);
v_ref_6079_ = lean_ctor_get(v___y_6074_, 2);
v_optionFlags_6080_ = lean_ctor_get_uint16(v___y_6074_, sizeof(void*)*3);
v_suppressElabErrors_6081_ = lean_ctor_get_uint8(v___y_6074_, sizeof(void*)*3 + 2);
v_checkDeprecated_6082_ = lean_ctor_get_uint8(v___y_6074_, sizeof(void*)*3 + 3);
v_isRecordingDeps_6083_ = lean_ctor_get_uint8(v___y_6074_, sizeof(void*)*3 + 4);
v_ref_6084_ = l_Lean_replaceRef(v_ref_6072_, v_ref_6079_);
lean_inc(v_currRecDepth_6078_);
lean_inc_ref(v_toCold_6077_);
v___x_6085_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_6085_, 0, v_toCold_6077_);
lean_ctor_set(v___x_6085_, 1, v_currRecDepth_6078_);
lean_ctor_set(v___x_6085_, 2, v_ref_6084_);
lean_ctor_set_uint16(v___x_6085_, sizeof(void*)*3, v_optionFlags_6080_);
lean_ctor_set_uint8(v___x_6085_, sizeof(void*)*3 + 2, v_suppressElabErrors_6081_);
lean_ctor_set_uint8(v___x_6085_, sizeof(void*)*3 + 3, v_checkDeprecated_6082_);
lean_ctor_set_uint8(v___x_6085_, sizeof(void*)*3 + 4, v_isRecordingDeps_6083_);
v___x_6086_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(v_msg_6073_, v___x_6085_, v___y_6075_);
lean_dec_ref_known(v___x_6085_, 3);
return v___x_6086_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg___boxed(lean_object* v_ref_6087_, lean_object* v_msg_6088_, lean_object* v___y_6089_, lean_object* v___y_6090_, lean_object* v___y_6091_){
_start:
{
lean_object* v_res_6092_; 
v_res_6092_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(v_ref_6087_, v_msg_6088_, v___y_6089_, v___y_6090_);
lean_dec(v___y_6090_);
lean_dec_ref(v___y_6089_);
lean_dec(v_ref_6087_);
return v_res_6092_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_ref_6093_, lean_object* v_msg_6094_, lean_object* v_declHint_6095_, lean_object* v___y_6096_, lean_object* v___y_6097_){
_start:
{
lean_object* v___x_6099_; lean_object* v_a_6100_; lean_object* v___x_6101_; 
v___x_6099_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_6094_, v_declHint_6095_, v___y_6096_, v___y_6097_);
v_a_6100_ = lean_ctor_get(v___x_6099_, 0);
lean_inc(v_a_6100_);
lean_dec_ref(v___x_6099_);
v___x_6101_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(v_ref_6093_, v_a_6100_, v___y_6096_, v___y_6097_);
return v___x_6101_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_ref_6102_, lean_object* v_msg_6103_, lean_object* v_declHint_6104_, lean_object* v___y_6105_, lean_object* v___y_6106_, lean_object* v___y_6107_){
_start:
{
lean_object* v_res_6108_; 
v_res_6108_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_ref_6102_, v_msg_6103_, v_declHint_6104_, v___y_6105_, v___y_6106_);
lean_dec(v___y_6106_);
lean_dec_ref(v___y_6105_);
lean_dec(v_ref_6102_);
return v_res_6108_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_ref_6109_, lean_object* v_constName_6110_, lean_object* v___y_6111_, lean_object* v___y_6112_){
_start:
{
lean_object* v___x_6114_; uint8_t v___x_6115_; lean_object* v___x_6116_; lean_object* v___x_6117_; lean_object* v___x_6118_; lean_object* v___x_6119_; lean_object* v___x_6120_; 
v___x_6114_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9___redArg___closed__1);
v___x_6115_ = 0;
lean_inc(v_constName_6110_);
v___x_6116_ = l_Lean_MessageData_ofConstName(v_constName_6110_, v___x_6115_);
v___x_6117_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6117_, 0, v___x_6114_);
lean_ctor_set(v___x_6117_, 1, v___x_6116_);
v___x_6118_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3, &l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3_once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_mkInjectiveTheorem___lam__3___closed__3);
v___x_6119_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6119_, 0, v___x_6117_);
lean_ctor_set(v___x_6119_, 1, v___x_6118_);
v___x_6120_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_ref_6109_, v___x_6119_, v_constName_6110_, v___y_6111_, v___y_6112_);
return v___x_6120_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object* v_ref_6121_, lean_object* v_constName_6122_, lean_object* v___y_6123_, lean_object* v___y_6124_, lean_object* v___y_6125_){
_start:
{
lean_object* v_res_6126_; 
v_res_6126_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(v_ref_6121_, v_constName_6122_, v___y_6123_, v___y_6124_);
lean_dec(v___y_6124_);
lean_dec_ref(v___y_6123_);
lean_dec(v_ref_6121_);
return v_res_6126_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(lean_object* v_constName_6127_, lean_object* v___y_6128_, lean_object* v___y_6129_){
_start:
{
lean_object* v_ref_6131_; lean_object* v___x_6132_; 
v_ref_6131_ = lean_ctor_get(v___y_6128_, 2);
v___x_6132_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(v_ref_6131_, v_constName_6127_, v___y_6128_, v___y_6129_);
return v___x_6132_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_constName_6133_, lean_object* v___y_6134_, lean_object* v___y_6135_, lean_object* v___y_6136_){
_start:
{
lean_object* v_res_6137_; 
v_res_6137_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_constName_6133_, v___y_6134_, v___y_6135_);
lean_dec(v___y_6135_);
lean_dec_ref(v___y_6134_);
return v_res_6137_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_constName_6138_, lean_object* v___y_6139_, lean_object* v___y_6140_){
_start:
{
lean_object* v___x_6142_; lean_object* v_env_6143_; uint8_t v___x_6144_; lean_object* v___x_6145_; 
v___x_6142_ = lean_st_ref_get(v___y_6140_);
v_env_6143_ = lean_ctor_get(v___x_6142_, 0);
lean_inc_ref(v_env_6143_);
lean_dec(v___x_6142_);
v___x_6144_ = 0;
v___x_6145_ = l_Lean_Environment_find_x3f(v_env_6143_, v_constName_6138_, v___x_6144_);
lean_dec_ref(v_env_6143_);
if (!lean_is_scalar(v___x_6145_))
{
lean_object* v_val_6147_; lean_object* v___x_6149_; uint8_t v_isShared_6150_; uint8_t v_isSharedCheck_6154_; 
lean_dec(v_constName_6138_);
v_val_6147_ = lean_ctor_get(v___x_6145_, 0);
v_isSharedCheck_6154_ = !lean_is_exclusive(v___x_6145_);
if (v_isSharedCheck_6154_ == 0)
{
v___x_6149_ = v___x_6145_;
v_isShared_6150_ = v_isSharedCheck_6154_;
goto v_resetjp_6148_;
}
else
{
lean_inc(v_val_6147_);
lean_dec(v___x_6145_);
v___x_6149_ = lean_box(0);
v_isShared_6150_ = v_isSharedCheck_6154_;
goto v_resetjp_6148_;
}
v_resetjp_6148_:
{
lean_object* v___x_6152_; 
if (v_isShared_6150_ == 0)
{
lean_ctor_set_tag(v___x_6149_, 0);
v___x_6152_ = v___x_6149_;
goto v_reusejp_6151_;
}
else
{
lean_object* v_reuseFailAlloc_6153_; 
v_reuseFailAlloc_6153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6153_, 0, v_val_6147_);
v___x_6152_ = v_reuseFailAlloc_6153_;
goto v_reusejp_6151_;
}
v_reusejp_6151_:
{
return v___x_6152_;
}
}
}
else
{
lean_object* v___x_6146_; 
v___x_6146_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_constName_6138_, v___y_6139_, v___y_6140_);
return v___x_6146_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_constName_6155_, lean_object* v___y_6156_, lean_object* v___y_6157_, lean_object* v___y_6158_){
_start:
{
lean_object* v_res_6159_; 
v_res_6159_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0(v_constName_6155_, v___y_6156_, v___y_6157_);
lean_dec(v___y_6157_);
lean_dec_ref(v___y_6156_);
return v_res_6159_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0(lean_object* v_declName_6160_, lean_object* v___y_6161_, lean_object* v___y_6162_){
_start:
{
lean_object* v___x_6164_; 
v___x_6164_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0(v_declName_6160_, v___y_6161_, v___y_6162_);
if (lean_ptr_tag(v___x_6164_) == 0)
{
lean_object* v_a_6165_; lean_object* v___x_6167_; uint8_t v_isShared_6168_; uint8_t v_isSharedCheck_6180_; 
v_a_6165_ = lean_ctor_get(v___x_6164_, 0);
v_isSharedCheck_6180_ = !lean_is_exclusive(v___x_6164_);
if (v_isSharedCheck_6180_ == 0)
{
v___x_6167_ = v___x_6164_;
v_isShared_6168_ = v_isSharedCheck_6180_;
goto v_resetjp_6166_;
}
else
{
lean_inc(v_a_6165_);
lean_dec(v___x_6164_);
v___x_6167_ = lean_box(0);
v_isShared_6168_ = v_isSharedCheck_6180_;
goto v_resetjp_6166_;
}
v_resetjp_6166_:
{
if (lean_obj_tag(v_a_6165_) == 5)
{
lean_object* v_val_6169_; uint8_t v_hasLargeElim_6170_; lean_object* v___x_6171_; lean_object* v___x_6173_; 
v_val_6169_ = lean_ctor_get(v_a_6165_, 0);
lean_inc_ref(v_val_6169_);
lean_dec_ref_known(v_a_6165_, 1);
v_hasLargeElim_6170_ = lean_ctor_get_uint8(v_val_6169_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_6169_);
v___x_6171_ = lean_box(v_hasLargeElim_6170_);
if (v_isShared_6168_ == 0)
{
lean_ctor_set(v___x_6167_, 0, v___x_6171_);
v___x_6173_ = v___x_6167_;
goto v_reusejp_6172_;
}
else
{
lean_object* v_reuseFailAlloc_6174_; 
v_reuseFailAlloc_6174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6174_, 0, v___x_6171_);
v___x_6173_ = v_reuseFailAlloc_6174_;
goto v_reusejp_6172_;
}
v_reusejp_6172_:
{
return v___x_6173_;
}
}
else
{
uint8_t v___x_6175_; lean_object* v___x_6176_; lean_object* v___x_6178_; 
lean_dec(v_a_6165_);
v___x_6175_ = 0;
v___x_6176_ = lean_box(v___x_6175_);
if (v_isShared_6168_ == 0)
{
lean_ctor_set(v___x_6167_, 0, v___x_6176_);
v___x_6178_ = v___x_6167_;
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
}
}
else
{
lean_object* v_a_6181_; lean_object* v___x_6183_; uint8_t v_isShared_6184_; uint8_t v_isSharedCheck_6188_; 
v_a_6181_ = lean_ctor_get(v___x_6164_, 0);
v_isSharedCheck_6188_ = !lean_is_exclusive(v___x_6164_);
if (v_isSharedCheck_6188_ == 0)
{
v___x_6183_ = v___x_6164_;
v_isShared_6184_ = v_isSharedCheck_6188_;
goto v_resetjp_6182_;
}
else
{
lean_inc(v_a_6181_);
lean_dec(v___x_6164_);
v___x_6183_ = lean_box(0);
v_isShared_6184_ = v_isSharedCheck_6188_;
goto v_resetjp_6182_;
}
v_resetjp_6182_:
{
lean_object* v___x_6186_; 
if (v_isShared_6184_ == 0)
{
v___x_6186_ = v___x_6183_;
goto v_reusejp_6185_;
}
else
{
lean_object* v_reuseFailAlloc_6187_; 
v_reuseFailAlloc_6187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6187_, 0, v_a_6181_);
v___x_6186_ = v_reuseFailAlloc_6187_;
goto v_reusejp_6185_;
}
v_reusejp_6185_:
{
return v___x_6186_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0___boxed(lean_object* v_declName_6189_, lean_object* v___y_6190_, lean_object* v___y_6191_, lean_object* v___y_6192_){
_start:
{
lean_object* v_res_6193_; 
v_res_6193_ = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0(v_declName_6189_, v___y_6190_, v___y_6191_);
lean_dec(v___y_6191_);
lean_dec_ref(v___y_6190_);
return v_res_6193_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6196_; lean_object* v___x_6197_; lean_object* v___x_6198_; 
v___x_6196_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_6197_ = lean_unsigned_to_nat(0u);
v___x_6198_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_6198_, 0, v___x_6197_);
lean_ctor_set(v___x_6198_, 1, v___x_6197_);
lean_ctor_set(v___x_6198_, 2, v___x_6197_);
lean_ctor_set(v___x_6198_, 3, v___x_6197_);
lean_ctor_set(v___x_6198_, 4, v___x_6196_);
lean_ctor_set(v___x_6198_, 5, v___x_6196_);
lean_ctor_set(v___x_6198_, 6, v___x_6196_);
lean_ctor_set(v___x_6198_, 7, v___x_6196_);
lean_ctor_set(v___x_6198_, 8, v___x_6196_);
lean_ctor_set(v___x_6198_, 9, v___x_6196_);
lean_ctor_set(v___x_6198_, 10, v___x_6196_);
return v___x_6198_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6199_; lean_object* v___x_6200_; 
v___x_6199_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_6200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6200_, 0, v___x_6199_);
lean_ctor_set(v___x_6200_, 1, v___x_6199_);
return v___x_6200_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6201_; lean_object* v___x_6202_; lean_object* v___x_6203_; 
v___x_6201_ = lean_unsigned_to_nat(0u);
v___x_6202_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_6203_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6203_, 0, v___x_6202_);
lean_ctor_set(v___x_6203_, 1, v___x_6202_);
lean_ctor_set(v___x_6203_, 2, v___x_6201_);
return v___x_6203_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6204_; lean_object* v___x_6205_; lean_object* v___x_6206_; lean_object* v___x_6207_; lean_object* v___x_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; 
v___x_6204_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__5);
v___x_6205_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__6);
v___x_6206_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_6207_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_6208_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_6209_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Meta_mkInjectiveTheorems_spec__3___redArg___closed__2);
v___x_6210_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_6210_, 0, v___x_6209_);
lean_ctor_set(v___x_6210_, 1, v___x_6208_);
lean_ctor_set(v___x_6210_, 2, v___x_6207_);
lean_ctor_set(v___x_6210_, 3, v___x_6208_);
lean_ctor_set(v___x_6210_, 4, v___x_6208_);
lean_ctor_set(v___x_6210_, 5, v___x_6208_);
lean_ctor_set(v___x_6210_, 6, v___x_6206_);
lean_ctor_set(v___x_6210_, 7, v___x_6205_);
lean_ctor_set(v___x_6210_, 8, v___x_6204_);
return v___x_6210_;
}
}
static lean_object* _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6211_; lean_object* v___x_6212_; 
v___x_6211_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__0, &l_Lean_Meta_mkInjectiveTheorems___closed__0_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__0);
v___x_6212_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_6212_, 0, v___x_6211_);
lean_ctor_set(v___x_6212_, 1, v___x_6211_);
lean_ctor_set(v___x_6212_, 2, v___x_6211_);
lean_ctor_set(v___x_6212_, 3, v___x_6211_);
lean_ctor_set(v___x_6212_, 4, v___x_6211_);
return v___x_6212_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(lean_object* v___x_6213_, lean_object* v_name_6214_, lean_object* v___y_6215_, lean_object* v___y_6216_){
_start:
{
if (lean_obj_tag(v_name_6214_) == 1)
{
lean_object* v_pre_6226_; lean_object* v_str_6227_; lean_object* v___x_6228_; uint8_t v___x_6229_; 
v_pre_6226_ = lean_ctor_get(v_name_6214_, 0);
lean_inc(v_pre_6226_);
v_str_6227_ = lean_ctor_get(v_name_6214_, 1);
v___x_6228_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_hinjSuffix___closed__0));
v___x_6229_ = lean_string_dec_eq(v_str_6227_, v___x_6228_);
if (v___x_6229_ == 0)
{
lean_dec(v_pre_6226_);
lean_dec_ref_known(v_name_6214_, 2);
lean_dec(v___x_6213_);
goto v___jp_6222_;
}
else
{
lean_object* v___x_6230_; lean_object* v_env_6231_; uint8_t v___x_6232_; lean_object* v___x_6233_; 
v___x_6230_ = lean_st_ref_get(v___y_6216_);
v_env_6231_ = lean_ctor_get(v___x_6230_, 0);
lean_inc_ref(v_env_6231_);
lean_dec(v___x_6230_);
v___x_6232_ = 0;
v___x_6233_ = l_Lean_Environment_find_x3f(v_env_6231_, v_pre_6226_, v___x_6232_);
lean_dec_ref(v_env_6231_);
if (lean_obj_tag(v___x_6233_) == 1)
{
lean_object* v_val_6234_; 
v_val_6234_ = lean_ctor_get(v___x_6233_, 0);
lean_inc(v_val_6234_);
lean_dec_ref_known(v___x_6233_, 1);
if (lean_obj_tag(v_val_6234_) == 6)
{
lean_object* v_val_6235_; lean_object* v_induct_6236_; lean_object* v___x_6237_; 
v_val_6235_ = lean_ctor_get(v_val_6234_, 0);
lean_inc_ref(v_val_6235_);
lean_dec_ref_known(v_val_6234_, 1);
v_induct_6236_ = lean_ctor_get(v_val_6235_, 1);
lean_inc(v_induct_6236_);
v___x_6237_ = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0(v_induct_6236_, v___y_6215_, v___y_6216_);
if (lean_ptr_tag(v___x_6237_) == 0)
{
lean_object* v_a_6238_; uint8_t v___x_6239_; 
v_a_6238_ = lean_ctor_get(v___x_6237_, 0);
v___x_6239_ = lean_unbox(v_a_6238_);
if (v___x_6239_ == 0)
{
lean_dec_ref(v_val_6235_);
lean_dec_ref_known(v_name_6214_, 2);
lean_dec(v_pre_6226_);
lean_dec(v___x_6213_);
return v___x_6237_;
}
else
{
lean_object* v___x_6241_; uint8_t v_isShared_6242_; uint8_t v_isSharedCheck_6300_; 
lean_inc(v_a_6238_);
v_isSharedCheck_6300_ = !lean_is_exclusive(v___x_6237_);
if (v_isSharedCheck_6300_ == 0)
{
lean_object* v_unused_6301_; 
v_unused_6301_ = lean_ctor_get(v___x_6237_, 0);
lean_dec(v_unused_6301_);
v___x_6241_ = v___x_6237_;
v_isShared_6242_ = v_isSharedCheck_6300_;
goto v_resetjp_6240_;
}
else
{
lean_dec(v___x_6237_);
v___x_6241_ = lean_box(0);
v_isShared_6242_ = v_isSharedCheck_6300_;
goto v_resetjp_6240_;
}
v_resetjp_6240_:
{
uint8_t v___x_6243_; uint8_t v___x_6244_; uint8_t v___x_6245_; lean_object* v___x_6246_; uint8_t v___x_6247_; uint8_t v___x_6248_; uint8_t v___x_6249_; uint8_t v___x_6250_; uint8_t v___x_6251_; uint8_t v___x_6252_; uint8_t v___x_6253_; uint8_t v___x_6254_; uint8_t v___x_6255_; uint8_t v___x_6256_; uint8_t v___x_6257_; uint64_t v___x_6258_; lean_object* v___x_6259_; lean_object* v___x_6260_; lean_object* v___x_6261_; lean_object* v___x_6262_; lean_object* v___x_6263_; lean_object* v___x_6264_; lean_object* v___x_6265_; lean_object* v___x_6266_; lean_object* v___x_6267_; lean_object* v___x_6268_; lean_object* v___x_6269_; lean_object* v___x_6270_; uint8_t v_a_6272_; lean_object* v___x_6278_; 
v___x_6243_ = 1;
v___x_6244_ = 0;
v___x_6245_ = 2;
v___x_6246_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_6246_, 0, v___x_6232_);
lean_ctor_set_uint8(v___x_6246_, 1, v___x_6232_);
lean_ctor_set_uint8(v___x_6246_, 2, v___x_6232_);
lean_ctor_set_uint8(v___x_6246_, 3, v___x_6232_);
lean_ctor_set_uint8(v___x_6246_, 4, v___x_6232_);
v___x_6247_ = lean_unbox(v_a_6238_);
lean_ctor_set_uint8(v___x_6246_, 5, v___x_6247_);
v___x_6248_ = lean_unbox(v_a_6238_);
lean_ctor_set_uint8(v___x_6246_, 6, v___x_6248_);
lean_ctor_set_uint8(v___x_6246_, 7, v___x_6232_);
v___x_6249_ = lean_unbox(v_a_6238_);
lean_ctor_set_uint8(v___x_6246_, 8, v___x_6249_);
lean_ctor_set_uint8(v___x_6246_, 9, v___x_6243_);
lean_ctor_set_uint8(v___x_6246_, 10, v___x_6244_);
v___x_6250_ = lean_unbox(v_a_6238_);
lean_ctor_set_uint8(v___x_6246_, 11, v___x_6250_);
v___x_6251_ = lean_unbox(v_a_6238_);
lean_ctor_set_uint8(v___x_6246_, 12, v___x_6251_);
v___x_6252_ = lean_unbox(v_a_6238_);
lean_ctor_set_uint8(v___x_6246_, 13, v___x_6252_);
lean_ctor_set_uint8(v___x_6246_, 14, v___x_6245_);
v___x_6253_ = lean_unbox(v_a_6238_);
lean_ctor_set_uint8(v___x_6246_, 15, v___x_6253_);
v___x_6254_ = lean_unbox(v_a_6238_);
lean_ctor_set_uint8(v___x_6246_, 16, v___x_6254_);
v___x_6255_ = lean_unbox(v_a_6238_);
lean_ctor_set_uint8(v___x_6246_, 17, v___x_6255_);
v___x_6256_ = lean_unbox(v_a_6238_);
lean_ctor_set_uint8(v___x_6246_, 18, v___x_6256_);
lean_ctor_set_uint8(v___x_6246_, 19, v___x_6232_);
v___x_6257_ = lean_unbox(v_a_6238_);
lean_dec(v_a_6238_);
lean_ctor_set_uint8(v___x_6246_, 20, v___x_6257_);
v___x_6258_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_6246_);
v___x_6259_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_6259_, 0, v___x_6246_);
lean_ctor_set_uint64(v___x_6259_, sizeof(void*)*1, v___x_6258_);
v___x_6260_ = lean_unsigned_to_nat(0u);
v___x_6261_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_Meta_mkInjectiveTheorems_spec__0_spec__0_spec__2_spec__9_spec__12_spec__13_spec__14___redArg___closed__3);
v___x_6262_ = lean_obj_once(&l_Lean_Meta_mkInjectiveTheorems___closed__1, &l_Lean_Meta_mkInjectiveTheorems___closed__1_once, _init_l_Lean_Meta_mkInjectiveTheorems___closed__1);
v___x_6263_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_));
v___x_6264_ = lean_box(0);
lean_inc(v___x_6213_);
v___x_6265_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_6265_, 0, v___x_6259_);
lean_ctor_set(v___x_6265_, 1, v___x_6213_);
lean_ctor_set(v___x_6265_, 2, v___x_6262_);
lean_ctor_set(v___x_6265_, 3, v___x_6263_);
lean_ctor_set(v___x_6265_, 4, v___x_6264_);
lean_ctor_set(v___x_6265_, 5, v___x_6260_);
lean_ctor_set(v___x_6265_, 6, v___x_6264_);
lean_ctor_set_uint8(v___x_6265_, sizeof(void*)*7, v___x_6232_);
lean_ctor_set_uint8(v___x_6265_, sizeof(void*)*7 + 1, v___x_6232_);
lean_ctor_set_uint8(v___x_6265_, sizeof(void*)*7 + 2, v___x_6232_);
lean_ctor_set_uint8(v___x_6265_, sizeof(void*)*7 + 3, v___x_6229_);
v___x_6266_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_6267_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_6268_ = lean_obj_once(&l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_, &l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_);
v___x_6269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_6269_, 0, v___x_6266_);
lean_ctor_set(v___x_6269_, 1, v___x_6267_);
lean_ctor_set(v___x_6269_, 2, v___x_6213_);
lean_ctor_set(v___x_6269_, 3, v___x_6261_);
lean_ctor_set(v___x_6269_, 4, v___x_6268_);
v___x_6270_ = lean_st_mk_ref(v___x_6269_);
lean_inc_ref(v_name_6214_);
v___x_6278_ = l___private_Lean_Meta_Injective_0__Lean_Meta_mkHInjectiveTheorem_x3f(v_name_6214_, v_val_6235_, v___x_6265_, v___x_6270_, v___y_6215_, v___y_6216_);
if (lean_ptr_tag(v___x_6278_) == 0)
{
lean_object* v_a_6279_; 
v_a_6279_ = lean_ctor_get(v___x_6278_, 0);
lean_inc(v_a_6279_);
lean_dec_ref_known(v___x_6278_, 1);
if (lean_obj_tag(v_a_6279_) == 1)
{
lean_object* v_val_6280_; lean_object* v___x_6281_; lean_object* v___f_6282_; lean_object* v___x_6283_; 
v_val_6280_ = lean_ctor_get(v_a_6279_, 0);
lean_inc(v_val_6280_);
lean_dec_ref_known(v_a_6279_, 1);
v___x_6281_ = lean_box(v___x_6232_);
v___f_6282_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed), 7, 2);
lean_closure_set(v___f_6282_, 0, v_val_6280_);
lean_closure_set(v___f_6282_, 1, v___x_6281_);
v___x_6283_ = l_Lean_Meta_realizeConst(v_pre_6226_, v_name_6214_, v___f_6282_, v___x_6265_, v___x_6270_, v___y_6215_, v___y_6216_);
lean_dec_ref_known(v___x_6265_, 7);
if (lean_ptr_tag(v___x_6283_) == 0)
{
lean_dec_ref_known(v___x_6283_, 1);
v_a_6272_ = v___x_6229_;
goto v___jp_6271_;
}
else
{
lean_object* v_a_6284_; lean_object* v___x_6286_; uint8_t v_isShared_6287_; uint8_t v_isSharedCheck_6291_; 
lean_dec(v___x_6270_);
lean_del_object(v___x_6241_);
v_a_6284_ = lean_ctor_get(v___x_6283_, 0);
v_isSharedCheck_6291_ = !lean_is_exclusive(v___x_6283_);
if (v_isSharedCheck_6291_ == 0)
{
v___x_6286_ = v___x_6283_;
v_isShared_6287_ = v_isSharedCheck_6291_;
goto v_resetjp_6285_;
}
else
{
lean_inc(v_a_6284_);
lean_dec(v___x_6283_);
v___x_6286_ = lean_box(0);
v_isShared_6287_ = v_isSharedCheck_6291_;
goto v_resetjp_6285_;
}
v_resetjp_6285_:
{
lean_object* v___x_6289_; 
if (v_isShared_6287_ == 0)
{
v___x_6289_ = v___x_6286_;
goto v_reusejp_6288_;
}
else
{
lean_object* v_reuseFailAlloc_6290_; 
v_reuseFailAlloc_6290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6290_, 0, v_a_6284_);
v___x_6289_ = v_reuseFailAlloc_6290_;
goto v_reusejp_6288_;
}
v_reusejp_6288_:
{
return v___x_6289_;
}
}
}
}
else
{
lean_dec(v_a_6279_);
lean_dec_ref_known(v___x_6265_, 7);
lean_dec_ref_known(v_name_6214_, 2);
lean_dec(v_pre_6226_);
v_a_6272_ = v___x_6232_;
goto v___jp_6271_;
}
}
else
{
lean_object* v_a_6292_; lean_object* v___x_6294_; uint8_t v_isShared_6295_; uint8_t v_isSharedCheck_6299_; 
lean_dec(v___x_6270_);
lean_dec_ref_known(v___x_6265_, 7);
lean_del_object(v___x_6241_);
lean_dec_ref_known(v_name_6214_, 2);
lean_dec(v_pre_6226_);
v_a_6292_ = lean_ctor_get(v___x_6278_, 0);
v_isSharedCheck_6299_ = !lean_is_exclusive(v___x_6278_);
if (v_isSharedCheck_6299_ == 0)
{
v___x_6294_ = v___x_6278_;
v_isShared_6295_ = v_isSharedCheck_6299_;
goto v_resetjp_6293_;
}
else
{
lean_inc(v_a_6292_);
lean_dec(v___x_6278_);
v___x_6294_ = lean_box(0);
v_isShared_6295_ = v_isSharedCheck_6299_;
goto v_resetjp_6293_;
}
v_resetjp_6293_:
{
lean_object* v___x_6297_; 
if (v_isShared_6295_ == 0)
{
v___x_6297_ = v___x_6294_;
goto v_reusejp_6296_;
}
else
{
lean_object* v_reuseFailAlloc_6298_; 
v_reuseFailAlloc_6298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6298_, 0, v_a_6292_);
v___x_6297_ = v_reuseFailAlloc_6298_;
goto v_reusejp_6296_;
}
v_reusejp_6296_:
{
return v___x_6297_;
}
}
}
v___jp_6271_:
{
lean_object* v___x_6273_; lean_object* v___x_6274_; lean_object* v___x_6276_; 
v___x_6273_ = lean_st_ref_get(v___x_6270_);
lean_dec(v___x_6270_);
lean_dec(v___x_6273_);
v___x_6274_ = lean_box(v_a_6272_);
if (v_isShared_6242_ == 0)
{
lean_ctor_set(v___x_6241_, 0, v___x_6274_);
v___x_6276_ = v___x_6241_;
goto v_reusejp_6275_;
}
else
{
lean_object* v_reuseFailAlloc_6277_; 
v_reuseFailAlloc_6277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6277_, 0, v___x_6274_);
v___x_6276_ = v_reuseFailAlloc_6277_;
goto v_reusejp_6275_;
}
v_reusejp_6275_:
{
return v___x_6276_;
}
}
}
}
}
else
{
lean_dec_ref(v_val_6235_);
lean_dec_ref_known(v_name_6214_, 2);
lean_dec(v_pre_6226_);
lean_dec(v___x_6213_);
return v___x_6237_;
}
}
else
{
lean_dec(v_val_6234_);
lean_dec(v_pre_6226_);
lean_dec_ref_known(v_name_6214_, 2);
lean_dec(v___x_6213_);
goto v___jp_6218_;
}
}
else
{
lean_dec(v___x_6233_);
lean_dec(v_pre_6226_);
lean_dec_ref_known(v_name_6214_, 2);
lean_dec(v___x_6213_);
goto v___jp_6218_;
}
}
}
else
{
lean_dec(v_name_6214_);
lean_dec(v___x_6213_);
goto v___jp_6222_;
}
v___jp_6218_:
{
uint8_t v___x_6219_; lean_object* v___x_6220_; lean_object* v___x_6221_; 
v___x_6219_ = 0;
v___x_6220_ = lean_box(v___x_6219_);
v___x_6221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6221_, 0, v___x_6220_);
return v___x_6221_;
}
v___jp_6222_:
{
uint8_t v___x_6223_; lean_object* v___x_6224_; lean_object* v___x_6225_; 
v___x_6223_ = 0;
v___x_6224_ = lean_box(v___x_6223_);
v___x_6225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6225_, 0, v___x_6224_);
return v___x_6225_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object* v___x_6302_, lean_object* v_name_6303_, lean_object* v___y_6304_, lean_object* v___y_6305_, lean_object* v___y_6306_){
_start:
{
lean_object* v_res_6307_; 
v_res_6307_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(v___x_6302_, v_name_6303_, v___y_6304_, v___y_6305_);
lean_dec(v___y_6305_);
lean_dec_ref(v___y_6304_);
return v_res_6307_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_6311_; lean_object* v___x_6312_; 
v___f_6311_ = ((lean_object*)(l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_));
v___x_6312_ = l_Lean_registerReservedNameAction(v___f_6311_);
return v___x_6312_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2____boxed(lean_object* v_a_6313_){
_start:
{
lean_object* v_res_6314_; 
v_res_6314_ = l___private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2_();
return v_res_6314_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2(lean_object* v_00_u03b1_6315_, lean_object* v_constName_6316_, lean_object* v___y_6317_, lean_object* v___y_6318_){
_start:
{
lean_object* v___x_6320_; 
v___x_6320_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_constName_6316_, v___y_6317_, v___y_6318_);
return v___x_6320_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_6321_, lean_object* v_constName_6322_, lean_object* v___y_6323_, lean_object* v___y_6324_, lean_object* v___y_6325_){
_start:
{
lean_object* v_res_6326_; 
v_res_6326_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2(v_00_u03b1_6321_, v_constName_6322_, v___y_6323_, v___y_6324_);
lean_dec(v___y_6324_);
lean_dec_ref(v___y_6323_);
return v_res_6326_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b1_6327_, lean_object* v_ref_6328_, lean_object* v_constName_6329_, lean_object* v___y_6330_, lean_object* v___y_6331_){
_start:
{
lean_object* v___x_6333_; 
v___x_6333_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___redArg(v_ref_6328_, v_constName_6329_, v___y_6330_, v___y_6331_);
return v___x_6333_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_00_u03b1_6334_, lean_object* v_ref_6335_, lean_object* v_constName_6336_, lean_object* v___y_6337_, lean_object* v___y_6338_, lean_object* v___y_6339_){
_start:
{
lean_object* v_res_6340_; 
v_res_6340_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3(v_00_u03b1_6334_, v_ref_6335_, v_constName_6336_, v___y_6337_, v___y_6338_);
lean_dec(v___y_6338_);
lean_dec_ref(v___y_6337_);
lean_dec(v_ref_6335_);
return v_res_6340_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b1_6341_, lean_object* v_ref_6342_, lean_object* v_msg_6343_, lean_object* v_declHint_6344_, lean_object* v___y_6345_, lean_object* v___y_6346_){
_start:
{
lean_object* v___x_6348_; 
v___x_6348_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_ref_6342_, v_msg_6343_, v_declHint_6344_, v___y_6345_, v___y_6346_);
return v___x_6348_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4___boxed(lean_object* v_00_u03b1_6349_, lean_object* v_ref_6350_, lean_object* v_msg_6351_, lean_object* v_declHint_6352_, lean_object* v___y_6353_, lean_object* v___y_6354_, lean_object* v___y_6355_){
_start:
{
lean_object* v_res_6356_; 
v_res_6356_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4(v_00_u03b1_6349_, v_ref_6350_, v_msg_6351_, v_declHint_6352_, v___y_6353_, v___y_6354_);
lean_dec(v___y_6354_);
lean_dec_ref(v___y_6353_);
lean_dec(v_ref_6350_);
return v_res_6356_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6(lean_object* v_msg_6357_, lean_object* v_declHint_6358_, lean_object* v___y_6359_, lean_object* v___y_6360_){
_start:
{
lean_object* v___x_6362_; 
v___x_6362_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___redArg(v_msg_6357_, v_declHint_6358_, v___y_6360_);
return v___x_6362_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6___boxed(lean_object* v_msg_6363_, lean_object* v_declHint_6364_, lean_object* v___y_6365_, lean_object* v___y_6366_, lean_object* v___y_6367_){
_start:
{
lean_object* v_res_6368_; 
v_res_6368_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__5_spec__6(v_msg_6363_, v_declHint_6364_, v___y_6365_, v___y_6366_);
lean_dec(v___y_6366_);
lean_dec_ref(v___y_6365_);
return v_res_6368_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6(lean_object* v_00_u03b1_6369_, lean_object* v_ref_6370_, lean_object* v_msg_6371_, lean_object* v___y_6372_, lean_object* v___y_6373_){
_start:
{
lean_object* v___x_6375_; 
v___x_6375_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___redArg(v_ref_6370_, v_msg_6371_, v___y_6372_, v___y_6373_);
return v___x_6375_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6___boxed(lean_object* v_00_u03b1_6376_, lean_object* v_ref_6377_, lean_object* v_msg_6378_, lean_object* v___y_6379_, lean_object* v___y_6380_, lean_object* v___y_6381_){
_start:
{
lean_object* v_res_6382_; 
v_res_6382_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6(v_00_u03b1_6376_, v_ref_6377_, v_msg_6378_, v___y_6379_, v___y_6380_);
lean_dec(v___y_6380_);
lean_dec_ref(v___y_6379_);
lean_dec(v_ref_6377_);
return v_res_6382_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8(lean_object* v_00_u03b1_6383_, lean_object* v_msg_6384_, lean_object* v___y_6385_, lean_object* v___y_6386_){
_start:
{
lean_object* v___x_6388_; 
v___x_6388_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___redArg(v_msg_6384_, v___y_6385_, v___y_6386_);
return v___x_6388_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8___boxed(lean_object* v_00_u03b1_6389_, lean_object* v_msg_6390_, lean_object* v___y_6391_, lean_object* v___y_6392_, lean_object* v___y_6393_){
_start:
{
lean_object* v_res_6394_; 
v_res_6394_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Injective_0__Lean_Meta_initFn_00___x40_Lean_Meta_Injective_1584521803____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__3_spec__4_spec__6_spec__8(v_00_u03b1_6389_, v_msg_6390_, v___y_6391_, v___y_6392_);
lean_dec(v___y_6392_);
lean_dec_ref(v___y_6391_);
return v_res_6394_;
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
