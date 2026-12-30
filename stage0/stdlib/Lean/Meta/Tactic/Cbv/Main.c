// Lean compiler output
// Module: Lean.Meta.Tactic.Cbv.Main
// Imports: public import Lean.Meta.Sym.Simp.SimpM public import Lean.Meta.Tactic.Cbv.Opaque public import Lean.Meta.Tactic.Cbv.ControlFlow import Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Core import Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.Array import Lean.Meta.Tactic.Cbv.BuiltinCbvSimprocs.String import Lean.Meta.Tactic.Cbv.Util import Lean.Meta.Sym.Simp.TheoremsLookup import Lean.Meta.Tactic.Cbv.CbvEvalExt import Lean.Meta.Tactic.Cbv.CbvSimproc import Lean.Meta.Sym import Lean.Meta.Tactic.Refl import Lean.Meta.Tactic.Replace import Lean.Meta.Tactic.Assert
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_isBoolTrueExpr___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isBoolFalseExpr___redArg(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_preprocessMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_getCbvSimprocs___redArg(lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_withContextDependent(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_isBuiltinValue___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_isProofTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvSimprocDispatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_reduceProj_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_sym_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_instInhabitedSimpM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isArrow(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isDefEqI___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_isCbvOpaque___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_getCbvEvalLemmas___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_dischargeNone___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorems_rewrite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Meta_Tactic_Cbv_markAsDoneIfFailed(lean_object*);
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
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
uint8_t l_Lean_ConstantInfo_isDefinition(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
uint8_t l_Lean_isInductiveCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_ConstantInfo_hasValue(lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_levelParams(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_instantiateValueLevelParams(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_unfoldReducible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_tryMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
uint8_t l_Lean_Expr_isLambda(lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
uint8_t l_Lean_Expr_letNondep_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_zeta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_toBetaApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Sym_Simp_EvalGround_0__Lean_Meta_Sym_Simp_evalGroundCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_getEqnTheorems(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_getUnfoldTheorem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorem_rewrite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_guardSimproc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Cbv_reduceRecMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_beta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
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
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Meta_Sym_Simp_Result_getResultExpr(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_SymM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqMP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFalseElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isTrue(lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkOfEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "cbv"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "warning"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(97, 111, 157, 173, 138, 2, 95, 98)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(151, 83, 180, 186, 68, 143, 69, 30)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "When enabled, displays a warning that the `cbv` tactic is being used."};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__5_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__5_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__5_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__8_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Cbv"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__8_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__8_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__5_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(7, 212, 55, 101, 104, 194, 19, 213)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__8_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(113, 161, 104, 89, 81, 29, 125, 142)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(163, 5, 44, 111, 124, 235, 200, 112)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(173, 215, 55, 92, 108, 32, 177, 243)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbv_warning;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "maxSteps"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(97, 111, 157, 173, 138, 2, 95, 98)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(101, 44, 76, 26, 207, 29, 243, 115)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "Controls the maximum number of steps for the `cbv` tactic."};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(100000) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__5_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(7, 212, 55, 101, 104, 194, 19, 213)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__8_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(113, 161, 104, 89, 81, 29, 125, 142)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(163, 5, 44, 111, 124, 235, 200, 112)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(79, 184, 28, 112, 238, 206, 34, 246)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbv_maxSteps;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_dischargeNone___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "rewrite"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(180, 58, 216, 170, 2, 199, 127, 134)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__1_value),LEAN_SCALAR_PTR_LITERAL(174, 58, 109, 183, 100, 138, 243, 210)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "equation `"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`:"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\n==>"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "unfold"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(180, 58, 216, 170, 2, 199, 127, 134)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__0_value),LEAN_SCALAR_PTR_LITERAL(162, 17, 43, 156, 90, 102, 144, 138)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "unfold `"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "@[cbv_eval] `"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConstApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConstApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleOpaqueConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleOpaqueConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Debug"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "reduce"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 248, 27, 31, 3, 126, 142, 13)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(119, 140, 6, 58, 231, 192, 8, 160)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(246, 39, 251, 153, 6, 255, 160, 132)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(16, 195, 245, 152, 44, 204, 206, 86)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(200, 16, 126, 88, 211, 46, 70, 55)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "foldLit: "};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " ==> "};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_peelProjSpine(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.Sym.AlphaShareBuilder"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Expr.updateProjS!"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "proj expected"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Meta.Tactic.Cbv.Main"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 75, .m_capacity = 75, .m_length = 74, .m_data = "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.trySpineCongrArg"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "proj `"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ": stuck"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ": no change"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "_private.Lean.Meta.Tactic.Cbv.Main.0.Lean.Meta.Tactic.Cbv.handleProj"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "simplifyAppFn:"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "const `"};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPre(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPre___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPost___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(255) << 1) | 1)),((lean_object*)(((size_t)(65536) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPost___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPost___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPost(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPost___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_mkCbvMethods(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "cbv: "};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__1;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "cbv: no change"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__3;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cbv:"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__6_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__7_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__0_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(180, 58, 216, 170, 2, 199, 127, 134)}};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "target: "};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "target: no change"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__3;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "target:"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoalCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "hypothesis `"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "`: "};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__3;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "`: no change"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvHyp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoal___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoal___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 88, .m_capacity = 88, .m_length = 87, .m_data = "`decide_cbv` failed: could not reduce the expression to a boolean value; got stuck at: "};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "`decide_cbv` failed: the proposition evaluates to `false`"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__5_value;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "`decide_cbv`: expected goal of the form `decide _ = true`, got: "};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "decide_cbv:"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__8 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "decide_cbv: "};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__1;
static const lean_string_object l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "decide_cbv: closed goal"};
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__6(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_44_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__2_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_));
v___x_45_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_));
v___x_46_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__9_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4__spec__0(v___x_44_, v___x_45_, v___x_46_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4____boxed(lean_object* v_a_49_){
_start:
{
lean_object* v_res_50_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4_();
v_res_50_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_50_, 0, _res.v0);
}
return v_res_50_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__spec__0(lean_object* v_name_51_, lean_object* v_decl_52_, lean_object* v_ref_53_){
_start:
{
lean_object* v_defValue_55_; lean_object* v_descr_56_; lean_object* v_deprecation_x3f_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v_defValue_55_ = lean_ctor_get(v_decl_52_, 0);
v_descr_56_ = lean_ctor_get(v_decl_52_, 1);
v_deprecation_x3f_57_ = lean_ctor_get(v_decl_52_, 2);
lean_inc(v_defValue_55_);
v___x_58_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_58_, 0, v_defValue_55_);
lean_inc(v_deprecation_x3f_57_);
lean_inc_ref(v_descr_56_);
lean_inc_n(v_name_51_, 2);
v___x_59_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_59_, 0, v_name_51_);
lean_ctor_set(v___x_59_, 1, v_ref_53_);
lean_ctor_set(v___x_59_, 2, v___x_58_);
lean_ctor_set(v___x_59_, 3, v_descr_56_);
lean_ctor_set(v___x_59_, 4, v_deprecation_x3f_57_);
v___x_60_ = lean_register_option(v_name_51_, v___x_59_);
if (lean_ptr_tag(v___x_60_) == 0)
{
lean_object* v___x_61_; uint8_t v_tag_62_; 
lean_dec_ref_known(v___x_60_, 1);
lean_inc(v_defValue_55_);
v___x_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_61_, 0, v_name_51_);
lean_ctor_set(v___x_61_, 1, v_defValue_55_);
v_tag_62_ = 0;
struct lean_results_1 _res = {v___x_61_, v_tag_62_};
return _res;
}
else
{
lean_object* v_a_63_; uint8_t v_tag_64_; 
lean_dec(v_name_51_);
v_a_63_ = lean_ctor_get(v___x_60_, 0);
lean_inc(v_a_63_);
lean_dec_ref_known(v___x_60_, 1);
v_tag_64_ = 1;
struct lean_results_1 _res = {v_a_63_, v_tag_64_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_65_, lean_object* v_decl_66_, lean_object* v_ref_67_, lean_object* v_a_68_){
_start:
{
lean_object* v_res_69_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__spec__0(v_name_65_, v_decl_66_, v_ref_67_);
v_res_69_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_69_, 0, _res.v0);
}
lean_dec_ref(v_decl_66_);
return v_res_69_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_87_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__1_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4_));
v___x_88_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__3_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4_));
v___x_89_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn___closed__4_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4__spec__0(v___x_87_, v___x_88_, v___x_89_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4____boxed(lean_object* v_a_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4_();
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0(lean_object* v_msgData_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v___x_100_; lean_object* v_env_101_; uint8_t v___x_102_; lean_object* v_env_103_; lean_object* v___x_104_; lean_object* v_toCold_105_; lean_object* v_mctx_106_; lean_object* v_lctx_107_; lean_object* v_options_108_; lean_object* v___x_109_; lean_object* v___x_110_; uint8_t v_tag_111_; 
v___x_100_ = lean_st_ref_get(v___y_98_);
v_env_101_ = lean_ctor_get(v___x_100_, 0);
lean_inc_ref(v_env_101_);
lean_dec(v___x_100_);
v___x_102_ = 0;
v_env_103_ = l_Lean_Environment_setRecordingDeps(v_env_101_, v___x_102_);
v___x_104_ = lean_st_ref_get(v___y_96_);
v_toCold_105_ = lean_ctor_get(v___y_97_, 0);
v_mctx_106_ = lean_ctor_get(v___x_104_, 0);
lean_inc_ref(v_mctx_106_);
lean_dec(v___x_104_);
v_lctx_107_ = lean_ctor_get(v___y_95_, 2);
v_options_108_ = lean_ctor_get(v_toCold_105_, 2);
lean_inc_ref(v_options_108_);
lean_inc_ref(v_lctx_107_);
v___x_109_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_109_, 0, v_env_103_);
lean_ctor_set(v___x_109_, 1, v_mctx_106_);
lean_ctor_set(v___x_109_, 2, v_lctx_107_);
lean_ctor_set(v___x_109_, 3, v_options_108_);
v___x_110_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
lean_ctor_set(v___x_110_, 1, v_msgData_94_);
v_tag_111_ = 0;
struct lean_results_1 _res = {v___x_110_, v_tag_111_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0___boxed(lean_object* v_msgData_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_){
_start:
{
lean_object* v_res_118_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0(v_msgData_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_);
v_res_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_118_, 0, _res.v0);
}
lean_dec(v___y_116_);
lean_dec_ref(v___y_115_);
lean_dec(v___y_114_);
lean_dec_ref(v___y_113_);
return v_res_118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg(lean_object* v_cls_122_, lean_object* v_msg_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
lean_object* v_ref_129_; lean_object* v___y_130_; uint8_t v___y_131_; lean_object* v___x_132_; lean_object* v_traceState_133_; lean_object* v_env_134_; lean_object* v_nextMacroScope_135_; lean_object* v_ngen_136_; lean_object* v_auxDeclNGen_137_; lean_object* v_cache_138_; lean_object* v_recordedDeps_139_; lean_object* v_messages_140_; lean_object* v_infoState_141_; lean_object* v_snapshotTasks_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_170_; 
v_ref_129_ = lean_ctor_get(v___y_126_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0(v_msg_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_);
v___y_130_ = _res.v0;
v___y_131_ = _res.v1;
}
v___x_132_ = lean_st_ref_take(v___y_127_);
v_traceState_133_ = lean_ctor_get(v___x_132_, 4);
v_env_134_ = lean_ctor_get(v___x_132_, 0);
v_nextMacroScope_135_ = lean_ctor_get(v___x_132_, 1);
v_ngen_136_ = lean_ctor_get(v___x_132_, 2);
v_auxDeclNGen_137_ = lean_ctor_get(v___x_132_, 3);
v_cache_138_ = lean_ctor_get(v___x_132_, 5);
v_recordedDeps_139_ = lean_ctor_get(v___x_132_, 6);
v_messages_140_ = lean_ctor_get(v___x_132_, 7);
v_infoState_141_ = lean_ctor_get(v___x_132_, 8);
v_snapshotTasks_142_ = lean_ctor_get(v___x_132_, 9);
v_isSharedCheck_170_ = !lean_is_exclusive(v___x_132_);
if (v_isSharedCheck_170_ == 0)
{
v___x_144_ = v___x_132_;
v_isShared_145_ = v_isSharedCheck_170_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_snapshotTasks_142_);
lean_inc(v_infoState_141_);
lean_inc(v_messages_140_);
lean_inc(v_recordedDeps_139_);
lean_inc(v_cache_138_);
lean_inc(v_traceState_133_);
lean_inc(v_auxDeclNGen_137_);
lean_inc(v_ngen_136_);
lean_inc(v_nextMacroScope_135_);
lean_inc(v_env_134_);
lean_dec(v___x_132_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_170_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
uint64_t v_tid_146_; lean_object* v_traces_147_; lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_169_; 
v_tid_146_ = lean_ctor_get_uint64(v_traceState_133_, sizeof(void*)*1);
v_traces_147_ = lean_ctor_get(v_traceState_133_, 0);
v_isSharedCheck_169_ = !lean_is_exclusive(v_traceState_133_);
if (v_isSharedCheck_169_ == 0)
{
v___x_149_ = v_traceState_133_;
v_isShared_150_ = v_isSharedCheck_169_;
goto v_resetjp_148_;
}
else
{
lean_inc(v_traces_147_);
lean_dec(v_traceState_133_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_169_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
lean_object* v___x_151_; lean_object* v___x_152_; double v___x_153_; uint8_t v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_162_; 
v___x_151_ = lean_box(0);
v___x_152_ = lean_box(0);
v___x_153_ = lean_float_of_bits(0ULL);
v___x_154_ = 0;
v___x_155_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__0));
v___x_156_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_156_, 0, v_cls_122_);
lean_ctor_set(v___x_156_, 1, v___x_152_);
lean_ctor_set(v___x_156_, 2, v___x_155_);
lean_ctor_set_float(v___x_156_, sizeof(void*)*3, v___x_153_);
lean_ctor_set_float(v___x_156_, sizeof(void*)*3 + 8, v___x_153_);
lean_ctor_set_uint8(v___x_156_, sizeof(void*)*3 + 16, v___x_154_);
v___x_157_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__1));
v___x_158_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_158_, 0, v___x_156_);
lean_ctor_set(v___x_158_, 1, v___y_130_);
lean_ctor_set(v___x_158_, 2, v___x_157_);
lean_inc(v_ref_129_);
v___x_159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_159_, 0, v_ref_129_);
lean_ctor_set(v___x_159_, 1, v___x_158_);
v___x_160_ = l_Lean_PersistentArray_push___redArg(v_traces_147_, v___x_159_);
if (v_isShared_150_ == 0)
{
lean_ctor_set(v___x_149_, 0, v___x_160_);
v___x_162_ = v___x_149_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v___x_160_);
lean_ctor_set_uint64(v_reuseFailAlloc_168_, sizeof(void*)*1, v_tid_146_);
v___x_162_ = v_reuseFailAlloc_168_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
lean_object* v___x_164_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v___x_162_);
v___x_164_ = v___x_144_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v_env_134_);
lean_ctor_set(v_reuseFailAlloc_167_, 1, v_nextMacroScope_135_);
lean_ctor_set(v_reuseFailAlloc_167_, 2, v_ngen_136_);
lean_ctor_set(v_reuseFailAlloc_167_, 3, v_auxDeclNGen_137_);
lean_ctor_set(v_reuseFailAlloc_167_, 4, v___x_162_);
lean_ctor_set(v_reuseFailAlloc_167_, 5, v_cache_138_);
lean_ctor_set(v_reuseFailAlloc_167_, 6, v_recordedDeps_139_);
lean_ctor_set(v_reuseFailAlloc_167_, 7, v_messages_140_);
lean_ctor_set(v_reuseFailAlloc_167_, 8, v_infoState_141_);
lean_ctor_set(v_reuseFailAlloc_167_, 9, v_snapshotTasks_142_);
v___x_164_ = v_reuseFailAlloc_167_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
lean_object* v___x_165_; uint8_t v_tag_166_; 
v___x_165_ = lean_st_ref_put(v___y_127_, v___x_164_);
v_tag_166_ = 0;
struct lean_results_1 _res = {v___x_151_, v_tag_166_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___boxed(lean_object* v_cls_171_, lean_object* v_msg_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_){
_start:
{
lean_object* v_res_178_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg(v_cls_171_, v_msg_172_, v___y_173_, v___y_174_, v___y_175_, v___y_176_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec(v___y_176_);
lean_dec_ref(v___y_175_);
lean_dec(v___y_174_);
lean_dec_ref(v___y_173_);
return v_res_178_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__5(void){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; 
v___x_189_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2));
v___x_190_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__4));
v___x_191_ = l_Lean_Name_append(v___x_190_, v___x_189_);
return v___x_191_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__7(void){
_start:
{
lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_193_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__6));
v___x_194_ = l_Lean_stringToMessageData(v___x_193_);
return v___x_194_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9(void){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_196_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__8));
v___x_197_ = l_Lean_stringToMessageData(v___x_196_);
return v___x_197_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11(void){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_199_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__10));
v___x_200_ = l_Lean_stringToMessageData(v___x_199_);
return v___x_200_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations(lean_object* v_e_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
uint8_t v___x_214_; 
v___x_214_ = l_Lean_Expr_isApp(v_e_203_);
if (v___x_214_ == 0)
{
lean_object* v___x_215_; uint8_t v_tag_216_; 
lean_dec_ref(v_e_203_);
v___x_215_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_215_, 0, v___x_214_);
lean_ctor_set_uint8(v___x_215_, 1, v___x_214_);
v_tag_216_ = 0;
struct lean_results_1 _res = {v___x_215_, v_tag_216_};
return _res;
}
else
{
lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_217_ = l_Lean_Expr_getAppFn(v_e_203_);
v___x_218_ = l_Lean_Expr_constName_x3f(v___x_217_);
lean_dec_ref(v___x_217_);
if (lean_obj_tag(v___x_218_) == 1)
{
lean_object* v_val_219_; lean_object* v___y_220_; uint8_t v___y_221_; 
v_val_219_ = lean_ctor_get(v___x_218_, 0);
lean_inc_n(v_val_219_, 2);
lean_dec_ref_known(v___x_218_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_getEqnTheorems(v_val_219_, v_a_209_, v_a_210_, v_a_211_, v_a_212_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
if (v___y_221_ == 0)
{
lean_object* v___x_222_; lean_object* v___y_223_; uint8_t v___y_224_; 
v___x_222_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__0));
lean_inc_ref(v_e_203_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorems_rewrite(v___y_220_, v___x_222_, v_e_203_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_);
v___y_223_ = _res.v0;
v___y_224_ = _res.v1;
}
lean_dec(v___y_220_);
if (v___y_224_ == 0)
{
if (lean_obj_tag(v___y_223_) == 1)
{
lean_object* v_toCold_225_; lean_object* v_options_226_; uint8_t v_hasTrace_227_; 
v_toCold_225_ = lean_ctor_get(v_a_211_, 0);
v_options_226_ = lean_ctor_get(v_toCold_225_, 2);
v_hasTrace_227_ = lean_ctor_get_uint8(v_options_226_, sizeof(void*)*1);
if (v_hasTrace_227_ == 0)
{
lean_dec(v_val_219_);
lean_dec_ref(v_e_203_);
struct lean_results_1 _res = {v___y_223_, v___y_224_};
return _res;
}
else
{
lean_object* v_e_x27_228_; lean_object* v_inheritedTraceOptions_229_; lean_object* v___x_230_; lean_object* v___x_231_; uint8_t v___x_232_; 
v_e_x27_228_ = lean_ctor_get(v___y_223_, 0);
v_inheritedTraceOptions_229_ = lean_ctor_get(v_toCold_225_, 11);
v___x_230_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2));
v___x_231_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__5, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__5_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__5);
v___x_232_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_229_, v_options_226_, v___x_231_);
if (v___x_232_ == 0)
{
lean_dec(v_val_219_);
lean_dec_ref(v_e_203_);
struct lean_results_1 _res = {v___y_223_, v___y_224_};
return _res;
}
else
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___y_244_; uint8_t v___y_245_; 
v___x_233_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__7, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__7_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__7);
v___x_234_ = l_Lean_MessageData_ofName(v_val_219_);
v___x_235_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_235_, 0, v___x_233_);
lean_ctor_set(v___x_235_, 1, v___x_234_);
v___x_236_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9);
v___x_237_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_235_);
lean_ctor_set(v___x_237_, 1, v___x_236_);
v___x_238_ = l_Lean_indentExpr(v_e_203_);
v___x_239_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_237_);
lean_ctor_set(v___x_239_, 1, v___x_238_);
v___x_240_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_241_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_241_, 0, v___x_239_);
lean_ctor_set(v___x_241_, 1, v___x_240_);
lean_inc_ref(v_e_x27_228_);
v___x_242_ = l_Lean_indentExpr(v_e_x27_228_);
v___x_243_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_243_, 0, v___x_241_);
lean_ctor_set(v___x_243_, 1, v___x_242_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg(v___x_230_, v___x_243_, v_a_209_, v_a_210_, v_a_211_, v_a_212_);
v___y_244_ = _res.v0;
v___y_245_ = _res.v1;
}
if (v___y_245_ == 0)
{
uint8_t v_tag_246_; 
lean_dec(v___y_244_);
v_tag_246_ = 0;
struct lean_results_1 _res = {v___y_223_, v_tag_246_};
return _res;
}
else
{
uint8_t v_tag_247_; 
lean_dec_ref_known(v___y_223_, 2);
v_tag_247_ = 1;
struct lean_results_1 _res = {v___y_244_, v_tag_247_};
return _res;
}
}
}
}
else
{
lean_dec(v_val_219_);
lean_dec_ref(v_e_203_);
struct lean_results_1 _res = {v___y_223_, v___y_224_};
return _res;
}
}
else
{
uint8_t v___x_248_; 
lean_dec(v_val_219_);
lean_dec_ref(v_e_203_);
v___x_248_ = l_Lean_Exception_isInterrupt(v___y_223_);
if (v___x_248_ == 0)
{
uint8_t v___x_249_; 
lean_inc(v___y_223_);
v___x_249_ = l_Lean_Exception_isRuntime(v___y_223_);
if (v___x_249_ == 0)
{
lean_object* v___x_250_; uint8_t v_tag_251_; 
lean_dec(v___y_223_);
v___x_250_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_250_, 0, v___x_249_);
lean_ctor_set_uint8(v___x_250_, 1, v___x_249_);
v_tag_251_ = 0;
struct lean_results_1 _res = {v___x_250_, v_tag_251_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_223_, v___y_224_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_223_, v___y_224_};
return _res;
}
}
}
else
{
uint8_t v_tag_252_; 
lean_dec(v_val_219_);
lean_dec_ref(v_e_203_);
v_tag_252_ = 1;
struct lean_results_1 _res = {v___y_220_, v_tag_252_};
return _res;
}
}
else
{
lean_object* v___x_253_; uint8_t v_tag_254_; 
lean_dec(v___x_218_);
lean_dec_ref(v_e_203_);
v___x_253_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_254_ = 0;
struct lean_results_1 _res = {v___x_253_, v_tag_254_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___boxed(lean_object* v_e_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_){
_start:
{
lean_object* v_res_266_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations(v_e_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_, v_a_262_, v_a_263_, v_a_264_);
v_res_266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_266_, 0, _res.v0);
}
lean_dec(v_a_264_);
lean_dec_ref(v_a_263_);
lean_dec(v_a_262_);
lean_dec_ref(v_a_261_);
lean_dec(v_a_260_);
lean_dec_ref(v_a_259_);
lean_dec(v_a_258_);
lean_dec_ref(v_a_257_);
lean_dec(v_a_256_);
return v_res_266_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0(lean_object* v_cls_267_, lean_object* v_msg_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg(v_cls_267_, v_msg_268_, v___y_274_, v___y_275_, v___y_276_, v___y_277_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___boxed(lean_object* v_cls_281_, lean_object* v_msg_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_){
_start:
{
lean_object* v_res_293_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0(v_cls_281_, v_msg_282_, v___y_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
v_res_293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_293_, 0, _res.v0);
}
lean_dec(v___y_291_);
lean_dec_ref(v___y_290_);
lean_dec(v___y_289_);
lean_dec_ref(v___y_288_);
lean_dec(v___y_287_);
lean_dec_ref(v___y_286_);
lean_dec(v___y_285_);
lean_dec_ref(v___y_284_);
lean_dec(v___y_283_);
return v_res_293_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__2(void){
_start:
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_300_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1));
v___x_301_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__4));
v___x_302_ = l_Lean_Name_append(v___x_301_, v___x_300_);
return v___x_302_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__4(void){
_start:
{
lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_304_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__3));
v___x_305_ = l_Lean_stringToMessageData(v___x_304_);
return v___x_305_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold(lean_object* v_e_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_){
_start:
{
uint8_t v___x_317_; 
v___x_317_ = l_Lean_Expr_isApp(v_e_306_);
if (v___x_317_ == 0)
{
lean_object* v___x_318_; uint8_t v_tag_319_; 
lean_dec_ref(v_e_306_);
v___x_318_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_318_, 0, v___x_317_);
lean_ctor_set_uint8(v___x_318_, 1, v___x_317_);
v_tag_319_ = 0;
struct lean_results_1 _res = {v___x_318_, v_tag_319_};
return _res;
}
else
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = l_Lean_Expr_getAppFn(v_e_306_);
v___x_321_ = l_Lean_Expr_constName_x3f(v___x_320_);
lean_dec_ref(v___x_320_);
if (lean_obj_tag(v___x_321_) == 1)
{
lean_object* v_val_322_; lean_object* v___y_323_; uint8_t v___y_324_; 
v_val_322_ = lean_ctor_get(v___x_321_, 0);
lean_inc_n(v_val_322_, 2);
lean_dec_ref_known(v___x_321_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_getUnfoldTheorem(v_val_322_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
v___y_323_ = _res.v0;
v___y_324_ = _res.v1;
}
if (v___y_324_ == 0)
{
if (lean_obj_tag(v___y_323_) == 1)
{
lean_object* v_val_325_; lean_object* v___x_326_; lean_object* v___y_327_; uint8_t v___y_328_; 
v_val_325_ = lean_ctor_get(v___y_323_, 0);
lean_inc(v_val_325_);
lean_dec_ref_known(v___y_323_, 1);
v___x_326_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__0));
lean_inc_ref(v_e_306_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorem_rewrite(v_val_325_, v_e_306_, v___x_326_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
v___y_327_ = _res.v0;
v___y_328_ = _res.v1;
}
if (v___y_328_ == 0)
{
if (lean_obj_tag(v___y_327_) == 1)
{
lean_object* v_toCold_329_; lean_object* v_options_330_; uint8_t v_hasTrace_331_; 
v_toCold_329_ = lean_ctor_get(v_a_314_, 0);
v_options_330_ = lean_ctor_get(v_toCold_329_, 2);
v_hasTrace_331_ = lean_ctor_get_uint8(v_options_330_, sizeof(void*)*1);
if (v_hasTrace_331_ == 0)
{
lean_dec(v_val_322_);
lean_dec_ref(v_e_306_);
struct lean_results_1 _res = {v___y_327_, v___y_328_};
return _res;
}
else
{
lean_object* v_e_x27_332_; lean_object* v_inheritedTraceOptions_333_; lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v___x_336_; 
v_e_x27_332_ = lean_ctor_get(v___y_327_, 0);
v_inheritedTraceOptions_333_ = lean_ctor_get(v_toCold_329_, 11);
v___x_334_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1));
v___x_335_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__2, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__2);
v___x_336_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_333_, v_options_330_, v___x_335_);
if (v___x_336_ == 0)
{
lean_dec(v_val_322_);
lean_dec_ref(v_e_306_);
struct lean_results_1 _res = {v___y_327_, v___y_328_};
return _res;
}
else
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___y_348_; uint8_t v___y_349_; 
v___x_337_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__4, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__4_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__4);
v___x_338_ = l_Lean_MessageData_ofName(v_val_322_);
v___x_339_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_339_, 0, v___x_337_);
lean_ctor_set(v___x_339_, 1, v___x_338_);
v___x_340_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9);
v___x_341_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_341_, 0, v___x_339_);
lean_ctor_set(v___x_341_, 1, v___x_340_);
v___x_342_ = l_Lean_indentExpr(v_e_306_);
v___x_343_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_343_, 0, v___x_341_);
lean_ctor_set(v___x_343_, 1, v___x_342_);
v___x_344_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_345_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_345_, 0, v___x_343_);
lean_ctor_set(v___x_345_, 1, v___x_344_);
lean_inc_ref(v_e_x27_332_);
v___x_346_ = l_Lean_indentExpr(v_e_x27_332_);
v___x_347_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_347_, 0, v___x_345_);
lean_ctor_set(v___x_347_, 1, v___x_346_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg(v___x_334_, v___x_347_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
v___y_348_ = _res.v0;
v___y_349_ = _res.v1;
}
if (v___y_349_ == 0)
{
uint8_t v_tag_350_; 
lean_dec(v___y_348_);
v_tag_350_ = 0;
struct lean_results_1 _res = {v___y_327_, v_tag_350_};
return _res;
}
else
{
uint8_t v_tag_351_; 
lean_dec_ref_known(v___y_327_, 2);
v_tag_351_ = 1;
struct lean_results_1 _res = {v___y_348_, v_tag_351_};
return _res;
}
}
}
}
else
{
lean_dec(v_val_322_);
lean_dec_ref(v_e_306_);
struct lean_results_1 _res = {v___y_327_, v___y_328_};
return _res;
}
}
else
{
uint8_t v___x_352_; 
lean_dec(v_val_322_);
lean_dec_ref(v_e_306_);
v___x_352_ = l_Lean_Exception_isInterrupt(v___y_327_);
if (v___x_352_ == 0)
{
uint8_t v___x_353_; 
lean_inc(v___y_327_);
v___x_353_ = l_Lean_Exception_isRuntime(v___y_327_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; uint8_t v_tag_355_; 
lean_dec(v___y_327_);
v___x_354_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_354_, 0, v___x_353_);
lean_ctor_set_uint8(v___x_354_, 1, v___x_353_);
v_tag_355_ = 0;
struct lean_results_1 _res = {v___x_354_, v_tag_355_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_327_, v___y_328_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_327_, v___y_328_};
return _res;
}
}
}
else
{
lean_object* v___x_356_; uint8_t v_tag_357_; 
lean_dec(v___y_323_);
lean_dec(v_val_322_);
lean_dec_ref(v_e_306_);
v___x_356_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_357_ = 0;
struct lean_results_1 _res = {v___x_356_, v_tag_357_};
return _res;
}
}
else
{
uint8_t v_tag_358_; 
lean_dec(v_val_322_);
lean_dec_ref(v_e_306_);
v_tag_358_ = 1;
struct lean_results_1 _res = {v___y_323_, v_tag_358_};
return _res;
}
}
else
{
lean_object* v___x_359_; uint8_t v_tag_360_; 
lean_dec(v___x_321_);
lean_dec_ref(v_e_306_);
v___x_359_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_360_ = 0;
struct lean_results_1 _res = {v___x_359_, v_tag_360_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___boxed(lean_object* v_e_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold(v_e_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v_a_370_);
lean_dec_ref(v_a_369_);
lean_dec(v_a_368_);
lean_dec_ref(v_a_367_);
lean_dec(v_a_366_);
lean_dec_ref(v_a_365_);
lean_dec(v_a_364_);
lean_dec_ref(v_a_363_);
lean_dec(v_a_362_);
return v_res_372_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___closed__1(void){
_start:
{
lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_374_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___closed__0));
v___x_375_ = l_Lean_stringToMessageData(v___x_374_);
return v___x_375_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems(lean_object* v_e_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = l_Lean_Expr_getAppFn(v_e_376_);
v___x_388_ = l_Lean_Expr_constName_x3f(v___x_387_);
lean_dec_ref(v___x_387_);
if (lean_obj_tag(v___x_388_) == 1)
{
lean_object* v_val_389_; lean_object* v___y_390_; uint8_t v___y_391_; 
v_val_389_ = lean_ctor_get(v___x_388_, 0);
lean_inc(v_val_389_);
lean_dec_ref_known(v___x_388_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_getCbvEvalLemmas___redArg(v_val_389_, v_a_385_);
v___y_390_ = _res.v0;
v___y_391_ = _res.v1;
}
if (v___y_391_ == 0)
{
if (lean_obj_tag(v___y_390_) == 1)
{
lean_object* v_val_392_; lean_object* v___x_393_; lean_object* v___y_394_; uint8_t v___y_395_; 
v_val_392_ = lean_ctor_get(v___y_390_, 0);
lean_inc(v_val_392_);
lean_dec_ref_known(v___y_390_, 1);
v___x_393_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__0));
lean_inc_ref(v_e_376_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorems_rewrite(v_val_392_, v___x_393_, v_e_376_, v_a_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_);
v___y_394_ = _res.v0;
v___y_395_ = _res.v1;
}
lean_dec(v_val_392_);
if (v___y_395_ == 0)
{
if (lean_obj_tag(v___y_394_) == 1)
{
lean_object* v_toCold_396_; lean_object* v_options_397_; uint8_t v_hasTrace_398_; 
v_toCold_396_ = lean_ctor_get(v_a_384_, 0);
v_options_397_ = lean_ctor_get(v_toCold_396_, 2);
v_hasTrace_398_ = lean_ctor_get_uint8(v_options_397_, sizeof(void*)*1);
if (v_hasTrace_398_ == 0)
{
lean_dec(v_val_389_);
lean_dec_ref(v_e_376_);
struct lean_results_1 _res = {v___y_394_, v___y_395_};
return _res;
}
else
{
lean_object* v_e_x27_399_; lean_object* v_inheritedTraceOptions_400_; lean_object* v___x_401_; lean_object* v___x_402_; uint8_t v___x_403_; 
v_e_x27_399_ = lean_ctor_get(v___y_394_, 0);
v_inheritedTraceOptions_400_ = lean_ctor_get(v_toCold_396_, 11);
v___x_401_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__2));
v___x_402_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__5, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__5_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__5);
v___x_403_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_400_, v_options_397_, v___x_402_);
if (v___x_403_ == 0)
{
lean_dec(v_val_389_);
lean_dec_ref(v_e_376_);
struct lean_results_1 _res = {v___y_394_, v___y_395_};
return _res;
}
else
{
lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___y_415_; uint8_t v___y_416_; 
v___x_404_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___closed__1);
v___x_405_ = l_Lean_MessageData_ofName(v_val_389_);
v___x_406_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_406_, 0, v___x_404_);
lean_ctor_set(v___x_406_, 1, v___x_405_);
v___x_407_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9);
v___x_408_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_408_, 0, v___x_406_);
lean_ctor_set(v___x_408_, 1, v___x_407_);
v___x_409_ = l_Lean_indentExpr(v_e_376_);
v___x_410_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_410_, 0, v___x_408_);
lean_ctor_set(v___x_410_, 1, v___x_409_);
v___x_411_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_412_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_412_, 0, v___x_410_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
lean_inc_ref(v_e_x27_399_);
v___x_413_ = l_Lean_indentExpr(v_e_x27_399_);
v___x_414_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_414_, 0, v___x_412_);
lean_ctor_set(v___x_414_, 1, v___x_413_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg(v___x_401_, v___x_414_, v_a_382_, v_a_383_, v_a_384_, v_a_385_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
if (v___y_416_ == 0)
{
uint8_t v_tag_417_; 
lean_dec(v___y_415_);
v_tag_417_ = 0;
struct lean_results_1 _res = {v___y_394_, v_tag_417_};
return _res;
}
else
{
uint8_t v_tag_418_; 
lean_dec_ref_known(v___y_394_, 2);
v_tag_418_ = 1;
struct lean_results_1 _res = {v___y_415_, v_tag_418_};
return _res;
}
}
}
}
else
{
lean_dec(v_val_389_);
lean_dec_ref(v_e_376_);
struct lean_results_1 _res = {v___y_394_, v___y_395_};
return _res;
}
}
else
{
uint8_t v___x_419_; 
lean_dec(v_val_389_);
lean_dec_ref(v_e_376_);
v___x_419_ = l_Lean_Exception_isInterrupt(v___y_394_);
if (v___x_419_ == 0)
{
uint8_t v___x_420_; 
lean_inc(v___y_394_);
v___x_420_ = l_Lean_Exception_isRuntime(v___y_394_);
if (v___x_420_ == 0)
{
lean_object* v___x_421_; uint8_t v_tag_422_; 
lean_dec(v___y_394_);
v___x_421_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_421_, 0, v___x_420_);
lean_ctor_set_uint8(v___x_421_, 1, v___x_420_);
v_tag_422_ = 0;
struct lean_results_1 _res = {v___x_421_, v_tag_422_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_394_, v___y_395_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_394_, v___y_395_};
return _res;
}
}
}
else
{
lean_object* v___x_423_; uint8_t v_tag_424_; 
lean_dec(v___y_390_);
lean_dec(v_val_389_);
lean_dec_ref(v_e_376_);
v___x_423_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_424_ = 0;
struct lean_results_1 _res = {v___x_423_, v_tag_424_};
return _res;
}
}
else
{
uint8_t v_tag_425_; 
lean_dec(v_val_389_);
lean_dec_ref(v_e_376_);
v_tag_425_ = 1;
struct lean_results_1 _res = {v___y_390_, v_tag_425_};
return _res;
}
}
else
{
lean_object* v___x_426_; uint8_t v_tag_427_; 
lean_dec(v___x_388_);
lean_dec_ref(v_e_376_);
v___x_426_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_427_ = 0;
struct lean_results_1 _res = {v___x_426_, v_tag_427_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems___boxed(lean_object* v_e_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_){
_start:
{
lean_object* v_res_439_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems(v_e_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
v_res_439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_439_, 0, _res.v0);
}
lean_dec(v_a_437_);
lean_dec_ref(v_a_436_);
lean_dec(v_a_435_);
lean_dec_ref(v_a_434_);
lean_dec(v_a_433_);
lean_dec_ref(v_a_432_);
lean_dec(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_429_);
return v_res_439_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConstApp(lean_object* v_e_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_){
_start:
{
lean_object* v___y_451_; uint8_t v___y_452_; 
lean_inc_ref(v_e_440_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations(v_e_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
if (lean_obj_tag(v___y_451_) == 0)
{
uint8_t v_done_453_; 
v_done_453_ = lean_ctor_get_uint8(v___y_451_, 0);
if (v_done_453_ == 0)
{
uint8_t v_contextDependent_454_; lean_object* v___y_455_; uint8_t v___y_456_; 
v_contextDependent_454_ = lean_ctor_get_uint8(v___y_451_, 1);
lean_dec_ref_known(v___y_451_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold(v_e_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_);
v___y_455_ = _res.v0;
v___y_456_ = _res.v1;
}
if (v___y_456_ == 0)
{
uint8_t v___y_458_; 
if (v_contextDependent_454_ == 0)
{
struct lean_results_1 _res = {v___y_455_, v___y_456_};
return _res;
}
else
{
if (lean_obj_tag(v___y_455_) == 0)
{
uint8_t v_contextDependent_461_; 
v_contextDependent_461_ = lean_ctor_get_uint8(v___y_455_, 1);
v___y_458_ = v_contextDependent_461_;
goto v___jp_457_;
}
else
{
uint8_t v_contextDependent_462_; 
v_contextDependent_462_ = lean_ctor_get_uint8(v___y_455_, sizeof(void*)*2 + 1);
v___y_458_ = v_contextDependent_462_;
goto v___jp_457_;
}
}
v___jp_457_:
{
if (v___y_458_ == 0)
{
lean_object* v___x_459_; uint8_t v_tag_460_; 
v___x_459_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_455_);
v_tag_460_ = 0;
struct lean_results_1 _res = {v___x_459_, v_tag_460_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_455_, v___y_456_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_455_, v___y_456_};
return _res;
}
}
else
{
lean_dec_ref(v_e_440_);
struct lean_results_1 _res = {v___y_451_, v___y_452_};
return _res;
}
}
else
{
lean_dec_ref(v_e_440_);
struct lean_results_1 _res = {v___y_451_, v___y_452_};
return _res;
}
}
else
{
lean_dec_ref(v_e_440_);
struct lean_results_1 _res = {v___y_451_, v___y_452_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConstApp___boxed(lean_object* v_e_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_){
_start:
{
lean_object* v_res_474_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConstApp(v_e_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_);
v_res_474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_474_, 0, _res.v0);
}
lean_dec(v_a_472_);
lean_dec_ref(v_a_471_);
lean_dec(v_a_470_);
lean_dec_ref(v_a_469_);
lean_dec(v_a_468_);
lean_dec_ref(v_a_467_);
lean_dec(v_a_466_);
lean_dec_ref(v_a_465_);
lean_dec(v_a_464_);
return v_res_474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0___redArg(lean_object* v_declName_475_, lean_object* v___y_476_){
_start:
{
lean_object* v___x_478_; lean_object* v_env_479_; uint8_t v___x_480_; uint8_t v_tag_481_; lean_object* v___x_482_; 
v___x_478_ = lean_st_ref_get(v___y_476_);
v_env_479_ = lean_ctor_get(v___x_478_, 0);
lean_inc_ref(v_env_479_);
lean_dec(v___x_478_);
v___x_480_ = l_Lean_isInductiveCore(v_env_479_, v_declName_475_);
lean_dec_ref(v_env_479_);
v_tag_481_ = 0;
v___x_482_ = lean_box(v___x_480_);
struct lean_results_1 _res = {v___x_482_, v_tag_481_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0___redArg___boxed(lean_object* v_declName_483_, lean_object* v___y_484_, lean_object* v___y_485_){
_start:
{
lean_object* v_res_486_; 
{
struct lean_results_1 _res = l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0___redArg(v_declName_483_, v___y_484_);
v_res_486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_486_, 0, _res.v0);
}
lean_dec(v___y_484_);
lean_dec(v_declName_483_);
return v_res_486_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0(lean_object* v_declName_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
return l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0___redArg(v_declName_487_, v___y_491_);
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0___boxed(lean_object* v_declName_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
lean_object* v_res_501_; 
{
struct lean_results_1 _res = l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0(v_declName_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_);
v_res_501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_501_, 0, _res.v0);
}
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
lean_dec(v_declName_495_);
return v_res_501_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___redArg(lean_object* v_upperBound_505_, lean_object* v_a_506_, lean_object* v_b_507_){
_start:
{
uint8_t v___x_509_; 
v___x_509_ = lean_nat_dec_lt(v_a_506_, v_upperBound_505_);
if (v___x_509_ == 0)
{
uint8_t v_tag_510_; 
lean_dec(v_a_506_);
v_tag_510_ = 0;
struct lean_results_1 _res = {v_b_507_, v_tag_510_};
return _res;
}
else
{
lean_object* v_snd_511_; lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_529_; 
v_snd_511_ = lean_ctor_get(v_b_507_, 1);
v_isSharedCheck_529_ = !lean_is_exclusive(v_b_507_);
if (v_isSharedCheck_529_ == 0)
{
lean_object* v_unused_530_; 
v_unused_530_ = lean_ctor_get(v_b_507_, 0);
lean_dec(v_unused_530_);
v___x_513_ = v_b_507_;
v_isShared_514_ = v_isSharedCheck_529_;
goto v_resetjp_512_;
}
else
{
lean_inc(v_snd_511_);
lean_dec(v_b_507_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_529_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
if (lean_obj_tag(v_snd_511_) == 7)
{
lean_object* v_body_515_; lean_object* v___x_516_; lean_object* v___x_518_; 
v_body_515_ = lean_ctor_get(v_snd_511_, 2);
lean_inc_ref(v_body_515_);
lean_dec_ref_known(v_snd_511_, 3);
v___x_516_ = lean_box(0);
if (v_isShared_514_ == 0)
{
lean_ctor_set(v___x_513_, 1, v_body_515_);
lean_ctor_set(v___x_513_, 0, v___x_516_);
v___x_518_ = v___x_513_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_523_; 
v_reuseFailAlloc_523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_523_, 0, v___x_516_);
lean_ctor_set(v_reuseFailAlloc_523_, 1, v_body_515_);
v___x_518_ = v_reuseFailAlloc_523_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_519_ = lean_unsigned_to_nat(1u);
v___x_520_ = lean_nat_add(v_a_506_, v___x_519_);
lean_dec(v_a_506_);
v_a_506_ = v___x_520_;
v_b_507_ = v___x_518_;
goto _start;
}
}
else
{
lean_object* v___x_524_; lean_object* v___x_526_; 
lean_dec(v_a_506_);
v___x_524_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___redArg___closed__0));
if (v_isShared_514_ == 0)
{
lean_ctor_set(v___x_513_, 0, v___x_524_);
v___x_526_ = v___x_513_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_524_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v_snd_511_);
v___x_526_ = v_reuseFailAlloc_528_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
uint8_t v_tag_527_; 
v_tag_527_ = 0;
struct lean_results_1 _res = {v___x_526_, v_tag_527_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___redArg___boxed(lean_object* v_upperBound_531_, lean_object* v_a_532_, lean_object* v_b_533_, lean_object* v___y_534_){
_start:
{
lean_object* v_res_535_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___redArg(v_upperBound_531_, v_a_532_, v_b_533_);
v_res_535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_535_, 0, _res.v0);
}
lean_dec(v_upperBound_531_);
return v_res_535_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick(lean_object* v_e_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = l_Lean_Expr_getAppFn(v_e_536_);
if (lean_ptr_tag(v___x_542_) == 4)
{
lean_object* v_declName_543_; lean_object* v___x_544_; lean_object* v_env_545_; uint8_t v___x_546_; lean_object* v___x_547_; 
v_declName_543_ = lean_ctor_get(v___x_542_, 0);
lean_inc(v_declName_543_);
lean_dec_ref_known(v___x_542_, 2);
v___x_544_ = lean_st_ref_get(v_a_540_);
v_env_545_ = lean_ctor_get(v___x_544_, 0);
lean_inc_ref(v_env_545_);
lean_dec(v___x_544_);
v___x_546_ = 0;
v___x_547_ = l_Lean_Environment_find_x3f(v_env_545_, v_declName_543_, v___x_546_);
lean_dec(v_declName_543_);
lean_dec_ref(v_env_545_);
if (lean_obj_tag(v___x_547_) == 1)
{
lean_object* v_val_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___y_554_; uint8_t v___y_555_; 
v_val_548_ = lean_ctor_get(v___x_547_, 0);
lean_inc(v_val_548_);
lean_dec_ref_known(v___x_547_, 1);
v___x_549_ = lean_unsigned_to_nat(0u);
v___x_550_ = l_Lean_Expr_getAppNumArgs(v_e_536_);
v___x_551_ = l_Lean_ConstantInfo_type(v_val_548_);
lean_dec(v_val_548_);
v___x_552_ = lean_box(0);
v___x_553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_553_, 0, v___x_552_);
lean_ctor_set(v___x_553_, 1, v___x_551_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___redArg(v___x_550_, v___x_549_, v___x_553_);
v___y_554_ = _res.v0;
v___y_555_ = _res.v1;
}
lean_dec(v___x_550_);
if (v___y_555_ == 0)
{
lean_object* v_fst_556_; 
v_fst_556_ = lean_ctor_get(v___y_554_, 0);
if (!lean_is_scalar(v_fst_556_))
{
lean_object* v_val_579_; uint8_t v_tag_580_; 
lean_inc_ref(v_fst_556_);
lean_dec(v___y_554_);
v_val_579_ = lean_ctor_get(v_fst_556_, 0);
lean_inc(v_val_579_);
lean_dec_ref_known(v_fst_556_, 1);
v_tag_580_ = 0;
struct lean_results_1 _res = {v_val_579_, v_tag_580_};
return _res;
}
else
{
lean_object* v_snd_557_; uint8_t v___x_558_; 
v_snd_557_ = lean_ctor_get(v___y_554_, 1);
lean_inc(v_snd_557_);
lean_dec(v___y_554_);
v___x_558_ = l_Lean_Expr_isForall(v_snd_557_);
if (v___x_558_ == 0)
{
lean_object* v___x_559_; 
v___x_559_ = l_Lean_Expr_getAppFn(v_snd_557_);
lean_dec(v_snd_557_);
switch(lean_ptr_tag(v___x_559_))
{
case 3:
{
uint8_t v___x_560_; uint8_t v_tag_561_; lean_object* v___x_562_; 
lean_dec_ref_known(v___x_559_, 1);
v___x_560_ = 0;
v_tag_561_ = 0;
v___x_562_ = lean_box(v___x_560_);
struct lean_results_1 _res = {v___x_562_, v_tag_561_};
return _res;
}
case 4:
{
lean_object* v_declName_563_; lean_object* v___y_564_; uint8_t v___y_565_; uint8_t v___x_566_; 
v_declName_563_ = lean_ctor_get(v___x_559_, 0);
lean_inc(v_declName_563_);
lean_dec_ref_known(v___x_559_, 2);
{
struct lean_results_1 _res = l_Lean_isInductive___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__0___redArg(v_declName_563_, v_a_540_);
v___y_564_ = _res.v0;
v___y_565_ = _res.v1;
}
lean_dec(v_declName_563_);
v___x_566_ = lean_unbox(v___y_564_);
lean_dec(v___y_564_);
if (v___x_566_ == 0)
{
uint8_t v___x_567_; uint8_t v_tag_568_; lean_object* v___x_569_; 
v___x_567_ = 2;
v_tag_568_ = 0;
v___x_569_ = lean_box(v___x_567_);
struct lean_results_1 _res = {v___x_569_, v_tag_568_};
return _res;
}
else
{
uint8_t v___x_570_; uint8_t v_tag_571_; lean_object* v___x_572_; 
v___x_570_ = 0;
v_tag_571_ = 0;
v___x_572_ = lean_box(v___x_570_);
struct lean_results_1 _res = {v___x_572_, v_tag_571_};
return _res;
}
}
default: 
{
uint8_t v___x_573_; uint8_t v_tag_574_; lean_object* v___x_575_; 
lean_dec_ref(v___x_559_);
v___x_573_ = 2;
v_tag_574_ = 0;
v___x_575_ = lean_box(v___x_573_);
struct lean_results_1 _res = {v___x_575_, v_tag_574_};
return _res;
}
}
}
else
{
uint8_t v___x_576_; uint8_t v_tag_577_; lean_object* v___x_578_; 
lean_dec(v_snd_557_);
v___x_576_ = 1;
v_tag_577_ = 0;
v___x_578_ = lean_box(v___x_576_);
struct lean_results_1 _res = {v___x_578_, v_tag_577_};
return _res;
}
}
}
else
{
uint8_t v_tag_581_; 
v_tag_581_ = 1;
struct lean_results_1 _res = {v___y_554_, v_tag_581_};
return _res;
}
}
else
{
uint8_t v___x_582_; uint8_t v_tag_583_; lean_object* v___x_584_; 
lean_dec(v___x_547_);
v___x_582_ = 2;
v_tag_583_ = 0;
v___x_584_ = lean_box(v___x_582_);
struct lean_results_1 _res = {v___x_584_, v_tag_583_};
return _res;
}
}
else
{
uint8_t v___x_585_; uint8_t v_tag_586_; lean_object* v___x_587_; 
lean_dec_ref(v___x_542_);
v___x_585_ = 2;
v_tag_586_ = 0;
v___x_587_ = lean_box(v___x_585_);
struct lean_results_1 _res = {v___x_587_, v_tag_586_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick___boxed(lean_object* v_e_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_){
_start:
{
lean_object* v_res_594_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick(v_e_588_, v_a_589_, v_a_590_, v_a_591_, v_a_592_);
v_res_594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_594_, 0, _res.v0);
}
lean_dec(v_a_592_);
lean_dec_ref(v_a_591_);
lean_dec(v_a_590_);
lean_dec_ref(v_a_589_);
lean_dec_ref(v_e_588_);
return v_res_594_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1(lean_object* v_upperBound_595_, lean_object* v_inst_596_, lean_object* v_R_597_, lean_object* v_a_598_, lean_object* v_b_599_, lean_object* v_c_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___redArg(v_upperBound_595_, v_a_598_, v_b_599_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1___boxed(lean_object* v_upperBound_608_, lean_object* v_inst_609_, lean_object* v_R_610_, lean_object* v_a_611_, lean_object* v_b_612_, lean_object* v_c_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
lean_object* v_res_619_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick_spec__1(v_upperBound_608_, v_inst_609_, v_R_610_, v_a_611_, v_b_612_, v_c_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v_res_619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_619_, 0, _res.v0);
}
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
lean_dec(v_upperBound_608_);
return v_res_619_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialApp(lean_object* v_e_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_){
_start:
{
lean_object* v___y_628_; uint8_t v___y_629_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialAppQuick(v_e_620_, v_a_623_, v_a_624_, v_a_625_, v_a_626_);
v___y_628_ = _res.v0;
v___y_629_ = _res.v1;
}
if (v___y_629_ == 0)
{
uint8_t v___x_630_; 
v___x_630_ = lean_unbox(v___y_628_);
lean_dec(v___y_628_);
switch(v___x_630_)
{
case 0:
{
uint8_t v___x_631_; uint8_t v_tag_632_; lean_object* v___x_633_; 
lean_dec_ref(v_e_620_);
v___x_631_ = 0;
v_tag_632_ = 0;
v___x_633_ = lean_box(v___x_631_);
struct lean_results_1 _res = {v___x_633_, v_tag_632_};
return _res;
}
case 1:
{
uint8_t v___x_634_; uint8_t v_tag_635_; lean_object* v___x_636_; 
lean_dec_ref(v_e_620_);
v___x_634_ = 1;
v_tag_635_ = 0;
v___x_636_ = lean_box(v___x_634_);
struct lean_results_1 _res = {v___x_636_, v_tag_635_};
return _res;
}
case 2:
{
lean_object* v___y_637_; uint8_t v___y_638_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_, v_a_625_, v_a_626_);
v___y_637_ = _res.v0;
v___y_638_ = _res.v1;
}
if (v___y_638_ == 0)
{
if (lean_obj_tag(v___y_637_) == 7)
{
uint8_t v___x_639_; uint8_t v_tag_640_; lean_object* v___x_641_; 
lean_dec_ref_known(v___y_637_, 3);
v___x_639_ = 1;
v_tag_640_ = 0;
v___x_641_ = lean_box(v___x_639_);
struct lean_results_1 _res = {v___x_641_, v_tag_640_};
return _res;
}
else
{
uint8_t v___x_642_; lean_object* v___y_643_; uint8_t v___y_644_; 
v___x_642_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___y_637_, v_a_623_, v_a_624_, v_a_625_, v_a_626_);
v___y_643_ = _res.v0;
v___y_644_ = _res.v1;
}
if (v___y_644_ == 0)
{
if (lean_obj_tag(v___y_643_) == 7)
{
uint8_t v___x_645_; uint8_t v_tag_646_; lean_object* v___x_647_; 
lean_dec_ref_known(v___y_643_, 3);
v___x_645_ = 1;
v_tag_646_ = 0;
v___x_647_ = lean_box(v___x_645_);
struct lean_results_1 _res = {v___x_647_, v_tag_646_};
return _res;
}
else
{
uint8_t v_tag_648_; lean_object* v___x_649_; 
lean_dec(v___y_643_);
v_tag_648_ = 0;
v___x_649_ = lean_box(v___x_642_);
struct lean_results_1 _res = {v___x_649_, v_tag_648_};
return _res;
}
}
else
{
uint8_t v_tag_650_; 
v_tag_650_ = 1;
struct lean_results_1 _res = {v___y_643_, v_tag_650_};
return _res;
}
}
}
else
{
uint8_t v_tag_651_; 
v_tag_651_ = 1;
struct lean_results_1 _res = {v___y_637_, v_tag_651_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_652_; 
lean_dec_ref(v_e_620_);
v_tag_652_ = 1;
struct lean_results_1 _res = {v___y_628_, v_tag_652_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialApp___boxed(lean_object* v_e_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_){
_start:
{
lean_object* v_res_661_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialApp(v_e_653_, v_a_654_, v_a_655_, v_a_656_, v_a_657_, v_a_658_, v_a_659_);
v_res_661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_661_, 0, _res.v0);
}
lean_dec(v_a_659_);
lean_dec_ref(v_a_658_);
lean_dec(v_a_657_);
lean_dec_ref(v_a_656_);
lean_dec(v_a_655_);
lean_dec_ref(v_a_654_);
return v_res_661_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp___lam__0(lean_object* v_a_662_, uint8_t v_a_663_, lean_object* v_x_664_){
_start:
{
uint8_t v___x_665_; 
v___x_665_ = l_Lean_ConstantInfo_hasValue(v_a_662_, v_a_663_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp___lam__0___boxed(lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_x_668_){
_start:
{
uint8_t v_a_15406__boxed_669_; uint8_t v_res_670_; lean_object* v_r_671_; 
v_a_15406__boxed_669_ = lean_unbox(v_a_667_);
v_res_670_ = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp___lam__0(v_a_666_, v_a_15406__boxed_669_, v_x_668_);
lean_dec_ref(v_x_668_);
lean_dec_ref(v_a_666_);
v_r_671_ = lean_box(v_res_670_);
return v_r_671_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_672_; 
v___x_672_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_672_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_673_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0);
v___x_674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_674_, 0, v___x_673_);
return v___x_674_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2(void){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
v___x_675_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1);
v___x_676_ = lean_unsigned_to_nat(0u);
v___x_677_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_677_, 0, v___x_676_);
lean_ctor_set(v___x_677_, 1, v___x_676_);
lean_ctor_set(v___x_677_, 2, v___x_676_);
lean_ctor_set(v___x_677_, 3, v___x_676_);
lean_ctor_set(v___x_677_, 4, v___x_675_);
lean_ctor_set(v___x_677_, 5, v___x_675_);
lean_ctor_set(v___x_677_, 6, v___x_675_);
lean_ctor_set(v___x_677_, 7, v___x_675_);
lean_ctor_set(v___x_677_, 8, v___x_675_);
lean_ctor_set(v___x_677_, 9, v___x_675_);
lean_ctor_set(v___x_677_, 10, v___x_675_);
return v___x_677_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_678_ = lean_unsigned_to_nat(32u);
v___x_679_ = lean_mk_empty_array_with_capacity(v___x_678_);
v___x_680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_680_, 0, v___x_679_);
return v___x_680_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4(void){
_start:
{
size_t v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_681_ = ((size_t)5ULL);
v___x_682_ = lean_unsigned_to_nat(0u);
v___x_683_ = lean_unsigned_to_nat(32u);
v___x_684_ = lean_mk_empty_array_with_capacity(v___x_683_);
v___x_685_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3);
v___x_686_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_686_, 0, v___x_685_);
lean_ctor_set(v___x_686_, 1, v___x_684_);
lean_ctor_set(v___x_686_, 2, v___x_682_);
lean_ctor_set(v___x_686_, 3, v___x_682_);
lean_ctor_set_usize(v___x_686_, 4, v___x_681_);
return v___x_686_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_687_ = lean_box(1);
v___x_688_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4);
v___x_689_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1);
v___x_690_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_690_, 0, v___x_689_);
lean_ctor_set(v___x_690_, 1, v___x_688_);
lean_ctor_set(v___x_690_, 2, v___x_687_);
return v___x_690_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7(void){
_start:
{
lean_object* v___x_692_; lean_object* v___x_693_; 
v___x_692_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6));
v___x_693_ = l_Lean_stringToMessageData(v___x_692_);
return v___x_693_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9(void){
_start:
{
lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_695_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8));
v___x_696_ = l_Lean_stringToMessageData(v___x_695_);
return v___x_696_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11(void){
_start:
{
lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_698_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10));
v___x_699_ = l_Lean_stringToMessageData(v___x_698_);
return v___x_699_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13(void){
_start:
{
lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_701_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12));
v___x_702_ = l_Lean_stringToMessageData(v___x_701_);
return v___x_702_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15(void){
_start:
{
lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_704_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14));
v___x_705_ = l_Lean_stringToMessageData(v___x_704_);
return v___x_705_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17(void){
_start:
{
lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_707_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16));
v___x_708_ = l_Lean_stringToMessageData(v___x_707_);
return v___x_708_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19(void){
_start:
{
lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_710_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18));
v___x_711_ = l_Lean_stringToMessageData(v___x_710_);
return v___x_711_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21(void){
_start:
{
lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_713_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20));
v___x_714_ = l_Lean_stringToMessageData(v___x_713_);
return v___x_714_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23(void){
_start:
{
lean_object* v___x_716_; lean_object* v___x_717_; 
v___x_716_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22));
v___x_717_ = l_Lean_stringToMessageData(v___x_716_);
return v___x_717_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_719_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24));
v___x_720_ = l_Lean_stringToMessageData(v___x_719_);
return v___x_720_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27(void){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_722_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26));
v___x_723_ = l_Lean_stringToMessageData(v___x_722_);
return v___x_723_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_msg_724_, lean_object* v_declHint_725_, lean_object* v___y_726_){
_start:
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v_env_730_; uint8_t v___x_731_; 
v___x_728_ = lean_box(0);
v___x_729_ = lean_st_ref_get(v___y_726_);
v_env_730_ = lean_ctor_get(v___x_729_, 0);
lean_inc_ref(v_env_730_);
lean_dec(v___x_729_);
v___x_731_ = l_Lean_Name_isAnonymous(v_declHint_725_);
if (v___x_731_ == 0)
{
uint8_t v_isExporting_732_; 
v_isExporting_732_ = lean_ctor_get_uint8(v_env_730_, sizeof(void*)*13);
if (v_isExporting_732_ == 0)
{
uint8_t v_tag_733_; 
lean_dec_ref(v_env_730_);
lean_dec(v_declHint_725_);
v_tag_733_ = 0;
struct lean_results_1 _res = {v_msg_724_, v_tag_733_};
return _res;
}
else
{
lean_object* v___x_734_; uint8_t v___x_735_; 
lean_inc_ref(v_env_730_);
v___x_734_ = l_Lean_Environment_setExporting(v_env_730_, v___x_731_);
v___x_735_ = l_Lean_Environment_contains(v___x_734_, v_declHint_725_, v_isExporting_732_);
if (v___x_735_ == 0)
{
uint8_t v_tag_736_; 
lean_dec_ref(v___x_734_);
lean_dec_ref(v_env_730_);
lean_dec(v_declHint_725_);
v_tag_736_ = 0;
struct lean_results_1 _res = {v_msg_724_, v_tag_736_};
return _res;
}
else
{
lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v_c_742_; lean_object* v___x_743_; 
v___x_737_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2);
v___x_738_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5);
v___x_739_ = l_Lean_Options_empty;
lean_inc_ref(v___x_734_);
v___x_740_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_740_, 0, v___x_734_);
lean_ctor_set(v___x_740_, 1, v___x_737_);
lean_ctor_set(v___x_740_, 2, v___x_738_);
lean_ctor_set(v___x_740_, 3, v___x_739_);
lean_inc(v_declHint_725_);
v___x_741_ = l_Lean_MessageData_ofConstName(v_declHint_725_, v___x_731_);
v_c_742_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_742_, 0, v___x_740_);
lean_ctor_set(v_c_742_, 1, v___x_741_);
v___x_743_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_734_, v_declHint_725_);
lean_dec_ref(v___x_734_);
if (!lean_is_scalar(v___x_743_))
{
lean_object* v_val_751_; lean_object* v___x_752_; lean_object* v_modules_753_; lean_object* v_moduleNames_754_; lean_object* v_mod_755_; uint8_t v___x_768_; 
v_val_751_ = lean_ctor_get(v___x_743_, 0);
lean_inc(v_val_751_);
lean_dec_ref_known(v___x_743_, 1);
v___x_752_ = l_Lean_Environment_header(v_env_730_);
lean_dec_ref(v_env_730_);
v_modules_753_ = lean_ctor_get(v___x_752_, 3);
lean_inc_ref(v_modules_753_);
v_moduleNames_754_ = lean_ctor_get(v___x_752_, 4);
lean_inc_ref(v_moduleNames_754_);
lean_dec_ref(v___x_752_);
v_mod_755_ = lean_array_get(v___x_728_, v_moduleNames_754_, v_val_751_);
lean_dec_ref(v_moduleNames_754_);
v___x_768_ = l_Lean_isPrivateName(v_declHint_725_);
lean_dec(v_declHint_725_);
if (v___x_768_ == 0)
{
lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_769_ = lean_array_get_size(v_modules_753_);
v___x_770_ = lean_nat_dec_lt(v_val_751_, v___x_769_);
if (v___x_770_ == 0)
{
lean_dec_ref(v_modules_753_);
lean_dec(v_val_751_);
goto v___jp_756_;
}
else
{
lean_object* v___x_771_; lean_object* v_toImport_772_; uint8_t v_isExported_773_; 
v___x_771_ = lean_array_fget(v_modules_753_, v_val_751_);
lean_dec(v_val_751_);
lean_dec_ref(v_modules_753_);
v_toImport_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc_ref(v_toImport_772_);
lean_dec(v___x_771_);
v_isExported_773_ = lean_ctor_get_uint8(v_toImport_772_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_772_);
if (v_isExported_773_ == 0)
{
goto v___jp_756_;
}
else
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; uint8_t v_tag_787_; 
v___x_774_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17);
v___x_775_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_775_, 0, v___x_774_);
lean_ctor_set(v___x_775_, 1, v_c_742_);
v___x_776_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19);
v___x_777_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_777_, 0, v___x_775_);
lean_ctor_set(v___x_777_, 1, v___x_776_);
v___x_778_ = l_Lean_MessageData_ofName(v_mod_755_);
lean_inc_ref(v___x_778_);
v___x_779_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_777_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
v___x_780_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21);
v___x_781_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_781_, 0, v___x_779_);
lean_ctor_set(v___x_781_, 1, v___x_780_);
v___x_782_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_782_, 0, v___x_781_);
lean_ctor_set(v___x_782_, 1, v___x_778_);
v___x_783_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23);
v___x_784_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_784_, 0, v___x_782_);
lean_ctor_set(v___x_784_, 1, v___x_783_);
v___x_785_ = l_Lean_MessageData_note(v___x_784_);
v___x_786_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_786_, 0, v_msg_724_);
lean_ctor_set(v___x_786_, 1, v___x_785_);
v_tag_787_ = 0;
struct lean_results_1 _res = {v___x_786_, v_tag_787_};
return _res;
}
}
}
else
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; uint8_t v_tag_798_; 
lean_dec_ref(v_modules_753_);
lean_dec(v_val_751_);
v___x_788_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7);
v___x_789_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_789_, 0, v___x_788_);
lean_ctor_set(v___x_789_, 1, v_c_742_);
v___x_790_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25);
v___x_791_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_791_, 0, v___x_789_);
lean_ctor_set(v___x_791_, 1, v___x_790_);
v___x_792_ = l_Lean_MessageData_ofName(v_mod_755_);
v___x_793_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_793_, 0, v___x_791_);
lean_ctor_set(v___x_793_, 1, v___x_792_);
v___x_794_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27);
v___x_795_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_795_, 0, v___x_793_);
lean_ctor_set(v___x_795_, 1, v___x_794_);
v___x_796_ = l_Lean_MessageData_note(v___x_795_);
v___x_797_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_797_, 0, v_msg_724_);
lean_ctor_set(v___x_797_, 1, v___x_796_);
v_tag_798_ = 0;
struct lean_results_1 _res = {v___x_797_, v_tag_798_};
return _res;
}
v___jp_756_:
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; uint8_t v_tag_767_; 
v___x_757_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11);
v___x_758_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_758_, 0, v___x_757_);
lean_ctor_set(v___x_758_, 1, v_c_742_);
v___x_759_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13);
v___x_760_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_760_, 0, v___x_758_);
lean_ctor_set(v___x_760_, 1, v___x_759_);
v___x_761_ = l_Lean_MessageData_ofName(v_mod_755_);
v___x_762_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_762_, 0, v___x_760_);
lean_ctor_set(v___x_762_, 1, v___x_761_);
v___x_763_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15);
v___x_764_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_764_, 0, v___x_762_);
lean_ctor_set(v___x_764_, 1, v___x_763_);
v___x_765_ = l_Lean_MessageData_note(v___x_764_);
v___x_766_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_766_, 0, v_msg_724_);
lean_ctor_set(v___x_766_, 1, v___x_765_);
v_tag_767_ = 0;
struct lean_results_1 _res = {v___x_766_, v_tag_767_};
return _res;
}
}
else
{
lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; uint8_t v_tag_750_; 
lean_dec_ref(v_env_730_);
lean_dec(v_declHint_725_);
v___x_744_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7);
v___x_745_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_744_);
lean_ctor_set(v___x_745_, 1, v_c_742_);
v___x_746_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9);
v___x_747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_747_, 0, v___x_745_);
lean_ctor_set(v___x_747_, 1, v___x_746_);
v___x_748_ = l_Lean_MessageData_note(v___x_747_);
v___x_749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_749_, 0, v_msg_724_);
lean_ctor_set(v___x_749_, 1, v___x_748_);
v_tag_750_ = 0;
struct lean_results_1 _res = {v___x_749_, v_tag_750_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_799_; 
lean_dec_ref(v_env_730_);
lean_dec(v_declHint_725_);
v_tag_799_ = 0;
struct lean_results_1 _res = {v_msg_724_, v_tag_799_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_msg_800_, lean_object* v_declHint_801_, lean_object* v___y_802_, lean_object* v___y_803_){
_start:
{
lean_object* v_res_804_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(v_msg_800_, v_declHint_801_, v___y_802_);
v_res_804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_804_, 0, _res.v0);
}
lean_dec(v___y_802_);
return v_res_804_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_msg_805_, lean_object* v_declHint_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_){
_start:
{
lean_object* v___y_817_; uint8_t v___y_818_; lean_object* v___x_819_; lean_object* v___x_820_; uint8_t v_tag_821_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(v_msg_805_, v_declHint_806_, v___y_815_);
v___y_817_ = _res.v0;
v___y_818_ = _res.v1;
}
v___x_819_ = l_Lean_unknownIdentifierMessageTag;
v___x_820_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_820_, 0, v___x_819_);
lean_ctor_set(v___x_820_, 1, v___y_817_);
v_tag_821_ = 0;
struct lean_results_1 _res = {v___x_820_, v_tag_821_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object* v_msg_822_, lean_object* v_declHint_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
lean_object* v_res_834_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3(v_msg_822_, v_declHint_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_, v___y_831_, v___y_832_);
v_res_834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_834_, 0, _res.v0);
}
lean_dec(v___y_832_);
lean_dec_ref(v___y_831_);
lean_dec(v___y_830_);
lean_dec_ref(v___y_829_);
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
lean_dec(v___y_826_);
lean_dec_ref(v___y_825_);
lean_dec(v___y_824_);
return v_res_834_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(lean_object* v_msg_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_){
_start:
{
lean_object* v_ref_841_; lean_object* v___y_842_; uint8_t v___y_843_; lean_object* v___x_844_; uint8_t v_tag_845_; 
v_ref_841_ = lean_ctor_get(v___y_838_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0(v_msg_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_);
v___y_842_ = _res.v0;
v___y_843_ = _res.v1;
}
lean_inc(v_ref_841_);
v___x_844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_844_, 0, v_ref_841_);
lean_ctor_set(v___x_844_, 1, v___y_842_);
v_tag_845_ = 1;
struct lean_results_1 _res = {v___x_844_, v_tag_845_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_msg_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_){
_start:
{
lean_object* v_res_852_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(v_msg_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_);
v_res_852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_852_, 0, _res.v0);
}
lean_dec(v___y_850_);
lean_dec_ref(v___y_849_);
lean_dec(v___y_848_);
lean_dec_ref(v___y_847_);
return v_res_852_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_ref_853_, lean_object* v_msg_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_){
_start:
{
lean_object* v_toCold_865_; lean_object* v_currRecDepth_866_; lean_object* v_ref_867_; uint16_t v_optionFlags_868_; uint8_t v_suppressElabErrors_869_; uint8_t v_checkDeprecated_870_; uint8_t v_isRecordingDeps_871_; lean_object* v_ref_872_; lean_object* v___x_873_; lean_object* v___y_874_; uint8_t v___y_875_; 
v_toCold_865_ = lean_ctor_get(v___y_862_, 0);
v_currRecDepth_866_ = lean_ctor_get(v___y_862_, 1);
v_ref_867_ = lean_ctor_get(v___y_862_, 2);
v_optionFlags_868_ = lean_ctor_get_uint16(v___y_862_, sizeof(void*)*3);
v_suppressElabErrors_869_ = lean_ctor_get_uint8(v___y_862_, sizeof(void*)*3 + 2);
v_checkDeprecated_870_ = lean_ctor_get_uint8(v___y_862_, sizeof(void*)*3 + 3);
v_isRecordingDeps_871_ = lean_ctor_get_uint8(v___y_862_, sizeof(void*)*3 + 4);
v_ref_872_ = l_Lean_replaceRef(v_ref_853_, v_ref_867_);
lean_inc(v_currRecDepth_866_);
lean_inc_ref(v_toCold_865_);
v___x_873_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_873_, 0, v_toCold_865_);
lean_ctor_set(v___x_873_, 1, v_currRecDepth_866_);
lean_ctor_set(v___x_873_, 2, v_ref_872_);
lean_ctor_set_uint16(v___x_873_, sizeof(void*)*3, v_optionFlags_868_);
lean_ctor_set_uint8(v___x_873_, sizeof(void*)*3 + 2, v_suppressElabErrors_869_);
lean_ctor_set_uint8(v___x_873_, sizeof(void*)*3 + 3, v_checkDeprecated_870_);
lean_ctor_set_uint8(v___x_873_, sizeof(void*)*3 + 4, v_isRecordingDeps_871_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(v_msg_854_, v___y_860_, v___y_861_, v___x_873_, v___y_863_);
v___y_874_ = _res.v0;
v___y_875_ = _res.v1;
}
lean_dec_ref_known(v___x_873_, 3);
struct lean_results_1 _res = {v___y_874_, v___y_875_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_ref_876_, lean_object* v_msg_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_){
_start:
{
lean_object* v_res_888_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_876_, v_msg_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_);
v_res_888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_888_, 0, _res.v0);
}
lean_dec(v___y_886_);
lean_dec_ref(v___y_885_);
lean_dec(v___y_884_);
lean_dec_ref(v___y_883_);
lean_dec(v___y_882_);
lean_dec_ref(v___y_881_);
lean_dec(v___y_880_);
lean_dec_ref(v___y_879_);
lean_dec(v___y_878_);
lean_dec(v_ref_876_);
return v_res_888_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_ref_889_, lean_object* v_msg_890_, lean_object* v_declHint_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_){
_start:
{
lean_object* v___y_902_; uint8_t v___y_903_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3(v_msg_890_, v_declHint_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_);
v___y_902_ = _res.v0;
v___y_903_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_889_, v___y_902_, v___y_892_, v___y_893_, v___y_894_, v___y_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_ref_906_, lean_object* v_msg_907_, lean_object* v_declHint_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_){
_start:
{
lean_object* v_res_919_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_906_, v_msg_907_, v_declHint_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
v_res_919_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_919_, 0, _res.v0);
}
lean_dec(v___y_917_);
lean_dec_ref(v___y_916_);
lean_dec(v___y_915_);
lean_dec_ref(v___y_914_);
lean_dec(v___y_913_);
lean_dec_ref(v___y_912_);
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v___y_909_);
lean_dec(v_ref_906_);
return v_res_919_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; 
v___x_921_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__0));
v___x_922_ = l_Lean_stringToMessageData(v___x_921_);
return v___x_922_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_924_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__2));
v___x_925_ = l_Lean_stringToMessageData(v___x_924_);
return v___x_925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_926_, lean_object* v_constName_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v___x_938_; uint8_t v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_938_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_939_ = 0;
lean_inc(v_constName_927_);
v___x_940_ = l_Lean_MessageData_ofConstName(v_constName_927_, v___x_939_);
v___x_941_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_941_, 0, v___x_938_);
lean_ctor_set(v___x_941_, 1, v___x_940_);
v___x_942_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___closed__3);
v___x_943_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_943_, 0, v___x_941_);
lean_ctor_set(v___x_943_, 1, v___x_942_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_926_, v___x_943_, v_constName_927_, v___y_928_, v___y_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_946_, lean_object* v_constName_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_){
_start:
{
lean_object* v_res_958_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg(v_ref_946_, v_constName_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_);
v_res_958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_958_, 0, _res.v0);
}
lean_dec(v___y_956_);
lean_dec_ref(v___y_955_);
lean_dec(v___y_954_);
lean_dec_ref(v___y_953_);
lean_dec(v___y_952_);
lean_dec_ref(v___y_951_);
lean_dec(v___y_950_);
lean_dec_ref(v___y_949_);
lean_dec(v___y_948_);
lean_dec(v_ref_946_);
return v_res_958_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0___redArg(lean_object* v_constName_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_){
_start:
{
lean_object* v_ref_970_; 
v_ref_970_ = lean_ctor_get(v___y_967_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg(v_ref_970_, v_constName_959_, v___y_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0___redArg___boxed(lean_object* v_constName_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_){
_start:
{
lean_object* v_res_984_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0___redArg(v_constName_973_, v___y_974_, v___y_975_, v___y_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_);
v_res_984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_984_, 0, _res.v0);
}
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
lean_dec(v___y_980_);
lean_dec_ref(v___y_979_);
lean_dec(v___y_978_);
lean_dec_ref(v___y_977_);
lean_dec(v___y_976_);
lean_dec_ref(v___y_975_);
lean_dec(v___y_974_);
return v_res_984_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0(lean_object* v_constName_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_){
_start:
{
lean_object* v___x_996_; lean_object* v_env_997_; uint8_t v___x_998_; lean_object* v___x_999_; 
v___x_996_ = lean_st_ref_get(v___y_994_);
v_env_997_ = lean_ctor_get(v___x_996_, 0);
lean_inc_ref(v_env_997_);
lean_dec(v___x_996_);
v___x_998_ = 0;
v___x_999_ = l_Lean_Environment_find_x3f(v_env_997_, v_constName_985_, v___x_998_);
lean_dec_ref(v_env_997_);
if (!lean_is_scalar(v___x_999_))
{
lean_object* v_val_1002_; uint8_t v_tag_1003_; 
lean_dec(v_constName_985_);
v_val_1002_ = lean_ctor_get(v___x_999_, 0);
lean_inc(v_val_1002_);
lean_dec_ref_known(v___x_999_, 1);
v_tag_1003_ = 0;
struct lean_results_1 _res = {v_val_1002_, v_tag_1003_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0___redArg(v_constName_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0___boxed(lean_object* v_constName_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_){
_start:
{
lean_object* v_res_1015_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0(v_constName_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_);
v_res_1015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1015_, 0, _res.v0);
}
lean_dec(v___y_1013_);
lean_dec_ref(v___y_1012_);
lean_dec(v___y_1011_);
lean_dec_ref(v___y_1010_);
lean_dec(v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec(v___y_1007_);
lean_dec_ref(v___y_1006_);
lean_dec(v___y_1005_);
return v_res_1015_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp(lean_object* v_e_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_){
_start:
{
lean_object* v___y_1028_; lean_object* v___y_1029_; uint8_t v___y_1030_; uint8_t v___x_1033_; 
v___x_1033_ = l_Lean_Expr_isApp(v_e_1016_);
if (v___x_1033_ == 0)
{
lean_object* v___x_1034_; uint8_t v_tag_1035_; 
lean_dec_ref(v_e_1016_);
v___x_1034_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1034_, 0, v___x_1033_);
lean_ctor_set_uint8(v___x_1034_, 1, v___x_1033_);
v_tag_1035_ = 0;
struct lean_results_1 _res = {v___x_1034_, v_tag_1035_};
return _res;
}
else
{
lean_object* v_fn_1036_; 
v_fn_1036_ = l_Lean_Expr_getAppFn(v_e_1016_);
switch(lean_ptr_tag(v_fn_1036_))
{
case 4:
{
lean_object* v_declName_1037_; lean_object* v___y_1038_; uint8_t v___y_1039_; 
v_declName_1037_ = lean_ctor_get(v_fn_1036_, 0);
lean_inc(v_declName_1037_);
lean_dec_ref_known(v_fn_1036_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_isCbvOpaque___redArg(v_declName_1037_, v_a_1025_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
uint8_t v___x_1040_; 
v___x_1040_ = lean_unbox(v___y_1038_);
lean_dec(v___y_1038_);
if (v___x_1040_ == 0)
{
lean_object* v___y_1041_; uint8_t v___y_1042_; 
lean_inc_ref(v_e_1016_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialApp(v_e_1016_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
v___y_1041_ = _res.v0;
v___y_1042_ = _res.v1;
}
if (v___y_1042_ == 0)
{
uint8_t v___x_1043_; 
v___x_1043_ = lean_unbox(v___y_1041_);
if (v___x_1043_ == 0)
{
lean_object* v___y_1044_; uint8_t v___y_1045_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0(v_declName_1037_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
v___y_1044_ = _res.v0;
v___y_1045_ = _res.v1;
}
if (v___y_1045_ == 0)
{
lean_object* v___f_1046_; lean_object* v___y_1047_; uint8_t v___y_1048_; 
v___f_1046_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1046_, 0, v___y_1044_);
lean_closure_set(v___f_1046_, 1, v___y_1041_);
lean_inc_ref(v_e_1016_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems(v_e_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
v___y_1047_ = _res.v0;
v___y_1048_ = _res.v1;
}
if (v___y_1048_ == 0)
{
if (lean_obj_tag(v___y_1047_) == 0)
{
uint8_t v_done_1049_; uint8_t v_contextDependent_1050_; lean_object* v___y_1052_; lean_object* v_a_1053_; 
v_done_1049_ = lean_ctor_get_uint8(v___y_1047_, 0);
v_contextDependent_1050_ = lean_ctor_get_uint8(v___y_1047_, 1);
if (v_done_1049_ == 0)
{
lean_object* v___x_1056_; lean_object* v___x_1057_; 
lean_dec_ref_known(v___y_1047_, 0);
v___x_1056_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConstApp___boxed), 11, 0);
lean_inc_ref(v_e_1016_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_guardSimproc(v___f_1046_, v___x_1056_, v_e_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
v___x_1057_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1057_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_1057_) == 0)
{
lean_object* v_a_1058_; 
v_a_1058_ = lean_ctor_get(v___x_1057_, 0);
lean_inc(v_a_1058_);
if (lean_obj_tag(v_a_1058_) == 0)
{
uint8_t v_done_1059_; 
v_done_1059_ = lean_ctor_get_uint8(v_a_1058_, 0);
if (v_done_1059_ == 0)
{
uint8_t v_contextDependent_1060_; lean_object* v___x_1061_; 
lean_dec_ref_known(v___x_1057_, 1);
v_contextDependent_1060_ = lean_ctor_get_uint8(v_a_1058_, 1);
lean_dec_ref_known(v_a_1058_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_reduceRecMatcher(v_e_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
v___x_1061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1061_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_1061_) == 0)
{
lean_object* v_a_1062_; uint8_t v___y_1064_; 
v_a_1062_ = lean_ctor_get(v___x_1061_, 0);
lean_inc(v_a_1062_);
if (v_contextDependent_1060_ == 0)
{
v___y_1052_ = v___x_1061_;
v_a_1053_ = v_a_1062_;
goto v___jp_1051_;
}
else
{
if (lean_obj_tag(v_a_1062_) == 0)
{
uint8_t v_contextDependent_1074_; 
v_contextDependent_1074_ = lean_ctor_get_uint8(v_a_1062_, 1);
v___y_1064_ = v_contextDependent_1074_;
goto v___jp_1063_;
}
else
{
uint8_t v_contextDependent_1075_; 
v_contextDependent_1075_ = lean_ctor_get_uint8(v_a_1062_, sizeof(void*)*2 + 1);
v___y_1064_ = v_contextDependent_1075_;
goto v___jp_1063_;
}
}
v___jp_1063_:
{
if (v___y_1064_ == 0)
{
lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1072_; 
v_isSharedCheck_1072_ = !lean_is_exclusive(v___x_1061_);
if (v_isSharedCheck_1072_ == 0)
{
lean_object* v_unused_1073_; 
v_unused_1073_ = lean_ctor_get(v___x_1061_, 0);
lean_dec(v_unused_1073_);
v___x_1066_ = v___x_1061_;
v_isShared_1067_ = v_isSharedCheck_1072_;
goto v_resetjp_1065_;
}
else
{
lean_dec(v___x_1061_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1072_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v___x_1068_; lean_object* v___x_1070_; 
v___x_1068_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_1062_);
lean_inc_ref(v___x_1068_);
if (v_isShared_1067_ == 0)
{
lean_ctor_set(v___x_1066_, 0, v___x_1068_);
v___x_1070_ = v___x_1066_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v___x_1068_);
v___x_1070_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
v___y_1052_ = v___x_1070_;
v_a_1053_ = v___x_1068_;
goto v___jp_1051_;
}
}
}
else
{
v___y_1052_ = v___x_1061_;
v_a_1053_ = v_a_1062_;
goto v___jp_1051_;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1061_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1061_);
lean_dec_ref(v___x_1061_);
return _res;
}
}
else
{
lean_dec_ref(v_e_1016_);
v___y_1052_ = v___x_1057_;
v_a_1053_ = v_a_1058_;
goto v___jp_1051_;
}
}
else
{
lean_dec_ref(v_e_1016_);
v___y_1052_ = v___x_1057_;
v_a_1053_ = v_a_1058_;
goto v___jp_1051_;
}
}
else
{
lean_dec_ref(v_e_1016_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1057_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1057_);
lean_dec_ref(v___x_1057_);
return _res;
}
}
else
{
lean_dec_ref(v___f_1046_);
lean_dec_ref(v_e_1016_);
struct lean_results_1 _res = {v___y_1047_, v___y_1048_};
return _res;
}
v___jp_1051_:
{
if (v_contextDependent_1050_ == 0)
{
lean_dec_ref(v_a_1053_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1052_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1052_);
lean_dec_ref(v___y_1052_);
return _res;
}
else
{
if (lean_ptr_tag(v_a_1053_) == 0)
{
uint8_t v_contextDependent_1054_; 
v_contextDependent_1054_ = lean_ctor_get_uint8(v_a_1053_, 1);
v___y_1028_ = v___y_1052_;
v___y_1029_ = v_a_1053_;
v___y_1030_ = v_contextDependent_1054_;
goto v___jp_1027_;
}
else
{
uint8_t v_contextDependent_1055_; 
v_contextDependent_1055_ = lean_ctor_get_uint8(v_a_1053_, sizeof(void*)*2 + 1);
v___y_1028_ = v___y_1052_;
v___y_1029_ = v_a_1053_;
v___y_1030_ = v_contextDependent_1055_;
goto v___jp_1027_;
}
}
}
}
else
{
lean_dec_ref(v___f_1046_);
lean_dec_ref(v_e_1016_);
struct lean_results_1 _res = {v___y_1047_, v___y_1048_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1046_);
lean_dec_ref(v_e_1016_);
struct lean_results_1 _res = {v___y_1047_, v___y_1048_};
return _res;
}
}
else
{
uint8_t v_tag_1076_; 
lean_dec(v___y_1041_);
lean_dec_ref(v_e_1016_);
v_tag_1076_ = 1;
struct lean_results_1 _res = {v___y_1044_, v_tag_1076_};
return _res;
}
}
else
{
lean_object* v___y_1077_; uint8_t v___y_1078_; 
lean_dec(v___y_1041_);
lean_dec(v_declName_1037_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems(v_e_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
v___y_1077_ = _res.v0;
v___y_1078_ = _res.v1;
}
if (v___y_1078_ == 0)
{
lean_object* v___x_1079_; uint8_t v_tag_1080_; 
v___x_1079_ = l_Lean_Meta_Tactic_Cbv_markAsDoneIfFailed(v___y_1077_);
v_tag_1080_ = 0;
struct lean_results_1 _res = {v___x_1079_, v_tag_1080_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1077_, v___y_1078_};
return _res;
}
}
}
else
{
uint8_t v_tag_1081_; 
lean_dec(v_declName_1037_);
lean_dec_ref(v_e_1016_);
v_tag_1081_ = 1;
struct lean_results_1 _res = {v___y_1041_, v_tag_1081_};
return _res;
}
}
else
{
lean_object* v___y_1082_; uint8_t v___y_1083_; 
lean_dec(v_declName_1037_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems(v_e_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
v___y_1082_ = _res.v0;
v___y_1083_ = _res.v1;
}
if (v___y_1083_ == 0)
{
lean_object* v___x_1084_; uint8_t v_tag_1085_; 
v___x_1084_ = l_Lean_Meta_Tactic_Cbv_markAsDoneIfFailed(v___y_1082_);
v_tag_1085_ = 0;
struct lean_results_1 _res = {v___x_1084_, v_tag_1085_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1082_, v___y_1083_};
return _res;
}
}
}
else
{
uint8_t v_tag_1086_; 
lean_dec(v_declName_1037_);
lean_dec_ref(v_e_1016_);
v_tag_1086_ = 1;
struct lean_results_1 _res = {v___y_1038_, v_tag_1086_};
return _res;
}
}
case 6:
{
lean_object* v___y_1087_; uint8_t v___y_1088_; 
lean_dec_ref_known(v_fn_1036_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_beta___redArg(v_e_1016_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
v___y_1087_ = _res.v0;
v___y_1088_ = _res.v1;
}
lean_dec_ref(v_e_1016_);
struct lean_results_1 _res = {v___y_1087_, v___y_1088_};
return _res;
}
default: 
{
lean_object* v___x_1089_; uint8_t v_tag_1090_; 
lean_dec_ref(v_fn_1036_);
lean_dec_ref(v_e_1016_);
v___x_1089_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_1090_ = 0;
struct lean_results_1 _res = {v___x_1089_, v_tag_1090_};
return _res;
}
}
}
v___jp_1027_:
{
if (v___y_1030_ == 0)
{
lean_object* v___x_1031_; uint8_t v_tag_1032_; 
lean_dec_ref(v___y_1028_);
v___x_1031_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_1029_);
v_tag_1032_ = 0;
struct lean_results_1 _res = {v___x_1031_, v_tag_1032_};
return _res;
}
else
{
lean_dec_ref(v___y_1029_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1028_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1028_);
lean_dec_ref(v___y_1028_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp___boxed(lean_object* v_e_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_){
_start:
{
lean_object* v_res_1102_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp(v_e_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_);
v_res_1102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1102_, 0, _res.v0);
}
lean_dec(v_a_1100_);
lean_dec_ref(v_a_1099_);
lean_dec(v_a_1098_);
lean_dec_ref(v_a_1097_);
lean_dec(v_a_1096_);
lean_dec_ref(v_a_1095_);
lean_dec(v_a_1094_);
lean_dec_ref(v_a_1093_);
lean_dec(v_a_1092_);
return v_res_1102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0(lean_object* v_00_u03b1_1103_, lean_object* v_constName_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0___redArg(v_constName_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1117_, lean_object* v_constName_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
lean_object* v_res_1129_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0(v_00_u03b1_1117_, v_constName_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_);
v_res_1129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1129_, 0, _res.v0);
}
lean_dec(v___y_1127_);
lean_dec_ref(v___y_1126_);
lean_dec(v___y_1125_);
lean_dec_ref(v___y_1124_);
lean_dec(v___y_1123_);
lean_dec_ref(v___y_1122_);
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
lean_dec(v___y_1119_);
return v_res_1129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1130_, lean_object* v_ref_1131_, lean_object* v_constName_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___redArg(v_ref_1131_, v_constName_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1145_, lean_object* v_ref_1146_, lean_object* v_constName_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v_res_1158_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1(v_00_u03b1_1145_, v_ref_1146_, v_constName_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_);
v_res_1158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1158_, 0, _res.v0);
}
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
lean_dec(v___y_1154_);
lean_dec_ref(v___y_1153_);
lean_dec(v___y_1152_);
lean_dec_ref(v___y_1151_);
lean_dec(v___y_1150_);
lean_dec_ref(v___y_1149_);
lean_dec(v___y_1148_);
lean_dec(v_ref_1146_);
return v_res_1158_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_1159_, lean_object* v_ref_1160_, lean_object* v_msg_1161_, lean_object* v_declHint_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_1160_, v_msg_1161_, v_declHint_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1175_, lean_object* v_ref_1176_, lean_object* v_msg_1177_, lean_object* v_declHint_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_){
_start:
{
lean_object* v_res_1189_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_1175_, v_ref_1176_, v_msg_1177_, v_declHint_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_);
v_res_1189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1189_, 0, _res.v0);
}
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v___y_1179_);
lean_dec(v_ref_1176_);
return v_res_1189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(lean_object* v_msg_1190_, lean_object* v_declHint_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(v_msg_1190_, v_declHint_1191_, v___y_1200_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___boxed(lean_object* v_msg_1204_, lean_object* v_declHint_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_){
_start:
{
lean_object* v_res_1216_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(v_msg_1204_, v_declHint_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_);
v_res_1216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1216_, 0, _res.v0);
}
lean_dec(v___y_1214_);
lean_dec_ref(v___y_1213_);
lean_dec(v___y_1212_);
lean_dec_ref(v___y_1211_);
lean_dec(v___y_1210_);
lean_dec_ref(v___y_1209_);
lean_dec(v___y_1208_);
lean_dec_ref(v___y_1207_);
lean_dec(v___y_1206_);
return v_res_1216_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b1_1217_, lean_object* v_ref_1218_, lean_object* v_msg_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_1218_, v_msg_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b1_1232_, lean_object* v_ref_1233_, lean_object* v_msg_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_){
_start:
{
lean_object* v_res_1245_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4(v_00_u03b1_1232_, v_ref_1233_, v_msg_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_);
v_res_1245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1245_, 0, _res.v0);
}
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
lean_dec(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec(v___y_1235_);
lean_dec(v_ref_1233_);
return v_res_1245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6(lean_object* v_00_u03b1_1246_, lean_object* v_msg_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(v_msg_1247_, v___y_1253_, v___y_1254_, v___y_1255_, v___y_1256_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1260_, lean_object* v_msg_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_){
_start:
{
lean_object* v_res_1272_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6(v_00_u03b1_1260_, v_msg_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_);
v_res_1272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1272_, 0, _res.v0);
}
lean_dec(v___y_1270_);
lean_dec_ref(v___y_1269_);
lean_dec(v___y_1268_);
lean_dec_ref(v___y_1267_);
lean_dec(v___y_1266_);
lean_dec_ref(v___y_1265_);
lean_dec(v___y_1264_);
lean_dec_ref(v___y_1263_);
lean_dec(v___y_1262_);
return v_res_1272_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleOpaqueConst(lean_object* v_e_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_){
_start:
{
if (lean_ptr_tag(v_e_1273_) == 4)
{
lean_object* v_declName_1284_; lean_object* v___y_1285_; uint8_t v___y_1286_; 
v_declName_1284_ = lean_ctor_get(v_e_1273_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_isCbvOpaque___redArg(v_declName_1284_, v_a_1282_);
v___y_1285_ = _res.v0;
v___y_1286_ = _res.v1;
}
if (v___y_1286_ == 0)
{
uint8_t v___x_1287_; 
v___x_1287_ = lean_unbox(v___y_1285_);
if (v___x_1287_ == 0)
{
lean_object* v___x_1288_; uint8_t v___x_1289_; uint8_t v___x_1290_; uint8_t v_tag_1291_; 
lean_dec_ref_known(v_e_1273_, 2);
v___x_1288_ = lean_alloc_ctor(0, 0, 2);
v___x_1289_ = lean_unbox(v___y_1285_);
lean_ctor_set_uint8(v___x_1288_, 0, v___x_1289_);
v___x_1290_ = lean_unbox(v___y_1285_);
lean_dec(v___y_1285_);
lean_ctor_set_uint8(v___x_1288_, 1, v___x_1290_);
v_tag_1291_ = 0;
struct lean_results_1 _res = {v___x_1288_, v_tag_1291_};
return _res;
}
else
{
lean_object* v___y_1292_; uint8_t v___y_1293_; 
lean_dec(v___y_1285_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems(v_e_1273_, v_a_1274_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_);
v___y_1292_ = _res.v0;
v___y_1293_ = _res.v1;
}
if (v___y_1293_ == 0)
{
lean_object* v___x_1294_; uint8_t v_tag_1295_; 
v___x_1294_ = l_Lean_Meta_Tactic_Cbv_markAsDoneIfFailed(v___y_1292_);
v_tag_1295_ = 0;
struct lean_results_1 _res = {v___x_1294_, v_tag_1295_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1292_, v___y_1293_};
return _res;
}
}
}
else
{
uint8_t v_tag_1296_; 
lean_dec_ref_known(v_e_1273_, 2);
v_tag_1296_ = 1;
struct lean_results_1 _res = {v___y_1285_, v_tag_1296_};
return _res;
}
}
else
{
lean_object* v___x_1297_; uint8_t v_tag_1298_; 
lean_dec_ref(v_e_1273_);
v___x_1297_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_1298_ = 0;
struct lean_results_1 _res = {v___x_1297_, v_tag_1298_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleOpaqueConst___boxed(lean_object* v_e_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_){
_start:
{
lean_object* v_res_1310_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleOpaqueConst(v_e_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_);
v_res_1310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1310_, 0, _res.v0);
}
lean_dec(v_a_1308_);
lean_dec_ref(v_a_1307_);
lean_dec(v_a_1306_);
lean_dec_ref(v_a_1305_);
lean_dec(v_a_1304_);
lean_dec_ref(v_a_1303_);
lean_dec(v_a_1302_);
lean_dec_ref(v_a_1301_);
lean_dec(v_a_1300_);
return v_res_1310_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3(void){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1319_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2));
v___x_1320_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__4));
v___x_1321_ = l_Lean_Name_append(v___x_1320_, v___x_1319_);
return v___x_1321_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__5(void){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1323_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__4));
v___x_1324_ = l_Lean_stringToMessageData(v___x_1323_);
return v___x_1324_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__7(void){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1326_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__6));
v___x_1327_ = l_Lean_stringToMessageData(v___x_1326_);
return v___x_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg(lean_object* v_e_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_){
_start:
{
lean_object* v___x_1336_; 
lean_inc_ref(v_e_1328_);
v___x_1336_ = l_Lean_Expr_rawNatLit_x3f(v_e_1328_);
if (lean_obj_tag(v___x_1336_) == 1)
{
lean_object* v_val_1337_; lean_object* v___x_1338_; lean_object* v___y_1339_; uint8_t v___y_1340_; 
v_val_1337_ = lean_ctor_get(v___x_1336_, 0);
lean_inc(v_val_1337_);
lean_dec_ref_known(v___x_1336_, 1);
v___x_1338_ = l_Lean_mkNatLit(v_val_1337_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1338_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_);
v___y_1339_ = _res.v0;
v___y_1340_ = _res.v1;
}
if (v___y_1340_ == 0)
{
lean_object* v___y_1342_; lean_object* v___y_1343_; lean_object* v___y_1344_; lean_object* v___y_1345_; lean_object* v___y_1346_; lean_object* v___y_1347_; lean_object* v_toCold_1354_; lean_object* v_options_1355_; uint8_t v_hasTrace_1356_; 
v_toCold_1354_ = lean_ctor_get(v_a_1333_, 0);
v_options_1355_ = lean_ctor_get(v_toCold_1354_, 2);
v_hasTrace_1356_ = lean_ctor_get_uint8(v_options_1355_, sizeof(void*)*1);
if (v_hasTrace_1356_ == 0)
{
v___y_1342_ = v_a_1329_;
v___y_1343_ = v_a_1330_;
v___y_1344_ = v_a_1331_;
v___y_1345_ = v_a_1332_;
v___y_1346_ = v_a_1333_;
v___y_1347_ = v_a_1334_;
goto v___jp_1341_;
}
else
{
lean_object* v_inheritedTraceOptions_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; uint8_t v___x_1360_; 
v_inheritedTraceOptions_1357_ = lean_ctor_get(v_toCold_1354_, 11);
v___x_1358_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2));
v___x_1359_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3);
v___x_1360_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1357_, v_options_1355_, v___x_1359_);
if (v___x_1360_ == 0)
{
v___y_1342_ = v_a_1329_;
v___y_1343_ = v_a_1330_;
v___y_1344_ = v_a_1331_;
v___y_1345_ = v_a_1332_;
v___y_1346_ = v_a_1333_;
v___y_1347_ = v_a_1334_;
goto v___jp_1341_;
}
else
{
lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___y_1368_; uint8_t v___y_1369_; 
v___x_1361_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__5, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__5_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__5);
lean_inc_ref(v_e_1328_);
v___x_1362_ = l_Lean_MessageData_ofExpr(v_e_1328_);
v___x_1363_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1361_);
lean_ctor_set(v___x_1363_, 1, v___x_1362_);
v___x_1364_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__7, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__7_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__7);
v___x_1365_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1365_, 0, v___x_1363_);
lean_ctor_set(v___x_1365_, 1, v___x_1364_);
lean_inc(v___y_1339_);
v___x_1366_ = l_Lean_MessageData_ofExpr(v___y_1339_);
v___x_1367_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1367_, 0, v___x_1365_);
lean_ctor_set(v___x_1367_, 1, v___x_1366_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg(v___x_1358_, v___x_1367_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_);
v___y_1368_ = _res.v0;
v___y_1369_ = _res.v1;
}
if (v___y_1369_ == 0)
{
lean_dec(v___y_1368_);
v___y_1342_ = v_a_1329_;
v___y_1343_ = v_a_1330_;
v___y_1344_ = v_a_1331_;
v___y_1345_ = v_a_1332_;
v___y_1346_ = v_a_1333_;
v___y_1347_ = v_a_1334_;
goto v___jp_1341_;
}
else
{
uint8_t v_tag_1370_; 
lean_dec(v___y_1339_);
lean_dec_ref(v_e_1328_);
v_tag_1370_ = 1;
struct lean_results_1 _res = {v___y_1368_, v_tag_1370_};
return _res;
}
}
}
v___jp_1341_:
{
lean_object* v___y_1348_; uint8_t v___y_1349_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v_e_1328_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
uint8_t v___x_1350_; lean_object* v___x_1351_; uint8_t v_tag_1352_; 
v___x_1350_ = 0;
v___x_1351_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_1351_, 0, v___y_1339_);
lean_ctor_set(v___x_1351_, 1, v___y_1348_);
lean_ctor_set_uint8(v___x_1351_, sizeof(void*)*2, v___x_1350_);
lean_ctor_set_uint8(v___x_1351_, sizeof(void*)*2 + 1, v___x_1350_);
v_tag_1352_ = 0;
struct lean_results_1 _res = {v___x_1351_, v_tag_1352_};
return _res;
}
else
{
uint8_t v_tag_1353_; 
lean_dec(v___y_1339_);
v_tag_1353_ = 1;
struct lean_results_1 _res = {v___y_1348_, v_tag_1353_};
return _res;
}
}
}
else
{
uint8_t v_tag_1371_; 
lean_dec_ref(v_e_1328_);
v_tag_1371_ = 1;
struct lean_results_1 _res = {v___y_1339_, v_tag_1371_};
return _res;
}
}
else
{
lean_object* v___x_1372_; uint8_t v_tag_1373_; 
lean_dec(v___x_1336_);
lean_dec_ref(v_e_1328_);
v___x_1372_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_1373_ = 0;
struct lean_results_1 _res = {v___x_1372_, v_tag_1373_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___boxed(lean_object* v_e_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_){
_start:
{
lean_object* v_res_1382_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg(v_e_1374_, v_a_1375_, v_a_1376_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_);
v_res_1382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1382_, 0, _res.v0);
}
lean_dec(v_a_1380_);
lean_dec_ref(v_a_1379_);
lean_dec(v_a_1378_);
lean_dec_ref(v_a_1377_);
lean_dec(v_a_1376_);
lean_dec_ref(v_a_1375_);
return v_res_1382_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit(lean_object* v_e_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_){
_start:
{
return l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg(v_e_1383_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___boxed(lean_object* v_e_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_){
_start:
{
lean_object* v_res_1407_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit(v_e_1396_, v_a_1397_, v_a_1398_, v_a_1399_, v_a_1400_, v_a_1401_, v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_);
v_res_1407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1407_, 0, _res.v0);
}
lean_dec(v_a_1405_);
lean_dec_ref(v_a_1404_);
lean_dec(v_a_1403_);
lean_dec_ref(v_a_1402_);
lean_dec(v_a_1401_);
lean_dec_ref(v_a_1400_);
lean_dec(v_a_1399_);
lean_dec_ref(v_a_1398_);
lean_dec(v_a_1397_);
return v_res_1407_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_peelProjSpine(lean_object* v_e_1408_, lean_object* v_acc_1409_){
_start:
{
if (lean_ptr_tag(v_e_1408_) == 11)
{
lean_object* v_struct_1410_; lean_object* v___x_1411_; 
v_struct_1410_ = lean_ctor_get(v_e_1408_, 2);
lean_inc_ref(v_struct_1410_);
v___x_1411_ = lean_array_push(v_acc_1409_, v_e_1408_);
v_e_1408_ = v_struct_1410_;
v_acc_1409_ = v___x_1411_;
goto _start;
}
else
{
lean_object* v___x_1413_; 
v___x_1413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1413_, 0, v_acc_1409_);
lean_ctor_set(v___x_1413_, 1, v_e_1408_);
return v___x_1413_;
}
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1414_; 
v___x_1414_ = l_Lean_Meta_Sym_Simp_instInhabitedSimpM___redArg();
return v___x_1414_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0(lean_object* v_msg_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
lean_object* v___x_1426_; lean_object* v___x_18933__overap_1427_; lean_object* v___x_1428_; 
v___x_1426_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0___closed__0);
v___x_18933__overap_1427_ = lean_panic_fn_borrowed(v___x_1426_, v_msg_1415_);
lean_inc(v___y_1424_);
lean_inc_ref(v___y_1423_);
lean_inc(v___y_1422_);
lean_inc_ref(v___y_1421_);
lean_inc(v___y_1420_);
lean_inc_ref(v___y_1419_);
lean_inc(v___y_1418_);
lean_inc_ref(v___y_1417_);
lean_inc(v___y_1416_);
v___x_1428_ = lean_apply_10(v___x_18933__overap_1427_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1428_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1428_);
lean_dec_ref(v___x_1428_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0___boxed(lean_object* v_msg_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_){
_start:
{
lean_object* v_res_1440_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0(v_msg_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_);
v_res_1440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1440_, 0, _res.v0);
}
lean_dec(v___y_1438_);
lean_dec_ref(v___y_1437_);
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
lean_dec_ref(v___y_1431_);
lean_dec(v___y_1430_);
return v_res_1440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg(lean_object* v_structName_1441_, lean_object* v_idx_1442_, lean_object* v_struct_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v___y_1452_; lean_object* v___x_1456_; uint8_t v_debug_1457_; 
v___x_1456_ = lean_st_ref_get(v___y_1445_);
v_debug_1457_ = lean_ctor_get_uint8(v___x_1456_, sizeof(void*)*13);
lean_dec(v___x_1456_);
if (v_debug_1457_ == 0)
{
v___y_1452_ = v___y_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___y_1458_; uint8_t v___y_1459_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_struct_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v___y_1458_ = _res.v0;
v___y_1459_ = _res.v1;
}
if (v___y_1459_ == 0)
{
lean_dec(v___y_1458_);
v___y_1452_ = v___y_1445_;
goto v___jp_1451_;
}
else
{
uint8_t v_tag_1460_; 
lean_dec_ref(v_struct_1443_);
lean_dec(v_idx_1442_);
lean_dec(v_structName_1441_);
v_tag_1460_ = 1;
struct lean_results_1 _res = {v___y_1458_, v_tag_1460_};
return _res;
}
}
v___jp_1451_:
{
lean_object* v___x_1453_; 
v___x_1453_ = l_Lean_Expr_proj___override(v_structName_1441_, v_idx_1442_, v_struct_1443_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_1453_, v___y_1452_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg___boxed(lean_object* v_structName_1461_, lean_object* v_idx_1462_, lean_object* v_struct_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
lean_object* v_res_1471_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg(v_structName_1461_, v_idx_1462_, v_struct_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
v_res_1471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1471_, 0, _res.v0);
}
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec_ref(v___y_1466_);
lean_dec(v___y_1465_);
lean_dec_ref(v___y_1464_);
return v_res_1471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1(lean_object* v_structName_1472_, lean_object* v_idx_1473_, lean_object* v_struct_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg(v_structName_1472_, v_idx_1473_, v_struct_1474_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___boxed(lean_object* v_structName_1487_, lean_object* v_idx_1488_, lean_object* v_struct_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_){
_start:
{
lean_object* v_res_1500_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1(v_structName_1487_, v_idx_1488_, v_struct_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
v_res_1500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1500_, 0, _res.v0);
}
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
lean_dec(v___y_1492_);
lean_dec_ref(v___y_1491_);
lean_dec(v___y_1490_);
return v_res_1500_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = l_instMonadEIO___redArg();
return v___x_1501_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2(lean_object* v_msg_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v_toApplicative_1519_; lean_object* v___x_1521_; uint8_t v_isShared_1522_; uint8_t v_isSharedCheck_1585_; 
v___x_1517_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__0);
v___x_1518_ = l_StateRefT_x27_instMonad___redArg(v___x_1517_);
v_toApplicative_1519_ = lean_ctor_get(v___x_1518_, 0);
v_isSharedCheck_1585_ = !lean_is_exclusive(v___x_1518_);
if (v_isSharedCheck_1585_ == 0)
{
lean_object* v_unused_1586_; 
v_unused_1586_ = lean_ctor_get(v___x_1518_, 1);
lean_dec(v_unused_1586_);
v___x_1521_ = v___x_1518_;
v_isShared_1522_ = v_isSharedCheck_1585_;
goto v_resetjp_1520_;
}
else
{
lean_inc(v_toApplicative_1519_);
lean_dec(v___x_1518_);
v___x_1521_ = lean_box(0);
v_isShared_1522_ = v_isSharedCheck_1585_;
goto v_resetjp_1520_;
}
v_resetjp_1520_:
{
lean_object* v_toFunctor_1523_; lean_object* v_toSeq_1524_; lean_object* v_toSeqLeft_1525_; lean_object* v_toSeqRight_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1583_; 
v_toFunctor_1523_ = lean_ctor_get(v_toApplicative_1519_, 0);
v_toSeq_1524_ = lean_ctor_get(v_toApplicative_1519_, 2);
v_toSeqLeft_1525_ = lean_ctor_get(v_toApplicative_1519_, 3);
v_toSeqRight_1526_ = lean_ctor_get(v_toApplicative_1519_, 4);
v_isSharedCheck_1583_ = !lean_is_exclusive(v_toApplicative_1519_);
if (v_isSharedCheck_1583_ == 0)
{
lean_object* v_unused_1584_; 
v_unused_1584_ = lean_ctor_get(v_toApplicative_1519_, 1);
lean_dec(v_unused_1584_);
v___x_1528_ = v_toApplicative_1519_;
v_isShared_1529_ = v_isSharedCheck_1583_;
goto v_resetjp_1527_;
}
else
{
lean_inc(v_toSeqRight_1526_);
lean_inc(v_toSeqLeft_1525_);
lean_inc(v_toSeq_1524_);
lean_inc(v_toFunctor_1523_);
lean_dec(v_toApplicative_1519_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1583_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
lean_object* v___f_1530_; lean_object* v___f_1531_; lean_object* v___f_1532_; lean_object* v___f_1533_; lean_object* v___x_1534_; lean_object* v___f_1535_; lean_object* v___f_1536_; lean_object* v___f_1537_; lean_object* v___x_1539_; 
v___f_1530_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__1));
v___f_1531_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__2));
lean_inc_ref(v_toFunctor_1523_);
v___f_1532_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1532_, 0, v_toFunctor_1523_);
v___f_1533_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1533_, 0, v_toFunctor_1523_);
v___x_1534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1534_, 0, v___f_1532_);
lean_ctor_set(v___x_1534_, 1, v___f_1533_);
v___f_1535_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1535_, 0, v_toSeqRight_1526_);
v___f_1536_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1536_, 0, v_toSeqLeft_1525_);
v___f_1537_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1537_, 0, v_toSeq_1524_);
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 4, v___f_1535_);
lean_ctor_set(v___x_1528_, 3, v___f_1536_);
lean_ctor_set(v___x_1528_, 2, v___f_1537_);
lean_ctor_set(v___x_1528_, 1, v___f_1530_);
lean_ctor_set(v___x_1528_, 0, v___x_1534_);
v___x_1539_ = v___x_1528_;
goto v_reusejp_1538_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v___x_1534_);
lean_ctor_set(v_reuseFailAlloc_1582_, 1, v___f_1530_);
lean_ctor_set(v_reuseFailAlloc_1582_, 2, v___f_1537_);
lean_ctor_set(v_reuseFailAlloc_1582_, 3, v___f_1536_);
lean_ctor_set(v_reuseFailAlloc_1582_, 4, v___f_1535_);
v___x_1539_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1538_;
}
v_reusejp_1538_:
{
lean_object* v___x_1541_; 
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 1, v___f_1531_);
lean_ctor_set(v___x_1521_, 0, v___x_1539_);
v___x_1541_ = v___x_1521_;
goto v_reusejp_1540_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v___x_1539_);
lean_ctor_set(v_reuseFailAlloc_1581_, 1, v___f_1531_);
v___x_1541_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1540_;
}
v_reusejp_1540_:
{
lean_object* v___x_1542_; lean_object* v_toApplicative_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1579_; 
v___x_1542_ = l_StateRefT_x27_instMonad___redArg(v___x_1541_);
v_toApplicative_1543_ = lean_ctor_get(v___x_1542_, 0);
v_isSharedCheck_1579_ = !lean_is_exclusive(v___x_1542_);
if (v_isSharedCheck_1579_ == 0)
{
lean_object* v_unused_1580_; 
v_unused_1580_ = lean_ctor_get(v___x_1542_, 1);
lean_dec(v_unused_1580_);
v___x_1545_ = v___x_1542_;
v_isShared_1546_ = v_isSharedCheck_1579_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_toApplicative_1543_);
lean_dec(v___x_1542_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1579_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v_toFunctor_1547_; lean_object* v_toSeq_1548_; lean_object* v_toSeqLeft_1549_; lean_object* v_toSeqRight_1550_; lean_object* v___x_1552_; uint8_t v_isShared_1553_; uint8_t v_isSharedCheck_1577_; 
v_toFunctor_1547_ = lean_ctor_get(v_toApplicative_1543_, 0);
v_toSeq_1548_ = lean_ctor_get(v_toApplicative_1543_, 2);
v_toSeqLeft_1549_ = lean_ctor_get(v_toApplicative_1543_, 3);
v_toSeqRight_1550_ = lean_ctor_get(v_toApplicative_1543_, 4);
v_isSharedCheck_1577_ = !lean_is_exclusive(v_toApplicative_1543_);
if (v_isSharedCheck_1577_ == 0)
{
lean_object* v_unused_1578_; 
v_unused_1578_ = lean_ctor_get(v_toApplicative_1543_, 1);
lean_dec(v_unused_1578_);
v___x_1552_ = v_toApplicative_1543_;
v_isShared_1553_ = v_isSharedCheck_1577_;
goto v_resetjp_1551_;
}
else
{
lean_inc(v_toSeqRight_1550_);
lean_inc(v_toSeqLeft_1549_);
lean_inc(v_toSeq_1548_);
lean_inc(v_toFunctor_1547_);
lean_dec(v_toApplicative_1543_);
v___x_1552_ = lean_box(0);
v_isShared_1553_ = v_isSharedCheck_1577_;
goto v_resetjp_1551_;
}
v_resetjp_1551_:
{
lean_object* v___f_1554_; lean_object* v___f_1555_; lean_object* v___f_1556_; lean_object* v___f_1557_; lean_object* v___x_1558_; lean_object* v___f_1559_; lean_object* v___f_1560_; lean_object* v___f_1561_; lean_object* v___x_1563_; 
v___f_1554_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__3));
v___f_1555_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___closed__4));
lean_inc_ref(v_toFunctor_1547_);
v___f_1556_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1556_, 0, v_toFunctor_1547_);
v___f_1557_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1557_, 0, v_toFunctor_1547_);
v___x_1558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1558_, 0, v___f_1556_);
lean_ctor_set(v___x_1558_, 1, v___f_1557_);
v___f_1559_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1559_, 0, v_toSeqRight_1550_);
v___f_1560_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1560_, 0, v_toSeqLeft_1549_);
v___f_1561_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1561_, 0, v_toSeq_1548_);
if (v_isShared_1553_ == 0)
{
lean_ctor_set(v___x_1552_, 4, v___f_1559_);
lean_ctor_set(v___x_1552_, 3, v___f_1560_);
lean_ctor_set(v___x_1552_, 2, v___f_1561_);
lean_ctor_set(v___x_1552_, 1, v___f_1554_);
lean_ctor_set(v___x_1552_, 0, v___x_1558_);
v___x_1563_ = v___x_1552_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v___x_1558_);
lean_ctor_set(v_reuseFailAlloc_1576_, 1, v___f_1554_);
lean_ctor_set(v_reuseFailAlloc_1576_, 2, v___f_1561_);
lean_ctor_set(v_reuseFailAlloc_1576_, 3, v___f_1560_);
lean_ctor_set(v_reuseFailAlloc_1576_, 4, v___f_1559_);
v___x_1563_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
lean_object* v___x_1565_; 
if (v_isShared_1546_ == 0)
{
lean_ctor_set(v___x_1545_, 1, v___f_1555_);
lean_ctor_set(v___x_1545_, 0, v___x_1563_);
v___x_1565_ = v___x_1545_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v___x_1563_);
lean_ctor_set(v_reuseFailAlloc_1575_, 1, v___f_1555_);
v___x_1565_ = v_reuseFailAlloc_1575_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_19926__overap_1573_; lean_object* v___x_1574_; 
v___x_1566_ = l_StateRefT_x27_instMonad___redArg(v___x_1565_);
v___x_1567_ = l_ReaderT_instMonad___redArg(v___x_1566_);
v___x_1568_ = l_StateRefT_x27_instMonad___redArg(v___x_1567_);
v___x_1569_ = l_ReaderT_instMonad___redArg(v___x_1568_);
v___x_1570_ = l_ReaderT_instMonad___redArg(v___x_1569_);
v___x_1571_ = l_Lean_instInhabitedExpr;
v___x_1572_ = l_instInhabitedOfMonad___redArg(v___x_1570_, v___x_1571_);
v___x_19926__overap_1573_ = lean_panic_fn_borrowed(v___x_1572_, v_msg_1506_);
lean_dec(v___x_1572_);
lean_inc(v___y_1515_);
lean_inc_ref(v___y_1514_);
lean_inc(v___y_1513_);
lean_inc_ref(v___y_1512_);
lean_inc(v___y_1511_);
lean_inc_ref(v___y_1510_);
lean_inc(v___y_1509_);
lean_inc_ref(v___y_1508_);
lean_inc(v___y_1507_);
v___x_1574_ = lean_apply_10(v___x_19926__overap_1573_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1574_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1574_);
lean_dec_ref(v___x_1574_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2___boxed(lean_object* v_msg_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
lean_object* v_res_1598_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2(v_msg_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_);
v_res_1598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1598_, 0, _res.v0);
}
lean_dec(v___y_1596_);
lean_dec_ref(v___y_1595_);
lean_dec(v___y_1594_);
lean_dec_ref(v___y_1593_);
lean_dec(v___y_1592_);
lean_dec_ref(v___y_1591_);
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec(v___y_1588_);
return v_res_1598_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__5(lean_object* v_msg_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_){
_start:
{
lean_object* v___x_1610_; lean_object* v___x_21070__overap_1611_; lean_object* v___x_1612_; 
v___x_1610_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0___closed__0);
v___x_21070__overap_1611_ = lean_panic_fn_borrowed(v___x_1610_, v_msg_1599_);
lean_inc(v___y_1608_);
lean_inc_ref(v___y_1607_);
lean_inc(v___y_1606_);
lean_inc_ref(v___y_1605_);
lean_inc(v___y_1604_);
lean_inc_ref(v___y_1603_);
lean_inc(v___y_1602_);
lean_inc_ref(v___y_1601_);
lean_inc(v___y_1600_);
v___x_1612_ = lean_apply_10(v___x_21070__overap_1611_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1612_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1612_);
lean_dec_ref(v___x_1612_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__5___boxed(lean_object* v_msg_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_){
_start:
{
lean_object* v_res_1624_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__5(v_msg_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_);
v_res_1624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1624_, 0, _res.v0);
}
lean_dec(v___y_1622_);
lean_dec_ref(v___y_1621_);
lean_dec(v___y_1620_);
lean_dec_ref(v___y_1619_);
lean_dec(v___y_1618_);
lean_dec_ref(v___y_1617_);
lean_dec(v___y_1616_);
lean_dec_ref(v___y_1615_);
lean_dec(v___y_1614_);
return v_res_1624_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; 
v___x_1628_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__2));
v___x_1629_ = lean_unsigned_to_nat(25u);
v___x_1630_ = lean_unsigned_to_nat(156u);
v___x_1631_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__1));
v___x_1632_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__0));
v___x_1633_ = l_mkPanicMessageWithDecl(v___x_1632_, v___x_1631_, v___x_1630_, v___x_1629_, v___x_1628_);
return v___x_1633_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4(lean_object* v_as_1634_, size_t v_sz_1635_, size_t v_i_1636_, lean_object* v_b_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_){
_start:
{
lean_object* v_a_1649_; lean_object* v___y_1655_; uint8_t v___x_1657_; 
v___x_1657_ = lean_usize_dec_lt(v_i_1636_, v_sz_1635_);
if (v___x_1657_ == 0)
{
uint8_t v_tag_1658_; 
v_tag_1658_ = 0;
struct lean_results_1 _res = {v_b_1637_, v_tag_1658_};
return _res;
}
else
{
lean_object* v_a_1659_; 
v_a_1659_ = lean_array_uget_borrowed(v_as_1634_, v_i_1636_);
if (lean_obj_tag(v_a_1659_) == 11)
{
lean_object* v_typeName_1660_; lean_object* v_idx_1661_; lean_object* v_struct_1662_; size_t v___x_1663_; size_t v___x_1664_; uint8_t v___x_1665_; 
v_typeName_1660_ = lean_ctor_get(v_a_1659_, 0);
v_idx_1661_ = lean_ctor_get(v_a_1659_, 1);
v_struct_1662_ = lean_ctor_get(v_a_1659_, 2);
v___x_1663_ = lean_ptr_addr(v_struct_1662_);
v___x_1664_ = lean_ptr_addr(v_b_1637_);
v___x_1665_ = lean_usize_dec_eq(v___x_1663_, v___x_1664_);
if (v___x_1665_ == 0)
{
lean_object* v___x_1666_; 
lean_inc(v_idx_1661_);
lean_inc(v_typeName_1660_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg(v_typeName_1660_, v_idx_1661_, v_b_1637_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_);
v___x_1666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1666_, 0, _res.v0);
}
v___y_1655_ = v___x_1666_;
goto v___jp_1654_;
}
else
{
lean_dec_ref(v_b_1637_);
lean_inc_ref(v_a_1659_);
v_a_1649_ = v_a_1659_;
goto v___jp_1648_;
}
}
else
{
lean_object* v___x_1667_; lean_object* v___x_1668_; 
lean_dec_ref(v_b_1637_);
v___x_1667_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___closed__3);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__2(v___x_1667_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_);
v___x_1668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1668_, 0, _res.v0);
}
v___y_1655_ = v___x_1668_;
goto v___jp_1654_;
}
}
v___jp_1648_:
{
size_t v___x_1650_; size_t v___x_1651_; 
v___x_1650_ = ((size_t)1ULL);
v___x_1651_ = lean_usize_add(v_i_1636_, v___x_1650_);
v_i_1636_ = v___x_1651_;
v_b_1637_ = v_a_1649_;
goto _start;
}
v___jp_1654_:
{
if (lean_ptr_tag(v___y_1655_) == 0)
{
lean_object* v_a_1656_; 
v_a_1656_ = lean_ctor_get(v___y_1655_, 0);
lean_inc(v_a_1656_);
lean_dec_ref_known(v___y_1655_, 1);
v_a_1649_ = v_a_1656_;
goto v___jp_1648_;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1655_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1655_);
lean_dec_ref(v___y_1655_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4___boxed(lean_object* v_as_1669_, lean_object* v_sz_1670_, lean_object* v_i_1671_, lean_object* v_b_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_){
_start:
{
size_t v_sz_boxed_1683_; size_t v_i_boxed_1684_; lean_object* v_res_1685_; 
v_sz_boxed_1683_ = lean_unbox_usize(v_sz_1670_);
lean_dec(v_sz_1670_);
v_i_boxed_1684_ = lean_unbox_usize(v_i_1671_);
lean_dec(v_i_1671_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4(v_as_1669_, v_sz_boxed_1683_, v_i_boxed_1684_, v_b_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v_res_1685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1685_, 0, _res.v0);
}
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
lean_dec(v___y_1675_);
lean_dec_ref(v___y_1674_);
lean_dec(v___y_1673_);
lean_dec_ref(v_as_1669_);
return v_res_1685_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__3(void){
_start:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1689_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__2));
v___x_1690_ = lean_unsigned_to_nat(36u);
v___x_1691_ = lean_unsigned_to_nat(234u);
v___x_1692_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__1));
v___x_1693_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__0));
v___x_1694_ = l_mkPanicMessageWithDecl(v___x_1693_, v___x_1692_, v___x_1691_, v___x_1690_, v___x_1689_);
return v___x_1694_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3(lean_object* v_as_1695_, size_t v_sz_1696_, size_t v_i_1697_, lean_object* v_b_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_){
_start:
{
lean_object* v_a_1710_; uint8_t v___x_1715_; 
v___x_1715_ = lean_usize_dec_lt(v_i_1697_, v_sz_1696_);
if (v___x_1715_ == 0)
{
uint8_t v_tag_1716_; 
v_tag_1716_ = 0;
struct lean_results_1 _res = {v_b_1698_, v_tag_1716_};
return _res;
}
else
{
lean_object* v_a_1717_; 
v_a_1717_ = lean_array_uget_borrowed(v_as_1695_, v_i_1697_);
if (lean_obj_tag(v_a_1717_) == 11)
{
lean_object* v_typeName_1718_; lean_object* v_idx_1719_; lean_object* v___x_1720_; 
v_typeName_1718_ = lean_ctor_get(v_a_1717_, 0);
v_idx_1719_ = lean_ctor_get(v_a_1717_, 1);
lean_inc(v_idx_1719_);
lean_inc(v_typeName_1718_);
v___x_1720_ = l_Lean_Expr_proj___override(v_typeName_1718_, v_idx_1719_, v_b_1698_);
v_a_1710_ = v___x_1720_;
goto v___jp_1709_;
}
else
{
lean_object* v___x_1721_; lean_object* v___y_1722_; uint8_t v___y_1723_; 
v___x_1721_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__3);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__0(v___x_1721_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_);
v___y_1722_ = _res.v0;
v___y_1723_ = _res.v1;
}
if (v___y_1723_ == 0)
{
lean_dec(v___y_1722_);
v_a_1710_ = v_b_1698_;
goto v___jp_1709_;
}
else
{
uint8_t v_tag_1724_; 
lean_dec_ref(v_b_1698_);
v_tag_1724_ = 1;
struct lean_results_1 _res = {v___y_1722_, v_tag_1724_};
return _res;
}
}
}
v___jp_1709_:
{
size_t v___x_1711_; size_t v___x_1712_; 
v___x_1711_ = ((size_t)1ULL);
v___x_1712_ = lean_usize_add(v_i_1697_, v___x_1711_);
v_i_1697_ = v___x_1712_;
v_b_1698_ = v_a_1710_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___boxed(lean_object* v_as_1725_, lean_object* v_sz_1726_, lean_object* v_i_1727_, lean_object* v_b_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_){
_start:
{
size_t v_sz_boxed_1739_; size_t v_i_boxed_1740_; lean_object* v_res_1741_; 
v_sz_boxed_1739_ = lean_unbox_usize(v_sz_1726_);
lean_dec(v_sz_1726_);
v_i_boxed_1740_ = lean_unbox_usize(v_i_1727_);
lean_dec(v_i_1727_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3(v_as_1725_, v_sz_boxed_1739_, v_i_boxed_1740_, v_b_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_);
v_res_1741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1741_, 0, _res.v0);
}
lean_dec(v___y_1737_);
lean_dec_ref(v___y_1736_);
lean_dec(v___y_1735_);
lean_dec_ref(v___y_1734_);
lean_dec(v___y_1733_);
lean_dec_ref(v___y_1732_);
lean_dec(v___y_1731_);
lean_dec_ref(v___y_1730_);
lean_dec(v___y_1729_);
lean_dec_ref(v_as_1725_);
return v_res_1741_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1(void){
_start:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; 
v___x_1744_ = lean_unsigned_to_nat(0u);
v___x_1745_ = l_Lean_Expr_bvar___override(v___x_1744_);
return v___x_1745_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__6(void){
_start:
{
lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v___x_1752_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__2));
v___x_1753_ = lean_unsigned_to_nat(44u);
v___x_1754_ = lean_unsigned_to_nat(240u);
v___x_1755_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__1));
v___x_1756_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__0));
v___x_1757_ = l_mkPanicMessageWithDecl(v___x_1756_, v___x_1755_, v___x_1754_, v___x_1753_, v___x_1752_);
return v___x_1757_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg(lean_object* v_e_1758_, uint8_t v_cd_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_){
_start:
{
lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v_fst_1772_; lean_object* v_snd_1773_; lean_object* v___x_1775_; uint8_t v_isShared_1776_; uint8_t v_isSharedCheck_1851_; 
v___x_1770_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__0));
lean_inc_ref(v_e_1758_);
v___x_1771_ = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_peelProjSpine(v_e_1758_, v___x_1770_);
v_fst_1772_ = lean_ctor_get(v___x_1771_, 0);
v_snd_1773_ = lean_ctor_get(v___x_1771_, 1);
v_isSharedCheck_1851_ = !lean_is_exclusive(v___x_1771_);
if (v_isSharedCheck_1851_ == 0)
{
v___x_1775_ = v___x_1771_;
v_isShared_1776_ = v_isSharedCheck_1851_;
goto v_resetjp_1774_;
}
else
{
lean_inc(v_snd_1773_);
lean_inc(v_fst_1772_);
lean_dec(v___x_1771_);
v___x_1775_ = lean_box(0);
v_isShared_1776_ = v_isSharedCheck_1851_;
goto v_resetjp_1774_;
}
v_resetjp_1774_:
{
lean_object* v___x_1777_; lean_object* v___x_1778_; uint8_t v___x_1779_; 
v___x_1777_ = lean_array_get_size(v_fst_1772_);
v___x_1778_ = lean_unsigned_to_nat(2u);
v___x_1779_ = lean_nat_dec_lt(v___x_1777_, v___x_1778_);
if (v___x_1779_ == 0)
{
lean_object* v___x_1780_; 
lean_inc(v_snd_1773_);
v___x_1780_ = lean_sym_simp(v_snd_1773_, v_a_1760_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_);
if (lean_ptr_tag(v___x_1780_) == 0)
{
lean_object* v_a_1781_; 
v_a_1781_ = lean_ctor_get(v___x_1780_, 0);
lean_inc(v_a_1781_);
lean_dec_ref_known(v___x_1780_, 1);
if (lean_obj_tag(v_a_1781_) == 1)
{
lean_object* v_e_x27_1782_; lean_object* v_proof_1783_; uint8_t v_contextDependent_1784_; lean_object* v___x_1786_; uint8_t v_isShared_1787_; uint8_t v_isSharedCheck_1841_; 
v_e_x27_1782_ = lean_ctor_get(v_a_1781_, 0);
v_proof_1783_ = lean_ctor_get(v_a_1781_, 1);
v_contextDependent_1784_ = lean_ctor_get_uint8(v_a_1781_, sizeof(void*)*2 + 1);
v_isSharedCheck_1841_ = !lean_is_exclusive(v_a_1781_);
if (v_isSharedCheck_1841_ == 0)
{
v___x_1786_ = v_a_1781_;
v_isShared_1787_ = v_isSharedCheck_1841_;
goto v_resetjp_1785_;
}
else
{
lean_inc(v_proof_1783_);
lean_inc(v_e_x27_1782_);
lean_dec(v_a_1781_);
v___x_1786_ = lean_box(0);
v_isShared_1787_ = v_isSharedCheck_1841_;
goto v_resetjp_1785_;
}
v_resetjp_1785_:
{
uint8_t v___y_1789_; 
if (v_cd_1759_ == 0)
{
v___y_1789_ = v_contextDependent_1784_;
goto v___jp_1788_;
}
else
{
v___y_1789_ = v_cd_1759_;
goto v___jp_1788_;
}
v___jp_1788_:
{
lean_object* v___x_1790_; lean_object* v___x_1791_; size_t v_sz_1792_; size_t v___x_1793_; lean_object* v___y_1794_; uint8_t v___y_1795_; 
v___x_1790_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1);
v___x_1791_ = l_Array_reverse___redArg(v_fst_1772_);
v_sz_1792_ = lean_array_size(v___x_1791_);
v___x_1793_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3(v___x_1791_, v_sz_1792_, v___x_1793_, v___x_1790_, v_a_1760_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_);
v___y_1794_ = _res.v0;
v___y_1795_ = _res.v1;
}
if (v___y_1795_ == 0)
{
lean_object* v___y_1796_; uint8_t v___y_1797_; 
lean_inc_ref(v_e_x27_1782_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_x27_1782_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_);
v___y_1796_ = _res.v0;
v___y_1797_ = _res.v1;
}
if (v___y_1797_ == 0)
{
lean_object* v___x_1798_; uint8_t v___x_1799_; lean_object* v___x_1800_; lean_object* v___y_1801_; uint8_t v___y_1802_; 
v___x_1798_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__3));
v___x_1799_ = 0;
v___x_1800_ = l_Lean_mkLambda(v___x_1798_, v___x_1799_, v___y_1796_, v___y_1794_);
lean_inc_ref(v___x_1800_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v___x_1800_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_);
v___y_1801_ = _res.v0;
v___y_1802_ = _res.v1;
}
if (v___y_1802_ == 0)
{
uint8_t v___x_1803_; uint8_t v___x_1804_; 
v___x_1803_ = l_Lean_Expr_isArrow(v___y_1801_);
v___x_1804_ = 1;
if (v___x_1803_ == 0)
{
lean_object* v___x_1805_; uint8_t v_tag_1806_; 
lean_dec(v___y_1801_);
lean_dec_ref(v___x_1800_);
lean_dec_ref(v___x_1791_);
lean_del_object(v___x_1786_);
lean_dec_ref(v_proof_1783_);
lean_dec_ref(v_e_x27_1782_);
lean_del_object(v___x_1775_);
lean_dec(v_snd_1773_);
lean_dec_ref(v_e_1758_);
v___x_1805_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1805_, 0, v___x_1804_);
lean_ctor_set_uint8(v___x_1805_, 1, v___y_1789_);
v_tag_1806_ = 0;
struct lean_results_1 _res = {v___x_1805_, v_tag_1806_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1801_) == 7)
{
lean_object* v_binderType_1807_; lean_object* v_body_1808_; lean_object* v___y_1809_; uint8_t v___y_1810_; 
v_binderType_1807_ = lean_ctor_get(v___y_1801_, 1);
lean_inc_ref_n(v_binderType_1807_, 2);
v_body_1808_ = lean_ctor_get(v___y_1801_, 2);
lean_inc_ref(v_body_1808_);
lean_dec_ref_known(v___y_1801_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_1807_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_);
v___y_1809_ = _res.v0;
v___y_1810_ = _res.v1;
}
if (v___y_1810_ == 0)
{
lean_object* v___y_1811_; uint8_t v___y_1812_; 
lean_inc_ref(v_body_1808_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_1808_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_);
v___y_1811_ = _res.v0;
v___y_1812_ = _res.v1;
}
if (v___y_1812_ == 0)
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1816_; 
v___x_1813_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__5));
v___x_1814_ = lean_box(0);
if (v_isShared_1776_ == 0)
{
lean_ctor_set_tag(v___x_1775_, 1);
lean_ctor_set(v___x_1775_, 1, v___x_1814_);
lean_ctor_set(v___x_1775_, 0, v___y_1811_);
v___x_1816_ = v___x_1775_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1832_; 
v_reuseFailAlloc_1832_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1832_, 0, v___y_1811_);
lean_ctor_set(v_reuseFailAlloc_1832_, 1, v___x_1814_);
v___x_1816_ = v_reuseFailAlloc_1832_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___y_1820_; uint8_t v___y_1821_; 
v___x_1817_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1817_, 0, v___y_1809_);
lean_ctor_set(v___x_1817_, 1, v___x_1816_);
v___x_1818_ = l_Lean_mkConst(v___x_1813_, v___x_1817_);
lean_inc_ref(v_e_x27_1782_);
v___x_1819_ = l_Lean_mkApp6(v___x_1818_, v_binderType_1807_, v_body_1808_, v_snd_1773_, v_e_x27_1782_, v___x_1800_, v_proof_1783_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__4(v___x_1791_, v_sz_1792_, v___x_1793_, v_e_x27_1782_, v_a_1760_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_);
v___y_1820_ = _res.v0;
v___y_1821_ = _res.v1;
}
lean_dec_ref(v___x_1791_);
if (v___y_1821_ == 0)
{
size_t v___x_1822_; size_t v___x_1823_; uint8_t v___x_1824_; 
v___x_1822_ = lean_ptr_addr(v___y_1820_);
v___x_1823_ = lean_ptr_addr(v_e_1758_);
lean_dec_ref(v_e_1758_);
v___x_1824_ = lean_usize_dec_eq(v___x_1822_, v___x_1823_);
if (v___x_1824_ == 0)
{
lean_object* v___x_1826_; 
if (v_isShared_1787_ == 0)
{
lean_ctor_set(v___x_1786_, 1, v___x_1819_);
lean_ctor_set(v___x_1786_, 0, v___y_1820_);
v___x_1826_ = v___x_1786_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v___y_1820_);
lean_ctor_set(v_reuseFailAlloc_1828_, 1, v___x_1819_);
v___x_1826_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
uint8_t v_tag_1827_; 
lean_ctor_set_uint8(v___x_1826_, sizeof(void*)*2, v___y_1789_);
lean_ctor_set_uint8(v___x_1826_, sizeof(void*)*2 + 1, v___x_1824_);
v_tag_1827_ = 0;
struct lean_results_1 _res = {v___x_1826_, v_tag_1827_};
return _res;
}
}
else
{
lean_object* v___x_1829_; uint8_t v_tag_1830_; 
lean_dec(v___y_1820_);
lean_dec_ref(v___x_1819_);
lean_del_object(v___x_1786_);
v___x_1829_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1829_, 0, v___x_1804_);
lean_ctor_set_uint8(v___x_1829_, 1, v___y_1789_);
v_tag_1830_ = 0;
struct lean_results_1 _res = {v___x_1829_, v_tag_1830_};
return _res;
}
}
else
{
uint8_t v_tag_1831_; 
lean_dec_ref(v___x_1819_);
lean_del_object(v___x_1786_);
lean_dec_ref(v_e_1758_);
v_tag_1831_ = 1;
struct lean_results_1 _res = {v___y_1820_, v_tag_1831_};
return _res;
}
}
}
else
{
uint8_t v_tag_1833_; 
lean_dec(v___y_1809_);
lean_dec_ref(v_body_1808_);
lean_dec_ref(v_binderType_1807_);
lean_dec_ref(v___x_1800_);
lean_dec_ref(v___x_1791_);
lean_del_object(v___x_1786_);
lean_dec_ref(v_proof_1783_);
lean_dec_ref(v_e_x27_1782_);
lean_del_object(v___x_1775_);
lean_dec(v_snd_1773_);
lean_dec_ref(v_e_1758_);
v_tag_1833_ = 1;
struct lean_results_1 _res = {v___y_1811_, v_tag_1833_};
return _res;
}
}
else
{
uint8_t v_tag_1834_; 
lean_dec_ref(v_body_1808_);
lean_dec_ref(v_binderType_1807_);
lean_dec_ref(v___x_1800_);
lean_dec_ref(v___x_1791_);
lean_del_object(v___x_1786_);
lean_dec_ref(v_proof_1783_);
lean_dec_ref(v_e_x27_1782_);
lean_del_object(v___x_1775_);
lean_dec(v_snd_1773_);
lean_dec_ref(v_e_1758_);
v_tag_1834_ = 1;
struct lean_results_1 _res = {v___y_1809_, v_tag_1834_};
return _res;
}
}
else
{
lean_object* v___x_1835_; 
lean_dec(v___y_1801_);
lean_dec_ref(v___x_1800_);
lean_dec_ref(v___x_1791_);
lean_del_object(v___x_1786_);
lean_dec_ref(v_proof_1783_);
lean_dec_ref(v_e_x27_1782_);
lean_del_object(v___x_1775_);
lean_dec(v_snd_1773_);
lean_dec_ref(v_e_1758_);
v___x_1835_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__6, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__6);
return l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__5(v___x_1835_, v_a_1760_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_);
}
}
}
else
{
uint8_t v_tag_1838_; 
lean_dec_ref(v___x_1800_);
lean_dec_ref(v___x_1791_);
lean_del_object(v___x_1786_);
lean_dec_ref(v_proof_1783_);
lean_dec_ref(v_e_x27_1782_);
lean_del_object(v___x_1775_);
lean_dec(v_snd_1773_);
lean_dec_ref(v_e_1758_);
v_tag_1838_ = 1;
struct lean_results_1 _res = {v___y_1801_, v_tag_1838_};
return _res;
}
}
else
{
uint8_t v_tag_1839_; 
lean_dec(v___y_1794_);
lean_dec_ref(v___x_1791_);
lean_del_object(v___x_1786_);
lean_dec_ref(v_proof_1783_);
lean_dec_ref(v_e_x27_1782_);
lean_del_object(v___x_1775_);
lean_dec(v_snd_1773_);
lean_dec_ref(v_e_1758_);
v_tag_1839_ = 1;
struct lean_results_1 _res = {v___y_1796_, v_tag_1839_};
return _res;
}
}
else
{
uint8_t v_tag_1840_; 
lean_dec_ref(v___x_1791_);
lean_del_object(v___x_1786_);
lean_dec_ref(v_proof_1783_);
lean_dec_ref(v_e_x27_1782_);
lean_del_object(v___x_1775_);
lean_dec(v_snd_1773_);
lean_dec_ref(v_e_1758_);
v_tag_1840_ = 1;
struct lean_results_1 _res = {v___y_1794_, v_tag_1840_};
return _res;
}
}
}
}
else
{
uint8_t v___x_1842_; uint8_t v___y_1844_; 
lean_del_object(v___x_1775_);
lean_dec(v_snd_1773_);
lean_dec(v_fst_1772_);
lean_dec_ref(v_e_1758_);
v___x_1842_ = 1;
if (v_cd_1759_ == 0)
{
if (lean_obj_tag(v_a_1781_) == 0)
{
uint8_t v_contextDependent_1847_; 
v_contextDependent_1847_ = lean_ctor_get_uint8(v_a_1781_, 1);
lean_dec_ref_known(v_a_1781_, 0);
v___y_1844_ = v_contextDependent_1847_;
goto v___jp_1843_;
}
else
{
uint8_t v_contextDependent_1848_; 
v_contextDependent_1848_ = lean_ctor_get_uint8(v_a_1781_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_a_1781_, 2);
v___y_1844_ = v_contextDependent_1848_;
goto v___jp_1843_;
}
}
else
{
lean_dec(v_a_1781_);
v___y_1844_ = v___x_1842_;
goto v___jp_1843_;
}
v___jp_1843_:
{
lean_object* v___x_1845_; uint8_t v_tag_1846_; 
v___x_1845_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1845_, 0, v___x_1842_);
lean_ctor_set_uint8(v___x_1845_, 1, v___y_1844_);
v_tag_1846_ = 0;
struct lean_results_1 _res = {v___x_1845_, v_tag_1846_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1775_);
lean_dec(v_snd_1773_);
lean_dec(v_fst_1772_);
lean_dec_ref(v_e_1758_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1780_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1780_);
lean_dec_ref(v___x_1780_);
return _res;
}
}
else
{
lean_object* v___x_1849_; uint8_t v_tag_1850_; 
lean_del_object(v___x_1775_);
lean_dec(v_snd_1773_);
lean_dec(v_fst_1772_);
lean_dec_ref(v_e_1758_);
v___x_1849_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_1849_, 0, v___x_1779_);
lean_ctor_set_uint8(v___x_1849_, 1, v_cd_1759_);
v_tag_1850_ = 0;
struct lean_results_1 _res = {v___x_1849_, v_tag_1850_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___boxed(lean_object* v_e_1852_, lean_object* v_cd_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_){
_start:
{
uint8_t v_cd_boxed_1864_; lean_object* v_res_1865_; 
v_cd_boxed_1864_ = lean_unbox(v_cd_1853_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg(v_e_1852_, v_cd_boxed_1864_, v_a_1854_, v_a_1855_, v_a_1856_, v_a_1857_, v_a_1858_, v_a_1859_, v_a_1860_, v_a_1861_, v_a_1862_);
v_res_1865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1865_, 0, _res.v0);
}
lean_dec(v_a_1862_);
lean_dec_ref(v_a_1861_);
lean_dec(v_a_1860_);
lean_dec_ref(v_a_1859_);
lean_dec(v_a_1858_);
lean_dec_ref(v_a_1857_);
lean_dec(v_a_1856_);
lean_dec_ref(v_a_1855_);
lean_dec(v_a_1854_);
return v_res_1865_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; 
v___x_1866_ = lean_unsigned_to_nat(32u);
v___x_1867_ = lean_mk_empty_array_with_capacity(v___x_1866_);
v___x_1868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1868_, 0, v___x_1867_);
return v___x_1868_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; 
v___x_1869_ = ((size_t)5ULL);
v___x_1870_ = lean_unsigned_to_nat(0u);
v___x_1871_ = lean_unsigned_to_nat(32u);
v___x_1872_ = lean_mk_empty_array_with_capacity(v___x_1871_);
v___x_1873_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__0);
v___x_1874_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1874_, 0, v___x_1873_);
lean_ctor_set(v___x_1874_, 1, v___x_1872_);
lean_ctor_set(v___x_1874_, 2, v___x_1870_);
lean_ctor_set(v___x_1874_, 3, v___x_1870_);
lean_ctor_set_usize(v___x_1874_, 4, v___x_1869_);
return v___x_1874_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg(lean_object* v___y_1875_){
_start:
{
lean_object* v___x_1877_; lean_object* v_traceState_1878_; lean_object* v_traces_1879_; lean_object* v___x_1880_; lean_object* v_traceState_1881_; lean_object* v_env_1882_; lean_object* v_nextMacroScope_1883_; lean_object* v_ngen_1884_; lean_object* v_auxDeclNGen_1885_; lean_object* v_cache_1886_; lean_object* v_recordedDeps_1887_; lean_object* v_messages_1888_; lean_object* v_infoState_1889_; lean_object* v_snapshotTasks_1890_; lean_object* v___x_1892_; uint8_t v_isShared_1893_; uint8_t v_isSharedCheck_1909_; 
v___x_1877_ = lean_st_ref_get(v___y_1875_);
v_traceState_1878_ = lean_ctor_get(v___x_1877_, 4);
lean_inc_ref(v_traceState_1878_);
lean_dec(v___x_1877_);
v_traces_1879_ = lean_ctor_get(v_traceState_1878_, 0);
lean_inc_ref(v_traces_1879_);
lean_dec_ref(v_traceState_1878_);
v___x_1880_ = lean_st_ref_take(v___y_1875_);
v_traceState_1881_ = lean_ctor_get(v___x_1880_, 4);
v_env_1882_ = lean_ctor_get(v___x_1880_, 0);
v_nextMacroScope_1883_ = lean_ctor_get(v___x_1880_, 1);
v_ngen_1884_ = lean_ctor_get(v___x_1880_, 2);
v_auxDeclNGen_1885_ = lean_ctor_get(v___x_1880_, 3);
v_cache_1886_ = lean_ctor_get(v___x_1880_, 5);
v_recordedDeps_1887_ = lean_ctor_get(v___x_1880_, 6);
v_messages_1888_ = lean_ctor_get(v___x_1880_, 7);
v_infoState_1889_ = lean_ctor_get(v___x_1880_, 8);
v_snapshotTasks_1890_ = lean_ctor_get(v___x_1880_, 9);
v_isSharedCheck_1909_ = !lean_is_exclusive(v___x_1880_);
if (v_isSharedCheck_1909_ == 0)
{
v___x_1892_ = v___x_1880_;
v_isShared_1893_ = v_isSharedCheck_1909_;
goto v_resetjp_1891_;
}
else
{
lean_inc(v_snapshotTasks_1890_);
lean_inc(v_infoState_1889_);
lean_inc(v_messages_1888_);
lean_inc(v_recordedDeps_1887_);
lean_inc(v_cache_1886_);
lean_inc(v_traceState_1881_);
lean_inc(v_auxDeclNGen_1885_);
lean_inc(v_ngen_1884_);
lean_inc(v_nextMacroScope_1883_);
lean_inc(v_env_1882_);
lean_dec(v___x_1880_);
v___x_1892_ = lean_box(0);
v_isShared_1893_ = v_isSharedCheck_1909_;
goto v_resetjp_1891_;
}
v_resetjp_1891_:
{
uint64_t v_tid_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1907_; 
v_tid_1894_ = lean_ctor_get_uint64(v_traceState_1881_, sizeof(void*)*1);
v_isSharedCheck_1907_ = !lean_is_exclusive(v_traceState_1881_);
if (v_isSharedCheck_1907_ == 0)
{
lean_object* v_unused_1908_; 
v_unused_1908_ = lean_ctor_get(v_traceState_1881_, 0);
lean_dec(v_unused_1908_);
v___x_1896_ = v_traceState_1881_;
v_isShared_1897_ = v_isSharedCheck_1907_;
goto v_resetjp_1895_;
}
else
{
lean_dec(v_traceState_1881_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1907_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v___x_1898_; lean_object* v___x_1900_; 
v___x_1898_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1);
if (v_isShared_1897_ == 0)
{
lean_ctor_set(v___x_1896_, 0, v___x_1898_);
v___x_1900_ = v___x_1896_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v___x_1898_);
lean_ctor_set_uint64(v_reuseFailAlloc_1906_, sizeof(void*)*1, v_tid_1894_);
v___x_1900_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
lean_object* v___x_1902_; 
if (v_isShared_1893_ == 0)
{
lean_ctor_set(v___x_1892_, 4, v___x_1900_);
v___x_1902_ = v___x_1892_;
goto v_reusejp_1901_;
}
else
{
lean_object* v_reuseFailAlloc_1905_; 
v_reuseFailAlloc_1905_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1905_, 0, v_env_1882_);
lean_ctor_set(v_reuseFailAlloc_1905_, 1, v_nextMacroScope_1883_);
lean_ctor_set(v_reuseFailAlloc_1905_, 2, v_ngen_1884_);
lean_ctor_set(v_reuseFailAlloc_1905_, 3, v_auxDeclNGen_1885_);
lean_ctor_set(v_reuseFailAlloc_1905_, 4, v___x_1900_);
lean_ctor_set(v_reuseFailAlloc_1905_, 5, v_cache_1886_);
lean_ctor_set(v_reuseFailAlloc_1905_, 6, v_recordedDeps_1887_);
lean_ctor_set(v_reuseFailAlloc_1905_, 7, v_messages_1888_);
lean_ctor_set(v_reuseFailAlloc_1905_, 8, v_infoState_1889_);
lean_ctor_set(v_reuseFailAlloc_1905_, 9, v_snapshotTasks_1890_);
v___x_1902_ = v_reuseFailAlloc_1905_;
goto v_reusejp_1901_;
}
v_reusejp_1901_:
{
lean_object* v___x_1903_; uint8_t v_tag_1904_; 
v___x_1903_ = lean_st_ref_put(v___y_1875_, v___x_1902_);
v_tag_1904_ = 0;
struct lean_results_1 _res = {v_traces_1879_, v_tag_1904_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___boxed(lean_object* v___y_1910_, lean_object* v___y_1911_){
_start:
{
lean_object* v_res_1912_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg(v___y_1910_);
v_res_1912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1912_, 0, _res.v0);
}
lean_dec(v___y_1910_);
return v_res_1912_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0(lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg(v___y_1921_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___boxed(lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_){
_start:
{
lean_object* v_res_1935_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0(v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
v_res_1935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1935_, 0, _res.v0);
}
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1932_);
lean_dec(v___y_1931_);
lean_dec_ref(v___y_1930_);
lean_dec(v___y_1929_);
lean_dec_ref(v___y_1928_);
lean_dec(v___y_1927_);
lean_dec_ref(v___y_1926_);
lean_dec(v___y_1925_);
return v_res_1935_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(lean_object* v_opts_1936_, lean_object* v_opt_1937_){
_start:
{
lean_object* v_name_1938_; lean_object* v_defValue_1939_; lean_object* v_map_1940_; lean_object* v___x_1941_; 
v_name_1938_ = lean_ctor_get(v_opt_1937_, 0);
v_defValue_1939_ = lean_ctor_get(v_opt_1937_, 1);
v_map_1940_ = lean_ctor_get(v_opts_1936_, 0);
v___x_1941_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1940_, v_name_1938_);
if (!lean_is_scalar(v___x_1941_))
{
lean_object* v_val_1943_; 
v_val_1943_ = lean_ctor_get(v___x_1941_, 0);
lean_inc(v_val_1943_);
lean_dec_ref_known(v___x_1941_, 1);
if (lean_obj_tag(v_val_1943_) == 1)
{
uint8_t v_v_1944_; 
v_v_1944_ = lean_ctor_get_uint8(v_val_1943_, 0);
lean_dec_ref_known(v_val_1943_, 0);
return v_v_1944_;
}
else
{
uint8_t v___x_1945_; 
lean_dec(v_val_1943_);
v___x_1945_ = lean_unbox(v_defValue_1939_);
return v___x_1945_;
}
}
else
{
uint8_t v___x_1942_; 
v___x_1942_ = lean_unbox(v_defValue_1939_);
return v___x_1942_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1___boxed(lean_object* v_opts_1946_, lean_object* v_opt_1947_){
_start:
{
uint8_t v_res_1948_; lean_object* v_r_1949_; 
v_res_1948_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_opts_1946_, v_opt_1947_);
lean_dec_ref(v_opt_1947_);
lean_dec_ref(v_opts_1946_);
v_r_1949_ = lean_box(v_res_1948_);
return v_r_1949_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__0(uint8_t v___x_1950_, lean_object* v_e_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_){
_start:
{
lean_object* v___y_1958_; lean_object* v___x_1963_; uint8_t v_transparency_1964_; uint8_t v___x_1965_; 
v___x_1963_ = l_Lean_Meta_Context_config(v___y_1952_);
v_transparency_1964_ = lean_ctor_get_uint8(v___x_1963_, 9);
lean_dec_ref(v___x_1963_);
v___x_1965_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1964_, v___x_1950_);
if (v___x_1965_ == 0)
{
lean_object* v_keyedConfig_1966_; uint8_t v_trackZetaDelta_1967_; lean_object* v_zetaDeltaSet_1968_; lean_object* v_lctx_1969_; lean_object* v_localInstances_1970_; lean_object* v_defEqCtx_x3f_1971_; lean_object* v_synthPendingDepth_1972_; lean_object* v_customCanUnfoldPredicate_x3f_1973_; uint8_t v_univApprox_1974_; uint8_t v_inTypeClassResolution_1975_; uint8_t v_cacheInferType_1976_; lean_object* v___x_1978_; uint8_t v_isShared_1979_; uint8_t v_isSharedCheck_1985_; 
v_keyedConfig_1966_ = lean_ctor_get(v___y_1952_, 0);
v_trackZetaDelta_1967_ = lean_ctor_get_uint8(v___y_1952_, sizeof(void*)*7);
v_zetaDeltaSet_1968_ = lean_ctor_get(v___y_1952_, 1);
v_lctx_1969_ = lean_ctor_get(v___y_1952_, 2);
v_localInstances_1970_ = lean_ctor_get(v___y_1952_, 3);
v_defEqCtx_x3f_1971_ = lean_ctor_get(v___y_1952_, 4);
v_synthPendingDepth_1972_ = lean_ctor_get(v___y_1952_, 5);
v_customCanUnfoldPredicate_x3f_1973_ = lean_ctor_get(v___y_1952_, 6);
v_univApprox_1974_ = lean_ctor_get_uint8(v___y_1952_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1975_ = lean_ctor_get_uint8(v___y_1952_, sizeof(void*)*7 + 2);
v_cacheInferType_1976_ = lean_ctor_get_uint8(v___y_1952_, sizeof(void*)*7 + 3);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___y_1952_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1978_ = v___y_1952_;
v_isShared_1979_ = v_isSharedCheck_1985_;
goto v_resetjp_1977_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_1973_);
lean_inc(v_synthPendingDepth_1972_);
lean_inc(v_defEqCtx_x3f_1971_);
lean_inc(v_localInstances_1970_);
lean_inc(v_lctx_1969_);
lean_inc(v_zetaDeltaSet_1968_);
lean_inc(v_keyedConfig_1966_);
lean_dec(v___y_1952_);
v___x_1978_ = lean_box(0);
v_isShared_1979_ = v_isSharedCheck_1985_;
goto v_resetjp_1977_;
}
v_resetjp_1977_:
{
lean_object* v___x_1980_; lean_object* v___x_1982_; 
v___x_1980_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1950_, v_keyedConfig_1966_);
if (v_isShared_1979_ == 0)
{
lean_ctor_set(v___x_1978_, 0, v___x_1980_);
v___x_1982_ = v___x_1978_;
goto v_reusejp_1981_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v___x_1980_);
lean_ctor_set(v_reuseFailAlloc_1984_, 1, v_zetaDeltaSet_1968_);
lean_ctor_set(v_reuseFailAlloc_1984_, 2, v_lctx_1969_);
lean_ctor_set(v_reuseFailAlloc_1984_, 3, v_localInstances_1970_);
lean_ctor_set(v_reuseFailAlloc_1984_, 4, v_defEqCtx_x3f_1971_);
lean_ctor_set(v_reuseFailAlloc_1984_, 5, v_synthPendingDepth_1972_);
lean_ctor_set(v_reuseFailAlloc_1984_, 6, v_customCanUnfoldPredicate_x3f_1973_);
lean_ctor_set_uint8(v_reuseFailAlloc_1984_, sizeof(void*)*7, v_trackZetaDelta_1967_);
lean_ctor_set_uint8(v_reuseFailAlloc_1984_, sizeof(void*)*7 + 1, v_univApprox_1974_);
lean_ctor_set_uint8(v_reuseFailAlloc_1984_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1975_);
lean_ctor_set_uint8(v_reuseFailAlloc_1984_, sizeof(void*)*7 + 3, v_cacheInferType_1976_);
v___x_1982_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1981_;
}
v_reusejp_1981_:
{
lean_object* v___x_1983_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceProj_x3f(v_e_1951_, v___x_1982_, v___y_1953_, v___y_1954_, v___y_1955_);
v___x_1983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1983_, 0, _res.v0);
}
lean_dec_ref(v___x_1982_);
v___y_1958_ = v___x_1983_;
goto v___jp_1957_;
}
}
}
else
{
lean_object* v___x_1986_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceProj_x3f(v_e_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
v___x_1986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1986_, 0, _res.v0);
}
lean_dec_ref(v___y_1952_);
v___y_1958_ = v___x_1986_;
goto v___jp_1957_;
}
v___jp_1957_:
{
if (lean_ptr_tag(v___y_1958_) == 0)
{
lean_object* v_a_1959_; uint8_t v_tag_1960_; 
v_a_1959_ = lean_ctor_get(v___y_1958_, 0);
lean_inc(v_a_1959_);
lean_dec_ref_known(v___y_1958_, 1);
v_tag_1960_ = 0;
struct lean_results_1 _res = {v_a_1959_, v_tag_1960_};
return _res;
}
else
{
lean_object* v_a_1961_; uint8_t v_tag_1962_; 
v_a_1961_ = lean_ctor_get(v___y_1958_, 0);
lean_inc(v_a_1961_);
lean_dec_ref_known(v___y_1958_, 1);
v_tag_1962_ = 1;
struct lean_results_1 _res = {v_a_1961_, v_tag_1962_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__0___boxed(lean_object* v___x_1987_, lean_object* v_e_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_){
_start:
{
uint8_t v___x_133765__boxed_1994_; lean_object* v_res_1995_; 
v___x_133765__boxed_1994_ = lean_unbox(v___x_1987_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__0(v___x_133765__boxed_1994_, v_e_1988_, v___y_1989_, v___y_1990_, v___y_1991_, v___y_1992_);
v_res_1995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1995_, 0, _res.v0);
}
lean_dec(v___y_1992_);
lean_dec_ref(v___y_1991_);
lean_dec(v___y_1990_);
return v_res_1995_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1997_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__0));
v___x_1998_ = l_Lean_stringToMessageData(v___x_1997_);
return v___x_1998_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__3(void){
_start:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_2000_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__2));
v___x_2001_ = l_Lean_stringToMessageData(v___x_2000_);
return v___x_2001_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__5(void){
_start:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2003_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__4));
v___x_2004_ = l_Lean_stringToMessageData(v___x_2003_);
return v___x_2004_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__7(void){
_start:
{
lean_object* v___x_2006_; lean_object* v___x_2007_; 
v___x_2006_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__6));
v___x_2007_ = l_Lean_stringToMessageData(v___x_2006_);
return v___x_2007_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__9(void){
_start:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; 
v___x_2009_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__8));
v___x_2010_ = l_Lean_stringToMessageData(v___x_2009_);
return v___x_2010_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2(lean_object* v_typeName_2011_, lean_object* v_idx_2012_, lean_object* v_e_2013_, lean_object* v_x_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_){
_start:
{
if (lean_ptr_tag(v_x_2014_) == 0)
{
lean_object* v_a_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2045_; 
lean_dec_ref(v_e_2013_);
v_a_2025_ = lean_ctor_get(v_x_2014_, 0);
v_isSharedCheck_2045_ = !lean_is_exclusive(v_x_2014_);
if (v_isSharedCheck_2045_ == 0)
{
v___x_2027_ = v_x_2014_;
v_isShared_2028_ = v_isSharedCheck_2045_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_a_2025_);
lean_dec(v_x_2014_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2045_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2036_; 
v___x_2029_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1);
v___x_2030_ = l_Lean_MessageData_ofName(v_typeName_2011_);
v___x_2031_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2031_, 0, v___x_2029_);
lean_ctor_set(v___x_2031_, 1, v___x_2030_);
v___x_2032_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15);
v___x_2033_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2033_, 0, v___x_2031_);
lean_ctor_set(v___x_2033_, 1, v___x_2032_);
v___x_2034_ = l_Nat_reprFast(v_idx_2012_);
if (v_isShared_2028_ == 0)
{
lean_ctor_set_tag(v___x_2027_, 3);
lean_ctor_set(v___x_2027_, 0, v___x_2034_);
v___x_2036_ = v___x_2027_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v___x_2034_);
v___x_2036_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; uint8_t v_tag_2043_; 
v___x_2037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2037_, 0, v___x_2036_);
v___x_2038_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2038_, 0, v___x_2033_);
lean_ctor_set(v___x_2038_, 1, v___x_2037_);
v___x_2039_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__3, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__3_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__3);
v___x_2040_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2040_, 0, v___x_2038_);
lean_ctor_set(v___x_2040_, 1, v___x_2039_);
v___x_2041_ = l_Lean_Exception_toMessageData(v_a_2025_);
lean_dec(v_a_2025_);
v___x_2042_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2042_, 0, v___x_2040_);
lean_ctor_set(v___x_2042_, 1, v___x_2041_);
v_tag_2043_ = 0;
struct lean_results_1 _res = {v___x_2042_, v_tag_2043_};
return _res;
}
}
}
else
{
lean_object* v_a_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2102_; 
v_a_2046_ = lean_ctor_get(v_x_2014_, 0);
v_isSharedCheck_2102_ = !lean_is_exclusive(v_x_2014_);
if (v_isSharedCheck_2102_ == 0)
{
v___x_2048_ = v_x_2014_;
v_isShared_2049_ = v_isSharedCheck_2102_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_a_2046_);
lean_dec(v_x_2014_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2102_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
if (lean_obj_tag(v_a_2046_) == 0)
{
uint8_t v_done_2050_; 
v_done_2050_ = lean_ctor_get_uint8(v_a_2046_, 0);
lean_dec_ref_known(v_a_2046_, 0);
if (v_done_2050_ == 1)
{
lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2058_; 
v___x_2051_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1);
v___x_2052_ = l_Lean_MessageData_ofName(v_typeName_2011_);
v___x_2053_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2053_, 0, v___x_2051_);
lean_ctor_set(v___x_2053_, 1, v___x_2052_);
v___x_2054_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15);
v___x_2055_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2055_, 0, v___x_2053_);
lean_ctor_set(v___x_2055_, 1, v___x_2054_);
v___x_2056_ = l_Nat_reprFast(v_idx_2012_);
if (v_isShared_2049_ == 0)
{
lean_ctor_set_tag(v___x_2048_, 3);
lean_ctor_set(v___x_2048_, 0, v___x_2056_);
v___x_2058_ = v___x_2048_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v___x_2056_);
v___x_2058_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; uint8_t v_tag_2065_; 
v___x_2059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2058_);
v___x_2060_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2055_);
lean_ctor_set(v___x_2060_, 1, v___x_2059_);
v___x_2061_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__5, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__5_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__5);
v___x_2062_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2062_, 0, v___x_2060_);
lean_ctor_set(v___x_2062_, 1, v___x_2061_);
v___x_2063_ = l_Lean_indentExpr(v_e_2013_);
v___x_2064_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2064_, 0, v___x_2062_);
lean_ctor_set(v___x_2064_, 1, v___x_2063_);
v_tag_2065_ = 0;
struct lean_results_1 _res = {v___x_2064_, v_tag_2065_};
return _res;
}
}
else
{
lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2074_; 
lean_dec_ref(v_e_2013_);
v___x_2067_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1);
v___x_2068_ = l_Lean_MessageData_ofName(v_typeName_2011_);
v___x_2069_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2069_, 0, v___x_2067_);
lean_ctor_set(v___x_2069_, 1, v___x_2068_);
v___x_2070_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15);
v___x_2071_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2071_, 0, v___x_2069_);
lean_ctor_set(v___x_2071_, 1, v___x_2070_);
v___x_2072_ = l_Nat_reprFast(v_idx_2012_);
if (v_isShared_2049_ == 0)
{
lean_ctor_set_tag(v___x_2048_, 3);
lean_ctor_set(v___x_2048_, 0, v___x_2072_);
v___x_2074_ = v___x_2048_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v___x_2072_);
v___x_2074_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; uint8_t v_tag_2079_; 
v___x_2075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2074_);
v___x_2076_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2076_, 0, v___x_2071_);
lean_ctor_set(v___x_2076_, 1, v___x_2075_);
v___x_2077_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__7, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__7_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__7);
v___x_2078_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2076_);
lean_ctor_set(v___x_2078_, 1, v___x_2077_);
v_tag_2079_ = 0;
struct lean_results_1 _res = {v___x_2078_, v_tag_2079_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2089_; 
v_e_x27_2081_ = lean_ctor_get(v_a_2046_, 0);
lean_inc_ref(v_e_x27_2081_);
lean_dec_ref_known(v_a_2046_, 2);
v___x_2082_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__1);
v___x_2083_ = l_Lean_MessageData_ofName(v_typeName_2011_);
v___x_2084_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2084_, 0, v___x_2082_);
lean_ctor_set(v___x_2084_, 1, v___x_2083_);
v___x_2085_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15);
v___x_2086_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2086_, 0, v___x_2084_);
lean_ctor_set(v___x_2086_, 1, v___x_2085_);
v___x_2087_ = l_Nat_reprFast(v_idx_2012_);
if (v_isShared_2049_ == 0)
{
lean_ctor_set_tag(v___x_2048_, 3);
lean_ctor_set(v___x_2048_, 0, v___x_2087_);
v___x_2089_ = v___x_2048_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2101_; 
v_reuseFailAlloc_2101_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2101_, 0, v___x_2087_);
v___x_2089_ = v_reuseFailAlloc_2101_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; uint8_t v_tag_2100_; 
v___x_2090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2089_);
v___x_2091_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2091_, 0, v___x_2086_);
lean_ctor_set(v___x_2091_, 1, v___x_2090_);
v___x_2092_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__9, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__9_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___closed__9);
v___x_2093_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2093_, 0, v___x_2091_);
lean_ctor_set(v___x_2093_, 1, v___x_2092_);
v___x_2094_ = l_Lean_indentExpr(v_e_2013_);
v___x_2095_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2095_, 0, v___x_2093_);
lean_ctor_set(v___x_2095_, 1, v___x_2094_);
v___x_2096_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_2097_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2097_, 0, v___x_2095_);
lean_ctor_set(v___x_2097_, 1, v___x_2096_);
v___x_2098_ = l_Lean_indentExpr(v_e_x27_2081_);
v___x_2099_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2099_, 0, v___x_2097_);
lean_ctor_set(v___x_2099_, 1, v___x_2098_);
v_tag_2100_ = 0;
struct lean_results_1 _res = {v___x_2099_, v_tag_2100_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___boxed(lean_object* v_typeName_2103_, lean_object* v_idx_2104_, lean_object* v_e_2105_, lean_object* v_x_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_){
_start:
{
lean_object* v_res_2117_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2(v_typeName_2103_, v_idx_2104_, v_e_2105_, v_x_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_);
v_res_2117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2117_, 0, _res.v0);
}
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec(v___y_2111_);
lean_dec_ref(v___y_2110_);
lean_dec(v___y_2109_);
lean_dec_ref(v___y_2108_);
lean_dec(v___y_2107_);
lean_dec(v_idx_2104_);
return v_res_2117_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3___redArg(lean_object* v_x_2118_){
_start:
{
if (lean_ptr_tag(v_x_2118_) == 0)
{
lean_object* v_a_2120_; uint8_t v_tag_2121_; 
v_a_2120_ = lean_ctor_get(v_x_2118_, 0);
v_tag_2121_ = 1;
lean_inc(v_a_2120_);
struct lean_results_1 _res = {v_a_2120_, v_tag_2121_};
return _res;
}
else
{
lean_object* v_a_2122_; uint8_t v_tag_2123_; 
v_a_2122_ = lean_ctor_get(v_x_2118_, 0);
v_tag_2123_ = 0;
lean_inc(v_a_2122_);
struct lean_results_1 _res = {v_a_2122_, v_tag_2123_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3___redArg___boxed(lean_object* v_x_2124_, lean_object* v___y_2125_){
_start:
{
lean_object* v_res_2126_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3___redArg(v_x_2124_);
v_res_2126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2126_, 0, _res.v0);
}
lean_dec_ref(v_x_2124_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(lean_object* v_opts_2127_, lean_object* v_opt_2128_){
_start:
{
lean_object* v_name_2129_; lean_object* v_defValue_2130_; lean_object* v_map_2131_; lean_object* v___x_2132_; 
v_name_2129_ = lean_ctor_get(v_opt_2128_, 0);
v_defValue_2130_ = lean_ctor_get(v_opt_2128_, 1);
v_map_2131_ = lean_ctor_get(v_opts_2127_, 0);
v___x_2132_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2131_, v_name_2129_);
if (!lean_is_scalar(v___x_2132_))
{
lean_object* v_val_2133_; 
v_val_2133_ = lean_ctor_get(v___x_2132_, 0);
lean_inc(v_val_2133_);
lean_dec_ref_known(v___x_2132_, 1);
if (lean_obj_tag(v_val_2133_) == 3)
{
lean_object* v_v_2134_; 
v_v_2134_ = lean_ctor_get(v_val_2133_, 0);
lean_inc(v_v_2134_);
lean_dec_ref_known(v_val_2133_, 1);
return v_v_2134_;
}
else
{
lean_dec(v_val_2133_);
lean_inc(v_defValue_2130_);
return v_defValue_2130_;
}
}
else
{
lean_inc(v_defValue_2130_);
return v_defValue_2130_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5___boxed(lean_object* v_opts_2135_, lean_object* v_opt_2136_){
_start:
{
lean_object* v_res_2137_; 
v_res_2137_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v_opts_2135_, v_opt_2136_);
lean_dec_ref(v_opt_2136_);
lean_dec_ref(v_opts_2135_);
return v_res_2137_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__4(lean_object* v_e_2138_){
_start:
{
if (lean_ptr_tag(v_e_2138_) == 0)
{
uint8_t v___x_2139_; 
v___x_2139_ = 2;
return v___x_2139_;
}
else
{
uint8_t v___x_2140_; 
v___x_2140_ = 0;
return v___x_2140_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__4___boxed(lean_object* v_e_2141_){
_start:
{
uint8_t v_res_2142_; lean_object* v_r_2143_; 
v_res_2142_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__4(v_e_2141_);
lean_dec_ref(v_e_2141_);
v_r_2143_ = lean_box(v_res_2142_);
return v_r_2143_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2_spec__3(size_t v_sz_2144_, size_t v_i_2145_, lean_object* v_bs_2146_){
_start:
{
uint8_t v___x_2147_; 
v___x_2147_ = lean_usize_dec_lt(v_i_2145_, v_sz_2144_);
if (v___x_2147_ == 0)
{
return v_bs_2146_;
}
else
{
lean_object* v_v_2148_; lean_object* v_msg_2149_; lean_object* v___x_2150_; lean_object* v_bs_x27_2151_; size_t v___x_2152_; size_t v___x_2153_; lean_object* v___x_2154_; 
v_v_2148_ = lean_array_uget_borrowed(v_bs_2146_, v_i_2145_);
v_msg_2149_ = lean_ctor_get(v_v_2148_, 1);
lean_inc_ref(v_msg_2149_);
v___x_2150_ = lean_unsigned_to_nat(0u);
v_bs_x27_2151_ = lean_array_uset(v_bs_2146_, v_i_2145_, v___x_2150_);
v___x_2152_ = ((size_t)1ULL);
v___x_2153_ = lean_usize_add(v_i_2145_, v___x_2152_);
v___x_2154_ = lean_array_uset(v_bs_x27_2151_, v_i_2145_, v_msg_2149_);
v_i_2145_ = v___x_2153_;
v_bs_2146_ = v___x_2154_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_2156_, lean_object* v_i_2157_, lean_object* v_bs_2158_){
_start:
{
size_t v_sz_boxed_2159_; size_t v_i_boxed_2160_; lean_object* v_res_2161_; 
v_sz_boxed_2159_ = lean_unbox_usize(v_sz_2156_);
lean_dec(v_sz_2156_);
v_i_boxed_2160_ = lean_unbox_usize(v_i_2157_);
lean_dec(v_i_2157_);
v_res_2161_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2_spec__3(v_sz_boxed_2159_, v_i_boxed_2160_, v_bs_2158_);
return v_res_2161_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2___redArg(lean_object* v_oldTraces_2162_, lean_object* v_data_2163_, lean_object* v_ref_2164_, lean_object* v_msg_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_){
_start:
{
lean_object* v_toCold_2171_; lean_object* v_currRecDepth_2172_; lean_object* v_ref_2173_; uint16_t v_optionFlags_2174_; uint8_t v_suppressElabErrors_2175_; uint8_t v_checkDeprecated_2176_; uint8_t v_isRecordingDeps_2177_; lean_object* v_ref_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v_traceState_2181_; lean_object* v_traces_2182_; lean_object* v___x_2183_; size_t v_sz_2184_; size_t v___x_2185_; lean_object* v___x_2186_; lean_object* v_msg_2187_; lean_object* v___y_2188_; uint8_t v___y_2189_; lean_object* v___x_2190_; lean_object* v_traceState_2191_; lean_object* v_env_2192_; lean_object* v_nextMacroScope_2193_; lean_object* v_ngen_2194_; lean_object* v_auxDeclNGen_2195_; lean_object* v_cache_2196_; lean_object* v_recordedDeps_2197_; lean_object* v_messages_2198_; lean_object* v_infoState_2199_; lean_object* v_snapshotTasks_2200_; lean_object* v___x_2202_; uint8_t v_isShared_2203_; uint8_t v_isSharedCheck_2221_; 
v_toCold_2171_ = lean_ctor_get(v___y_2168_, 0);
v_currRecDepth_2172_ = lean_ctor_get(v___y_2168_, 1);
v_ref_2173_ = lean_ctor_get(v___y_2168_, 2);
v_optionFlags_2174_ = lean_ctor_get_uint16(v___y_2168_, sizeof(void*)*3);
v_suppressElabErrors_2175_ = lean_ctor_get_uint8(v___y_2168_, sizeof(void*)*3 + 2);
v_checkDeprecated_2176_ = lean_ctor_get_uint8(v___y_2168_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2177_ = lean_ctor_get_uint8(v___y_2168_, sizeof(void*)*3 + 4);
v_ref_2178_ = l_Lean_replaceRef(v_ref_2164_, v_ref_2173_);
lean_inc(v_currRecDepth_2172_);
lean_inc_ref(v_toCold_2171_);
v___x_2179_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2179_, 0, v_toCold_2171_);
lean_ctor_set(v___x_2179_, 1, v_currRecDepth_2172_);
lean_ctor_set(v___x_2179_, 2, v_ref_2178_);
lean_ctor_set_uint16(v___x_2179_, sizeof(void*)*3, v_optionFlags_2174_);
lean_ctor_set_uint8(v___x_2179_, sizeof(void*)*3 + 2, v_suppressElabErrors_2175_);
lean_ctor_set_uint8(v___x_2179_, sizeof(void*)*3 + 3, v_checkDeprecated_2176_);
lean_ctor_set_uint8(v___x_2179_, sizeof(void*)*3 + 4, v_isRecordingDeps_2177_);
v___x_2180_ = lean_st_ref_get(v___y_2169_);
v_traceState_2181_ = lean_ctor_get(v___x_2180_, 4);
lean_inc_ref(v_traceState_2181_);
lean_dec(v___x_2180_);
v_traces_2182_ = lean_ctor_get(v_traceState_2181_, 0);
lean_inc_ref(v_traces_2182_);
lean_dec_ref(v_traceState_2181_);
v___x_2183_ = l_Lean_PersistentArray_toArray___redArg(v_traces_2182_);
lean_dec_ref(v_traces_2182_);
v_sz_2184_ = lean_array_size(v___x_2183_);
v___x_2185_ = ((size_t)0ULL);
v___x_2186_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2_spec__3(v_sz_2184_, v___x_2185_, v___x_2183_);
v_msg_2187_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_2187_, 0, v_data_2163_);
lean_ctor_set(v_msg_2187_, 1, v_msg_2165_);
lean_ctor_set(v_msg_2187_, 2, v___x_2186_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0(v_msg_2187_, v___y_2166_, v___y_2167_, v___x_2179_, v___y_2169_);
v___y_2188_ = _res.v0;
v___y_2189_ = _res.v1;
}
lean_dec_ref_known(v___x_2179_, 3);
v___x_2190_ = lean_st_ref_take(v___y_2169_);
v_traceState_2191_ = lean_ctor_get(v___x_2190_, 4);
v_env_2192_ = lean_ctor_get(v___x_2190_, 0);
v_nextMacroScope_2193_ = lean_ctor_get(v___x_2190_, 1);
v_ngen_2194_ = lean_ctor_get(v___x_2190_, 2);
v_auxDeclNGen_2195_ = lean_ctor_get(v___x_2190_, 3);
v_cache_2196_ = lean_ctor_get(v___x_2190_, 5);
v_recordedDeps_2197_ = lean_ctor_get(v___x_2190_, 6);
v_messages_2198_ = lean_ctor_get(v___x_2190_, 7);
v_infoState_2199_ = lean_ctor_get(v___x_2190_, 8);
v_snapshotTasks_2200_ = lean_ctor_get(v___x_2190_, 9);
v_isSharedCheck_2221_ = !lean_is_exclusive(v___x_2190_);
if (v_isSharedCheck_2221_ == 0)
{
v___x_2202_ = v___x_2190_;
v_isShared_2203_ = v_isSharedCheck_2221_;
goto v_resetjp_2201_;
}
else
{
lean_inc(v_snapshotTasks_2200_);
lean_inc(v_infoState_2199_);
lean_inc(v_messages_2198_);
lean_inc(v_recordedDeps_2197_);
lean_inc(v_cache_2196_);
lean_inc(v_traceState_2191_);
lean_inc(v_auxDeclNGen_2195_);
lean_inc(v_ngen_2194_);
lean_inc(v_nextMacroScope_2193_);
lean_inc(v_env_2192_);
lean_dec(v___x_2190_);
v___x_2202_ = lean_box(0);
v_isShared_2203_ = v_isSharedCheck_2221_;
goto v_resetjp_2201_;
}
v_resetjp_2201_:
{
uint64_t v_tid_2204_; lean_object* v___x_2206_; uint8_t v_isShared_2207_; uint8_t v_isSharedCheck_2219_; 
v_tid_2204_ = lean_ctor_get_uint64(v_traceState_2191_, sizeof(void*)*1);
v_isSharedCheck_2219_ = !lean_is_exclusive(v_traceState_2191_);
if (v_isSharedCheck_2219_ == 0)
{
lean_object* v_unused_2220_; 
v_unused_2220_ = lean_ctor_get(v_traceState_2191_, 0);
lean_dec(v_unused_2220_);
v___x_2206_ = v_traceState_2191_;
v_isShared_2207_ = v_isSharedCheck_2219_;
goto v_resetjp_2205_;
}
else
{
lean_dec(v_traceState_2191_);
v___x_2206_ = lean_box(0);
v_isShared_2207_ = v_isSharedCheck_2219_;
goto v_resetjp_2205_;
}
v_resetjp_2205_:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2212_; 
v___x_2208_ = lean_box(0);
v___x_2209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2209_, 0, v_ref_2164_);
lean_ctor_set(v___x_2209_, 1, v___y_2188_);
v___x_2210_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2162_, v___x_2209_);
if (v_isShared_2207_ == 0)
{
lean_ctor_set(v___x_2206_, 0, v___x_2210_);
v___x_2212_ = v___x_2206_;
goto v_reusejp_2211_;
}
else
{
lean_object* v_reuseFailAlloc_2218_; 
v_reuseFailAlloc_2218_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2218_, 0, v___x_2210_);
lean_ctor_set_uint64(v_reuseFailAlloc_2218_, sizeof(void*)*1, v_tid_2204_);
v___x_2212_ = v_reuseFailAlloc_2218_;
goto v_reusejp_2211_;
}
v_reusejp_2211_:
{
lean_object* v___x_2214_; 
if (v_isShared_2203_ == 0)
{
lean_ctor_set(v___x_2202_, 4, v___x_2212_);
v___x_2214_ = v___x_2202_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2217_; 
v_reuseFailAlloc_2217_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2217_, 0, v_env_2192_);
lean_ctor_set(v_reuseFailAlloc_2217_, 1, v_nextMacroScope_2193_);
lean_ctor_set(v_reuseFailAlloc_2217_, 2, v_ngen_2194_);
lean_ctor_set(v_reuseFailAlloc_2217_, 3, v_auxDeclNGen_2195_);
lean_ctor_set(v_reuseFailAlloc_2217_, 4, v___x_2212_);
lean_ctor_set(v_reuseFailAlloc_2217_, 5, v_cache_2196_);
lean_ctor_set(v_reuseFailAlloc_2217_, 6, v_recordedDeps_2197_);
lean_ctor_set(v_reuseFailAlloc_2217_, 7, v_messages_2198_);
lean_ctor_set(v_reuseFailAlloc_2217_, 8, v_infoState_2199_);
lean_ctor_set(v_reuseFailAlloc_2217_, 9, v_snapshotTasks_2200_);
v___x_2214_ = v_reuseFailAlloc_2217_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
lean_object* v___x_2215_; uint8_t v_tag_2216_; 
v___x_2215_ = lean_st_ref_put(v___y_2169_, v___x_2214_);
v_tag_2216_ = 0;
struct lean_results_1 _res = {v___x_2208_, v_tag_2216_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2___redArg___boxed(lean_object* v_oldTraces_2222_, lean_object* v_data_2223_, lean_object* v_ref_2224_, lean_object* v_msg_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_){
_start:
{
lean_object* v_res_2231_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2___redArg(v_oldTraces_2222_, v_data_2223_, v_ref_2224_, v_msg_2225_, v___y_2226_, v___y_2227_, v___y_2228_, v___y_2229_);
v_res_2231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2231_, 0, _res.v0);
}
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2228_);
lean_dec(v___y_2227_);
lean_dec_ref(v___y_2226_);
return v_res_2231_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1(void){
_start:
{
lean_object* v___x_2233_; lean_object* v___x_2234_; 
v___x_2233_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__0));
v___x_2234_ = l_Lean_stringToMessageData(v___x_2233_);
return v___x_2234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2(lean_object* v_cls_2235_, uint8_t v_collapsed_2236_, lean_object* v_tag_2237_, lean_object* v_opts_2238_, uint8_t v_clsEnabled_2239_, lean_object* v_oldTraces_2240_, lean_object* v_msg_2241_, lean_object* v_resStartStop_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_){
_start:
{
lean_object* v_fst_2253_; lean_object* v_snd_2254_; lean_object* v___y_2256_; lean_object* v___y_2257_; lean_object* v_data_2258_; lean_object* v_fst_2264_; lean_object* v_snd_2265_; lean_object* v___x_2266_; uint8_t v___x_2267_; lean_object* v___y_2269_; lean_object* v_a_2270_; uint8_t v___y_2285_; double v___y_2318_; 
v_fst_2253_ = lean_ctor_get(v_resStartStop_2242_, 0);
lean_inc(v_fst_2253_);
v_snd_2254_ = lean_ctor_get(v_resStartStop_2242_, 1);
lean_inc(v_snd_2254_);
lean_dec_ref(v_resStartStop_2242_);
v_fst_2264_ = lean_ctor_get(v_snd_2254_, 0);
lean_inc(v_fst_2264_);
v_snd_2265_ = lean_ctor_get(v_snd_2254_, 1);
lean_inc(v_snd_2265_);
lean_dec(v_snd_2254_);
v___x_2266_ = l_Lean_trace_profiler;
v___x_2267_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_opts_2238_, v___x_2266_);
if (v___x_2267_ == 0)
{
v___y_2285_ = v___x_2267_;
goto v___jp_2284_;
}
else
{
lean_object* v___x_2323_; uint8_t v___x_2324_; 
v___x_2323_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2324_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_opts_2238_, v___x_2323_);
if (v___x_2324_ == 0)
{
lean_object* v___x_2325_; lean_object* v___x_2326_; double v___x_2327_; double v___x_2328_; double v___x_2329_; 
v___x_2325_ = l_Lean_trace_profiler_threshold;
v___x_2326_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v_opts_2238_, v___x_2325_);
v___x_2327_ = lean_float_of_nat(v___x_2326_);
lean_dec(v___x_2326_);
v___x_2328_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2329_ = lean_float_div(v___x_2327_, v___x_2328_);
v___y_2318_ = v___x_2329_;
goto v___jp_2317_;
}
else
{
lean_object* v___x_2330_; lean_object* v___x_2331_; double v___x_2332_; 
v___x_2330_ = l_Lean_trace_profiler_threshold;
v___x_2331_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v_opts_2238_, v___x_2330_);
v___x_2332_ = lean_float_of_nat(v___x_2331_);
lean_dec(v___x_2331_);
v___y_2318_ = v___x_2332_;
goto v___jp_2317_;
}
}
v___jp_2255_:
{
lean_object* v___y_2259_; uint8_t v___y_2260_; 
lean_inc(v___y_2256_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2___redArg(v_oldTraces_2240_, v_data_2258_, v___y_2256_, v___y_2257_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_);
v___y_2259_ = _res.v0;
v___y_2260_ = _res.v1;
}
if (v___y_2260_ == 0)
{
lean_object* v___y_2261_; uint8_t v___y_2262_; 
lean_dec(v___y_2259_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3___redArg(v_fst_2253_);
v___y_2261_ = _res.v0;
v___y_2262_ = _res.v1;
}
lean_dec(v_fst_2253_);
struct lean_results_1 _res = {v___y_2261_, v___y_2262_};
return _res;
}
else
{
uint8_t v_tag_2263_; 
lean_dec(v_fst_2253_);
v_tag_2263_ = 1;
struct lean_results_1 _res = {v___y_2259_, v_tag_2263_};
return _res;
}
}
v___jp_2268_:
{
uint8_t v_result_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; double v___x_2274_; lean_object* v_data_2275_; 
v_result_2271_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__4(v_fst_2253_);
v___x_2272_ = lean_box(v_result_2271_);
v___x_2273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2273_, 0, v___x_2272_);
v___x_2274_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2237_);
lean_inc_ref(v___x_2273_);
lean_inc(v_cls_2235_);
v_data_2275_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2275_, 0, v_cls_2235_);
lean_ctor_set(v_data_2275_, 1, v___x_2273_);
lean_ctor_set(v_data_2275_, 2, v_tag_2237_);
lean_ctor_set_float(v_data_2275_, sizeof(void*)*3, v___x_2274_);
lean_ctor_set_float(v_data_2275_, sizeof(void*)*3 + 8, v___x_2274_);
lean_ctor_set_uint8(v_data_2275_, sizeof(void*)*3 + 16, v_collapsed_2236_);
if (v___x_2267_ == 0)
{
lean_dec_ref_known(v___x_2273_, 1);
lean_dec(v_snd_2265_);
lean_dec(v_fst_2264_);
lean_dec_ref(v_tag_2237_);
lean_dec(v_cls_2235_);
v___y_2256_ = v___y_2269_;
v___y_2257_ = v_a_2270_;
v_data_2258_ = v_data_2275_;
goto v___jp_2255_;
}
else
{
lean_object* v_data_2276_; double v___x_2277_; double v___x_2278_; 
lean_dec_ref_known(v_data_2275_, 3);
v_data_2276_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2276_, 0, v_cls_2235_);
lean_ctor_set(v_data_2276_, 1, v___x_2273_);
lean_ctor_set(v_data_2276_, 2, v_tag_2237_);
v___x_2277_ = lean_unbox_float(v_fst_2264_);
lean_dec(v_fst_2264_);
lean_ctor_set_float(v_data_2276_, sizeof(void*)*3, v___x_2277_);
v___x_2278_ = lean_unbox_float(v_snd_2265_);
lean_dec(v_snd_2265_);
lean_ctor_set_float(v_data_2276_, sizeof(void*)*3 + 8, v___x_2278_);
lean_ctor_set_uint8(v_data_2276_, sizeof(void*)*3 + 16, v_collapsed_2236_);
v___y_2256_ = v___y_2269_;
v___y_2257_ = v_a_2270_;
v_data_2258_ = v_data_2276_;
goto v___jp_2255_;
}
}
v___jp_2279_:
{
lean_object* v_ref_2280_; lean_object* v___x_2281_; 
v_ref_2280_ = lean_ctor_get(v___y_2250_, 2);
lean_inc(v___y_2251_);
lean_inc_ref(v___y_2250_);
lean_inc(v___y_2249_);
lean_inc_ref(v___y_2248_);
lean_inc(v___y_2247_);
lean_inc_ref(v___y_2246_);
lean_inc(v___y_2245_);
lean_inc_ref(v___y_2244_);
lean_inc(v___y_2243_);
lean_inc(v_fst_2253_);
v___x_2281_ = lean_apply_11(v_msg_2241_, v_fst_2253_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, lean_box(0));
if (lean_ptr_tag(v___x_2281_) == 0)
{
lean_object* v_a_2282_; 
v_a_2282_ = lean_ctor_get(v___x_2281_, 0);
lean_inc(v_a_2282_);
lean_dec_ref_known(v___x_2281_, 1);
v___y_2269_ = v_ref_2280_;
v_a_2270_ = v_a_2282_;
goto v___jp_2268_;
}
else
{
lean_object* v___x_2283_; 
lean_dec_ref_known(v___x_2281_, 1);
v___x_2283_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1);
v___y_2269_ = v_ref_2280_;
v_a_2270_ = v___x_2283_;
goto v___jp_2268_;
}
}
v___jp_2284_:
{
if (v_clsEnabled_2239_ == 0)
{
if (v___y_2285_ == 0)
{
lean_object* v___x_2286_; lean_object* v_traceState_2287_; lean_object* v_env_2288_; lean_object* v_nextMacroScope_2289_; lean_object* v_ngen_2290_; lean_object* v_auxDeclNGen_2291_; lean_object* v_cache_2292_; lean_object* v_recordedDeps_2293_; lean_object* v_messages_2294_; lean_object* v_infoState_2295_; lean_object* v_snapshotTasks_2296_; lean_object* v___x_2298_; uint8_t v_isShared_2299_; uint8_t v_isSharedCheck_2316_; 
lean_dec(v_snd_2265_);
lean_dec(v_fst_2264_);
lean_dec_ref(v_msg_2241_);
lean_dec_ref(v_tag_2237_);
lean_dec(v_cls_2235_);
v___x_2286_ = lean_st_ref_take(v___y_2251_);
v_traceState_2287_ = lean_ctor_get(v___x_2286_, 4);
v_env_2288_ = lean_ctor_get(v___x_2286_, 0);
v_nextMacroScope_2289_ = lean_ctor_get(v___x_2286_, 1);
v_ngen_2290_ = lean_ctor_get(v___x_2286_, 2);
v_auxDeclNGen_2291_ = lean_ctor_get(v___x_2286_, 3);
v_cache_2292_ = lean_ctor_get(v___x_2286_, 5);
v_recordedDeps_2293_ = lean_ctor_get(v___x_2286_, 6);
v_messages_2294_ = lean_ctor_get(v___x_2286_, 7);
v_infoState_2295_ = lean_ctor_get(v___x_2286_, 8);
v_snapshotTasks_2296_ = lean_ctor_get(v___x_2286_, 9);
v_isSharedCheck_2316_ = !lean_is_exclusive(v___x_2286_);
if (v_isSharedCheck_2316_ == 0)
{
v___x_2298_ = v___x_2286_;
v_isShared_2299_ = v_isSharedCheck_2316_;
goto v_resetjp_2297_;
}
else
{
lean_inc(v_snapshotTasks_2296_);
lean_inc(v_infoState_2295_);
lean_inc(v_messages_2294_);
lean_inc(v_recordedDeps_2293_);
lean_inc(v_cache_2292_);
lean_inc(v_traceState_2287_);
lean_inc(v_auxDeclNGen_2291_);
lean_inc(v_ngen_2290_);
lean_inc(v_nextMacroScope_2289_);
lean_inc(v_env_2288_);
lean_dec(v___x_2286_);
v___x_2298_ = lean_box(0);
v_isShared_2299_ = v_isSharedCheck_2316_;
goto v_resetjp_2297_;
}
v_resetjp_2297_:
{
uint64_t v_tid_2300_; lean_object* v_traces_2301_; lean_object* v___x_2303_; uint8_t v_isShared_2304_; uint8_t v_isSharedCheck_2315_; 
v_tid_2300_ = lean_ctor_get_uint64(v_traceState_2287_, sizeof(void*)*1);
v_traces_2301_ = lean_ctor_get(v_traceState_2287_, 0);
v_isSharedCheck_2315_ = !lean_is_exclusive(v_traceState_2287_);
if (v_isSharedCheck_2315_ == 0)
{
v___x_2303_ = v_traceState_2287_;
v_isShared_2304_ = v_isSharedCheck_2315_;
goto v_resetjp_2302_;
}
else
{
lean_inc(v_traces_2301_);
lean_dec(v_traceState_2287_);
v___x_2303_ = lean_box(0);
v_isShared_2304_ = v_isSharedCheck_2315_;
goto v_resetjp_2302_;
}
v_resetjp_2302_:
{
lean_object* v___x_2305_; lean_object* v___x_2307_; 
v___x_2305_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2240_, v_traces_2301_);
lean_dec_ref(v_traces_2301_);
if (v_isShared_2304_ == 0)
{
lean_ctor_set(v___x_2303_, 0, v___x_2305_);
v___x_2307_ = v___x_2303_;
goto v_reusejp_2306_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v___x_2305_);
lean_ctor_set_uint64(v_reuseFailAlloc_2314_, sizeof(void*)*1, v_tid_2300_);
v___x_2307_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2306_;
}
v_reusejp_2306_:
{
lean_object* v___x_2309_; 
if (v_isShared_2299_ == 0)
{
lean_ctor_set(v___x_2298_, 4, v___x_2307_);
v___x_2309_ = v___x_2298_;
goto v_reusejp_2308_;
}
else
{
lean_object* v_reuseFailAlloc_2313_; 
v_reuseFailAlloc_2313_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2313_, 0, v_env_2288_);
lean_ctor_set(v_reuseFailAlloc_2313_, 1, v_nextMacroScope_2289_);
lean_ctor_set(v_reuseFailAlloc_2313_, 2, v_ngen_2290_);
lean_ctor_set(v_reuseFailAlloc_2313_, 3, v_auxDeclNGen_2291_);
lean_ctor_set(v_reuseFailAlloc_2313_, 4, v___x_2307_);
lean_ctor_set(v_reuseFailAlloc_2313_, 5, v_cache_2292_);
lean_ctor_set(v_reuseFailAlloc_2313_, 6, v_recordedDeps_2293_);
lean_ctor_set(v_reuseFailAlloc_2313_, 7, v_messages_2294_);
lean_ctor_set(v_reuseFailAlloc_2313_, 8, v_infoState_2295_);
lean_ctor_set(v_reuseFailAlloc_2313_, 9, v_snapshotTasks_2296_);
v___x_2309_ = v_reuseFailAlloc_2313_;
goto v_reusejp_2308_;
}
v_reusejp_2308_:
{
lean_object* v___x_2310_; lean_object* v___y_2311_; uint8_t v___y_2312_; 
v___x_2310_ = lean_st_ref_put(v___y_2251_, v___x_2309_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3___redArg(v_fst_2253_);
v___y_2311_ = _res.v0;
v___y_2312_ = _res.v1;
}
lean_dec(v_fst_2253_);
struct lean_results_1 _res = {v___y_2311_, v___y_2312_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2279_;
}
}
else
{
goto v___jp_2279_;
}
}
v___jp_2317_:
{
double v___x_2319_; double v___x_2320_; double v___x_2321_; uint8_t v___x_2322_; 
v___x_2319_ = lean_unbox_float(v_snd_2265_);
v___x_2320_ = lean_unbox_float(v_fst_2264_);
v___x_2321_ = lean_float_sub(v___x_2319_, v___x_2320_);
v___x_2322_ = lean_float_decLt(v___y_2318_, v___x_2321_);
v___y_2285_ = v___x_2322_;
goto v___jp_2284_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___boxed(lean_object** _args){
lean_object* v_cls_2333_ = _args[0];
lean_object* v_collapsed_2334_ = _args[1];
lean_object* v_tag_2335_ = _args[2];
lean_object* v_opts_2336_ = _args[3];
lean_object* v_clsEnabled_2337_ = _args[4];
lean_object* v_oldTraces_2338_ = _args[5];
lean_object* v_msg_2339_ = _args[6];
lean_object* v_resStartStop_2340_ = _args[7];
lean_object* v___y_2341_ = _args[8];
lean_object* v___y_2342_ = _args[9];
lean_object* v___y_2343_ = _args[10];
lean_object* v___y_2344_ = _args[11];
lean_object* v___y_2345_ = _args[12];
lean_object* v___y_2346_ = _args[13];
lean_object* v___y_2347_ = _args[14];
lean_object* v___y_2348_ = _args[15];
lean_object* v___y_2349_ = _args[16];
lean_object* v___y_2350_ = _args[17];
_start:
{
uint8_t v_collapsed_boxed_2351_; uint8_t v_clsEnabled_boxed_2352_; lean_object* v_res_2353_; 
v_collapsed_boxed_2351_ = lean_unbox(v_collapsed_2334_);
v_clsEnabled_boxed_2352_ = lean_unbox(v_clsEnabled_2337_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2(v_cls_2333_, v_collapsed_boxed_2351_, v_tag_2335_, v_opts_2336_, v_clsEnabled_boxed_2352_, v_oldTraces_2338_, v_msg_2339_, v_resStartStop_2340_, v___y_2341_, v___y_2342_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_);
v_res_2353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2353_, 0, _res.v0);
}
lean_dec(v___y_2349_);
lean_dec_ref(v___y_2348_);
lean_dec(v___y_2347_);
lean_dec_ref(v___y_2346_);
lean_dec(v___y_2345_);
lean_dec_ref(v___y_2344_);
lean_dec(v___y_2343_);
lean_dec_ref(v___y_2342_);
lean_dec(v___y_2341_);
lean_dec_ref(v_opts_2336_);
return v_res_2353_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1(void){
_start:
{
lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; 
v___x_2355_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__2));
v___x_2356_ = lean_unsigned_to_nat(48u);
v___x_2357_ = lean_unsigned_to_nat(282u);
v___x_2358_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__0));
v___x_2359_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__3___closed__0));
v___x_2360_ = l_mkPanicMessageWithDecl(v___x_2359_, v___x_2358_, v___x_2357_, v___x_2356_, v___x_2355_);
return v___x_2360_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj(lean_object* v_e_2361_, lean_object* v_a_2362_, lean_object* v_a_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_){
_start:
{
uint8_t v___y_2373_; uint8_t v___y_2374_; lean_object* v___y_2375_; lean_object* v_a_2376_; uint8_t v___y_2380_; lean_object* v___y_2381_; lean_object* v_a_2382_; 
if (lean_ptr_tag(v_e_2361_) == 11)
{
lean_object* v_typeName_2386_; lean_object* v_idx_2387_; lean_object* v_struct_2388_; lean_object* v_res_2390_; lean_object* v___y_2391_; lean_object* v___y_2392_; lean_object* v___y_2393_; lean_object* v___y_2394_; lean_object* v___y_2395_; lean_object* v___y_2396_; lean_object* v___y_2397_; lean_object* v___y_2398_; lean_object* v___y_2399_; lean_object* v_toCold_2499_; lean_object* v_options_2500_; uint8_t v_hasTrace_2501_; 
v_typeName_2386_ = lean_ctor_get(v_e_2361_, 0);
v_idx_2387_ = lean_ctor_get(v_e_2361_, 1);
v_struct_2388_ = lean_ctor_get(v_e_2361_, 2);
v_toCold_2499_ = lean_ctor_get(v_a_2369_, 0);
v_options_2500_ = lean_ctor_get(v_toCold_2499_, 2);
v_hasTrace_2501_ = lean_ctor_get_uint8(v_options_2500_, sizeof(void*)*1);
if (v_hasTrace_2501_ == 0)
{
lean_object* v___x_2502_; 
lean_inc_ref(v_struct_2388_);
v___x_2502_ = lean_sym_simp(v_struct_2388_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
if (lean_ptr_tag(v___x_2502_) == 0)
{
lean_object* v_a_2503_; 
v_a_2503_ = lean_ctor_get(v___x_2502_, 0);
lean_inc(v_a_2503_);
lean_dec_ref_known(v___x_2502_, 1);
v_res_2390_ = v_a_2503_;
v___y_2391_ = v_a_2362_;
v___y_2392_ = v_a_2363_;
v___y_2393_ = v_a_2364_;
v___y_2394_ = v_a_2365_;
v___y_2395_ = v_a_2366_;
v___y_2396_ = v_a_2367_;
v___y_2397_ = v_a_2368_;
v___y_2398_ = v_a_2369_;
v___y_2399_ = v_a_2370_;
goto v___jp_2389_;
}
else
{
lean_dec_ref_known(v_e_2361_, 3);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2502_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2502_);
lean_dec_ref(v___x_2502_);
return _res;
}
}
else
{
lean_object* v_inheritedTraceOptions_2504_; lean_object* v___f_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; uint8_t v___x_2509_; lean_object* v___y_2511_; lean_object* v___y_2512_; lean_object* v_a_2513_; lean_object* v___y_2527_; lean_object* v___y_2528_; lean_object* v_a_2529_; lean_object* v___y_2532_; lean_object* v___y_2533_; lean_object* v_a_2534_; lean_object* v___y_2537_; uint8_t v___y_2538_; uint8_t v___y_2539_; lean_object* v___y_2540_; lean_object* v___y_2541_; lean_object* v_a_2542_; lean_object* v___y_2545_; lean_object* v___y_2546_; lean_object* v___y_2547_; uint8_t v___y_2551_; lean_object* v___y_2552_; uint8_t v___y_2553_; lean_object* v___y_2554_; lean_object* v___y_2555_; lean_object* v_a_2556_; lean_object* v___y_2559_; lean_object* v___y_2560_; lean_object* v_a_2561_; lean_object* v___y_2572_; lean_object* v___y_2573_; lean_object* v_a_2574_; lean_object* v___y_2577_; lean_object* v___y_2578_; lean_object* v_a_2579_; lean_object* v___y_2582_; uint8_t v___y_2583_; lean_object* v___y_2584_; uint8_t v___y_2585_; lean_object* v___y_2586_; lean_object* v_a_2587_; lean_object* v___y_2590_; lean_object* v___y_2591_; lean_object* v___y_2592_; lean_object* v___y_2596_; lean_object* v___y_2597_; uint8_t v___y_2598_; lean_object* v___y_2599_; lean_object* v_a_2600_; 
v_inheritedTraceOptions_2504_ = lean_ctor_get(v_toCold_2499_, 11);
lean_inc_ref(v_e_2361_);
lean_inc(v_idx_2387_);
lean_inc(v_typeName_2386_);
v___f_2505_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__2___boxed), 14, 3);
lean_closure_set(v___f_2505_, 0, v_typeName_2386_);
lean_closure_set(v___f_2505_, 1, v_idx_2387_);
lean_closure_set(v___f_2505_, 2, v_e_2361_);
v___x_2506_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2));
v___x_2507_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__0));
v___x_2508_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3);
v___x_2509_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2504_, v_options_2500_, v___x_2508_);
if (v___x_2509_ == 0)
{
lean_object* v___x_2771_; uint8_t v___x_2772_; 
v___x_2771_ = l_Lean_trace_profiler;
v___x_2772_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_options_2500_, v___x_2771_);
if (v___x_2772_ == 0)
{
lean_object* v___x_2773_; 
lean_dec_ref(v___f_2505_);
lean_inc_ref(v_struct_2388_);
v___x_2773_ = lean_sym_simp(v_struct_2388_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
if (lean_ptr_tag(v___x_2773_) == 0)
{
lean_object* v_a_2774_; 
v_a_2774_ = lean_ctor_get(v___x_2773_, 0);
lean_inc(v_a_2774_);
lean_dec_ref_known(v___x_2773_, 1);
v_res_2390_ = v_a_2774_;
v___y_2391_ = v_a_2362_;
v___y_2392_ = v_a_2363_;
v___y_2393_ = v_a_2364_;
v___y_2394_ = v_a_2365_;
v___y_2395_ = v_a_2366_;
v___y_2396_ = v_a_2367_;
v___y_2397_ = v_a_2368_;
v___y_2398_ = v_a_2369_;
v___y_2399_ = v_a_2370_;
goto v___jp_2389_;
}
else
{
lean_dec_ref_known(v_e_2361_, 3);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2773_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2773_);
lean_dec_ref(v___x_2773_);
return _res;
}
}
else
{
goto v___jp_2603_;
}
}
else
{
goto v___jp_2603_;
}
v___jp_2510_:
{
lean_object* v___x_2514_; double v___x_2515_; double v___x_2516_; double v___x_2517_; double v___x_2518_; double v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; 
v___x_2514_ = lean_io_mono_nanos_now();
v___x_2515_ = lean_float_of_nat(v___y_2511_);
lean_dec(v___y_2511_);
v___x_2516_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2517_ = lean_float_div(v___x_2515_, v___x_2516_);
v___x_2518_ = lean_float_of_nat(v___x_2514_);
lean_dec(v___x_2514_);
v___x_2519_ = lean_float_div(v___x_2518_, v___x_2516_);
v___x_2520_ = lean_box_float(v___x_2517_);
v___x_2521_ = lean_box_float(v___x_2519_);
v___x_2522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2522_, 0, v___x_2520_);
lean_ctor_set(v___x_2522_, 1, v___x_2521_);
v___x_2523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2523_, 0, v_a_2513_);
lean_ctor_set(v___x_2523_, 1, v___x_2522_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2(v___x_2506_, v_hasTrace_2501_, v___x_2507_, v_options_2500_, v___x_2509_, v___y_2512_, v___f_2505_, v___x_2523_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
}
v___jp_2526_:
{
lean_object* v___x_2530_; 
v___x_2530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2530_, 0, v_a_2529_);
v___y_2511_ = v___y_2527_;
v___y_2512_ = v___y_2528_;
v_a_2513_ = v___x_2530_;
goto v___jp_2510_;
}
v___jp_2531_:
{
lean_object* v___x_2535_; 
v___x_2535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2535_, 0, v_a_2534_);
v___y_2511_ = v___y_2532_;
v___y_2512_ = v___y_2533_;
v_a_2513_ = v___x_2535_;
goto v___jp_2510_;
}
v___jp_2536_:
{
lean_object* v___x_2543_; 
v___x_2543_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2543_, 0, v_a_2542_);
lean_ctor_set(v___x_2543_, 1, v___y_2541_);
lean_ctor_set_uint8(v___x_2543_, sizeof(void*)*2, v___y_2539_);
lean_ctor_set_uint8(v___x_2543_, sizeof(void*)*2 + 1, v___y_2538_);
v___y_2532_ = v___y_2537_;
v___y_2533_ = v___y_2540_;
v_a_2534_ = v___x_2543_;
goto v___jp_2531_;
}
v___jp_2544_:
{
if (lean_ptr_tag(v___y_2547_) == 0)
{
lean_object* v_a_2548_; 
v_a_2548_ = lean_ctor_get(v___y_2547_, 0);
lean_inc(v_a_2548_);
lean_dec_ref_known(v___y_2547_, 1);
v___y_2532_ = v___y_2545_;
v___y_2533_ = v___y_2546_;
v_a_2534_ = v_a_2548_;
goto v___jp_2531_;
}
else
{
lean_object* v_a_2549_; 
v_a_2549_ = lean_ctor_get(v___y_2547_, 0);
lean_inc(v_a_2549_);
lean_dec_ref_known(v___y_2547_, 1);
v___y_2527_ = v___y_2545_;
v___y_2528_ = v___y_2546_;
v_a_2529_ = v_a_2549_;
goto v___jp_2526_;
}
}
v___jp_2550_:
{
lean_object* v___x_2557_; 
v___x_2557_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2557_, 0, v_a_2556_);
lean_ctor_set(v___x_2557_, 1, v___y_2554_);
lean_ctor_set_uint8(v___x_2557_, sizeof(void*)*2, v___y_2553_);
lean_ctor_set_uint8(v___x_2557_, sizeof(void*)*2 + 1, v___y_2551_);
v___y_2532_ = v___y_2552_;
v___y_2533_ = v___y_2555_;
v_a_2534_ = v___x_2557_;
goto v___jp_2531_;
}
v___jp_2558_:
{
lean_object* v___x_2562_; double v___x_2563_; double v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; 
v___x_2562_ = lean_io_get_num_heartbeats();
v___x_2563_ = lean_float_of_nat(v___y_2559_);
lean_dec(v___y_2559_);
v___x_2564_ = lean_float_of_nat(v___x_2562_);
lean_dec(v___x_2562_);
v___x_2565_ = lean_box_float(v___x_2563_);
v___x_2566_ = lean_box_float(v___x_2564_);
v___x_2567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2567_, 0, v___x_2565_);
lean_ctor_set(v___x_2567_, 1, v___x_2566_);
v___x_2568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2568_, 0, v_a_2561_);
lean_ctor_set(v___x_2568_, 1, v___x_2567_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2(v___x_2506_, v_hasTrace_2501_, v___x_2507_, v_options_2500_, v___x_2509_, v___y_2560_, v___f_2505_, v___x_2568_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
}
v___jp_2571_:
{
lean_object* v___x_2575_; 
v___x_2575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2575_, 0, v_a_2574_);
v___y_2559_ = v___y_2572_;
v___y_2560_ = v___y_2573_;
v_a_2561_ = v___x_2575_;
goto v___jp_2558_;
}
v___jp_2576_:
{
lean_object* v___x_2580_; 
v___x_2580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2580_, 0, v_a_2579_);
v___y_2559_ = v___y_2577_;
v___y_2560_ = v___y_2578_;
v_a_2561_ = v___x_2580_;
goto v___jp_2558_;
}
v___jp_2581_:
{
lean_object* v___x_2588_; 
v___x_2588_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2588_, 0, v_a_2587_);
lean_ctor_set(v___x_2588_, 1, v___y_2582_);
lean_ctor_set_uint8(v___x_2588_, sizeof(void*)*2, v___y_2585_);
lean_ctor_set_uint8(v___x_2588_, sizeof(void*)*2 + 1, v___y_2583_);
v___y_2577_ = v___y_2584_;
v___y_2578_ = v___y_2586_;
v_a_2579_ = v___x_2588_;
goto v___jp_2576_;
}
v___jp_2589_:
{
if (lean_ptr_tag(v___y_2592_) == 0)
{
lean_object* v_a_2593_; 
v_a_2593_ = lean_ctor_get(v___y_2592_, 0);
lean_inc(v_a_2593_);
lean_dec_ref_known(v___y_2592_, 1);
v___y_2577_ = v___y_2590_;
v___y_2578_ = v___y_2591_;
v_a_2579_ = v_a_2593_;
goto v___jp_2576_;
}
else
{
lean_object* v_a_2594_; 
v_a_2594_ = lean_ctor_get(v___y_2592_, 0);
lean_inc(v_a_2594_);
lean_dec_ref_known(v___y_2592_, 1);
v___y_2572_ = v___y_2590_;
v___y_2573_ = v___y_2591_;
v_a_2574_ = v_a_2594_;
goto v___jp_2571_;
}
}
v___jp_2595_:
{
uint8_t v___x_2601_; lean_object* v___x_2602_; 
v___x_2601_ = 0;
v___x_2602_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2602_, 0, v_a_2600_);
lean_ctor_set(v___x_2602_, 1, v___y_2596_);
lean_ctor_set_uint8(v___x_2602_, sizeof(void*)*2, v___y_2598_);
lean_ctor_set_uint8(v___x_2602_, sizeof(void*)*2 + 1, v___x_2601_);
v___y_2577_ = v___y_2597_;
v___y_2578_ = v___y_2599_;
v_a_2579_ = v___x_2602_;
goto v___jp_2576_;
}
v___jp_2603_:
{
lean_object* v___y_2604_; uint8_t v___y_2605_; lean_object* v___x_2606_; uint8_t v___x_2607_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg(v_a_2370_);
v___y_2604_ = _res.v0;
v___y_2605_ = _res.v1;
}
v___x_2606_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2607_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_options_2500_, v___x_2606_);
if (v___x_2607_ == 0)
{
lean_object* v___x_2608_; lean_object* v___x_2609_; 
v___x_2608_ = lean_io_mono_nanos_now();
lean_inc_ref(v_struct_2388_);
v___x_2609_ = lean_sym_simp(v_struct_2388_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
if (lean_ptr_tag(v___x_2609_) == 0)
{
lean_object* v_a_2610_; 
v_a_2610_ = lean_ctor_get(v___x_2609_, 0);
lean_inc(v_a_2610_);
lean_dec_ref_known(v___x_2609_, 1);
if (lean_obj_tag(v_a_2610_) == 0)
{
uint8_t v_contextDependent_2611_; uint8_t v___x_2612_; lean_object* v___x_2613_; lean_object* v___f_2614_; lean_object* v___y_2615_; uint8_t v___y_2616_; 
v_contextDependent_2611_ = lean_ctor_get_uint8(v_a_2610_, 1);
lean_dec_ref_known(v_a_2610_, 0);
v___x_2612_ = 1;
v___x_2613_ = lean_box(v___x_2612_);
lean_inc_ref(v_e_2361_);
v___f_2614_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2614_, 0, v___x_2613_);
lean_closure_set(v___f_2614_, 1, v_e_2361_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_2614_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2615_ = _res.v0;
v___y_2616_ = _res.v1;
}
if (v___y_2616_ == 0)
{
if (lean_obj_tag(v___y_2615_) == 1)
{
lean_object* v_val_2617_; lean_object* v___y_2618_; uint8_t v___y_2619_; 
lean_dec_ref_known(v_e_2361_, 3);
v_val_2617_ = lean_ctor_get(v___y_2615_, 0);
lean_inc(v_val_2617_);
lean_dec_ref_known(v___y_2615_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_2617_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2618_ = _res.v0;
v___y_2619_ = _res.v1;
}
if (v___y_2619_ == 0)
{
lean_object* v___y_2620_; uint8_t v___y_2621_; 
lean_inc(v___y_2618_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v___y_2618_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2620_ = _res.v0;
v___y_2621_ = _res.v1;
}
if (v___y_2621_ == 0)
{
lean_object* v___x_2622_; 
v___x_2622_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2622_, 0, v___y_2618_);
lean_ctor_set(v___x_2622_, 1, v___y_2620_);
lean_ctor_set_uint8(v___x_2622_, sizeof(void*)*2, v_contextDependent_2611_);
lean_ctor_set_uint8(v___x_2622_, sizeof(void*)*2 + 1, v___x_2607_);
v___y_2532_ = v___x_2608_;
v___y_2533_ = v___y_2604_;
v_a_2534_ = v___x_2622_;
goto v___jp_2531_;
}
else
{
lean_dec(v___y_2618_);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2620_;
goto v___jp_2526_;
}
}
else
{
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2618_;
goto v___jp_2526_;
}
}
else
{
lean_object* v___x_2623_; 
lean_dec(v___y_2615_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg(v_e_2361_, v_contextDependent_2611_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___x_2623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2623_, 0, _res.v0);
}
v___y_2545_ = v___x_2608_;
v___y_2546_ = v___y_2604_;
v___y_2547_ = v___x_2623_;
goto v___jp_2544_;
}
}
else
{
lean_dec_ref_known(v_e_2361_, 3);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2615_;
goto v___jp_2526_;
}
}
else
{
lean_object* v_e_x27_2624_; lean_object* v_proof_2625_; uint8_t v_contextDependent_2626_; lean_object* v___x_2628_; uint8_t v_isShared_2629_; uint8_t v_isSharedCheck_2687_; 
v_e_x27_2624_ = lean_ctor_get(v_a_2610_, 0);
v_proof_2625_ = lean_ctor_get(v_a_2610_, 1);
v_contextDependent_2626_ = lean_ctor_get_uint8(v_a_2610_, sizeof(void*)*2 + 1);
v_isSharedCheck_2687_ = !lean_is_exclusive(v_a_2610_);
if (v_isSharedCheck_2687_ == 0)
{
v___x_2628_ = v_a_2610_;
v_isShared_2629_ = v_isSharedCheck_2687_;
goto v_resetjp_2627_;
}
else
{
lean_inc(v_proof_2625_);
lean_inc(v_e_x27_2624_);
lean_dec(v_a_2610_);
v___x_2628_ = lean_box(0);
v_isShared_2629_ = v_isSharedCheck_2687_;
goto v_resetjp_2627_;
}
v_resetjp_2627_:
{
lean_object* v___y_2630_; uint8_t v___y_2631_; 
lean_inc_ref(v_e_x27_2624_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_x27_2624_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2630_ = _res.v0;
v___y_2631_ = _res.v1;
}
if (v___y_2631_ == 0)
{
lean_object* v___x_2632_; uint8_t v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___y_2637_; uint8_t v___y_2638_; 
v___x_2632_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__3));
v___x_2633_ = 0;
v___x_2634_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1);
lean_inc(v_idx_2387_);
lean_inc(v_typeName_2386_);
v___x_2635_ = l_Lean_Expr_proj___override(v_typeName_2386_, v_idx_2387_, v___x_2634_);
v___x_2636_ = l_Lean_mkLambda(v___x_2632_, v___x_2633_, v___y_2630_, v___x_2635_);
lean_inc_ref(v___x_2636_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v___x_2636_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2637_ = _res.v0;
v___y_2638_ = _res.v1;
}
if (v___y_2638_ == 0)
{
uint8_t v___x_2639_; 
v___x_2639_ = l_Lean_Expr_isArrow(v___y_2637_);
if (v___x_2639_ == 0)
{
uint8_t v___x_2640_; lean_object* v___x_2641_; lean_object* v___f_2642_; lean_object* v___y_2643_; uint8_t v___y_2644_; 
lean_dec(v___y_2637_);
v___x_2640_ = 1;
v___x_2641_ = lean_box(v___x_2640_);
lean_inc_ref(v_e_2361_);
v___f_2642_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2642_, 0, v___x_2641_);
lean_closure_set(v___f_2642_, 1, v_e_2361_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_2642_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2643_ = _res.v0;
v___y_2644_ = _res.v1;
}
if (v___y_2644_ == 0)
{
if (!lean_is_scalar(v___y_2643_))
{
lean_object* v_val_2660_; lean_object* v___y_2661_; uint8_t v___y_2662_; 
lean_dec_ref(v___x_2636_);
lean_dec_ref(v_proof_2625_);
lean_dec_ref(v_e_x27_2624_);
lean_dec_ref_known(v_e_2361_, 3);
v_val_2660_ = lean_ctor_get(v___y_2643_, 0);
lean_inc(v_val_2660_);
lean_dec_ref_known(v___y_2643_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_2660_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2661_ = _res.v0;
v___y_2662_ = _res.v1;
}
if (v___y_2662_ == 0)
{
lean_object* v___y_2663_; uint8_t v___y_2664_; 
lean_inc(v___y_2661_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v___y_2661_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2663_ = _res.v0;
v___y_2664_ = _res.v1;
}
if (v___y_2664_ == 0)
{
lean_object* v___x_2666_; 
if (v_isShared_2629_ == 0)
{
lean_ctor_set(v___x_2628_, 1, v___y_2663_);
lean_ctor_set(v___x_2628_, 0, v___y_2661_);
v___x_2666_ = v___x_2628_;
goto v_reusejp_2665_;
}
else
{
lean_object* v_reuseFailAlloc_2667_; 
v_reuseFailAlloc_2667_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2667_, 0, v___y_2661_);
lean_ctor_set(v_reuseFailAlloc_2667_, 1, v___y_2663_);
v___x_2666_ = v_reuseFailAlloc_2667_;
goto v_reusejp_2665_;
}
v_reusejp_2665_:
{
lean_ctor_set_uint8(v___x_2666_, sizeof(void*)*2, v_contextDependent_2626_);
lean_ctor_set_uint8(v___x_2666_, sizeof(void*)*2 + 1, v___x_2639_);
v___y_2532_ = v___x_2608_;
v___y_2533_ = v___y_2604_;
v_a_2534_ = v___x_2666_;
goto v___jp_2531_;
}
}
else
{
lean_dec(v___y_2661_);
lean_del_object(v___x_2628_);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2663_;
goto v___jp_2526_;
}
}
else
{
lean_del_object(v___x_2628_);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2661_;
goto v___jp_2526_;
}
}
else
{
lean_object* v___y_2645_; uint8_t v___y_2646_; 
lean_del_object(v___x_2628_);
lean_inc_ref(v_e_x27_2624_);
lean_inc_ref(v_struct_2388_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isDefEqI___redArg(v_struct_2388_, v_e_x27_2624_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2645_ = _res.v0;
v___y_2646_ = _res.v1;
}
if (v___y_2646_ == 0)
{
uint8_t v___x_2647_; 
v___x_2647_ = lean_unbox(v___y_2645_);
lean_dec(v___y_2645_);
if (v___x_2647_ == 0)
{
lean_object* v___x_2648_; 
lean_dec_ref(v___x_2636_);
lean_dec_ref(v_proof_2625_);
lean_dec_ref(v_e_x27_2624_);
lean_dec_ref_known(v_e_2361_, 3);
v___x_2648_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2648_, 0, v_hasTrace_2501_);
lean_ctor_set_uint8(v___x_2648_, 1, v_contextDependent_2626_);
v___y_2532_ = v___x_2608_;
v___y_2533_ = v___y_2604_;
v_a_2534_ = v___x_2648_;
goto v___jp_2531_;
}
else
{
lean_object* v___y_2649_; uint8_t v___y_2650_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongr(v___x_2636_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2649_ = _res.v0;
v___y_2650_ = _res.v1;
}
if (v___y_2650_ == 0)
{
lean_object* v_proof_2651_; lean_object* v___x_2652_; lean_object* v___y_2653_; uint8_t v___y_2654_; 
v_proof_2651_ = lean_ctor_get(v___y_2649_, 1);
lean_inc_ref(v_proof_2651_);
lean_dec(v___y_2649_);
lean_inc_ref(v_e_x27_2624_);
lean_inc_ref(v_struct_2388_);
v___x_2652_ = l_Lean_mkApp3(v_proof_2651_, v_struct_2388_, v_e_x27_2624_, v_proof_2625_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___x_2652_, v___x_2639_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2653_ = _res.v0;
v___y_2654_ = _res.v1;
}
if (v___y_2654_ == 0)
{
size_t v___x_2655_; size_t v___x_2656_; uint8_t v___x_2657_; 
v___x_2655_ = lean_ptr_addr(v_struct_2388_);
v___x_2656_ = lean_ptr_addr(v_e_x27_2624_);
v___x_2657_ = lean_usize_dec_eq(v___x_2655_, v___x_2656_);
if (v___x_2657_ == 0)
{
lean_object* v___y_2658_; uint8_t v___y_2659_; 
lean_inc(v_idx_2387_);
lean_inc(v_typeName_2386_);
lean_dec_ref_known(v_e_2361_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg(v_typeName_2386_, v_idx_2387_, v_e_x27_2624_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2658_ = _res.v0;
v___y_2659_ = _res.v1;
}
if (v___y_2659_ == 0)
{
v___y_2537_ = v___x_2608_;
v___y_2538_ = v___x_2639_;
v___y_2539_ = v_contextDependent_2626_;
v___y_2540_ = v___y_2604_;
v___y_2541_ = v___y_2653_;
v_a_2542_ = v___y_2658_;
goto v___jp_2536_;
}
else
{
lean_dec(v___y_2653_);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2658_;
goto v___jp_2526_;
}
}
else
{
lean_dec_ref(v_e_x27_2624_);
v___y_2537_ = v___x_2608_;
v___y_2538_ = v___x_2639_;
v___y_2539_ = v_contextDependent_2626_;
v___y_2540_ = v___y_2604_;
v___y_2541_ = v___y_2653_;
v_a_2542_ = v_e_2361_;
goto v___jp_2536_;
}
}
else
{
lean_dec_ref(v_e_x27_2624_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2653_;
goto v___jp_2526_;
}
}
else
{
lean_dec_ref(v_proof_2625_);
lean_dec_ref(v_e_x27_2624_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2649_;
goto v___jp_2526_;
}
}
}
else
{
lean_dec_ref(v___x_2636_);
lean_dec_ref(v_proof_2625_);
lean_dec_ref(v_e_x27_2624_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2645_;
goto v___jp_2526_;
}
}
}
else
{
lean_dec_ref(v___x_2636_);
lean_del_object(v___x_2628_);
lean_dec_ref(v_proof_2625_);
lean_dec_ref(v_e_x27_2624_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2643_;
goto v___jp_2526_;
}
}
else
{
lean_del_object(v___x_2628_);
if (lean_obj_tag(v___y_2637_) == 7)
{
lean_object* v_binderType_2668_; lean_object* v_body_2669_; lean_object* v___y_2670_; uint8_t v___y_2671_; 
v_binderType_2668_ = lean_ctor_get(v___y_2637_, 1);
lean_inc_ref_n(v_binderType_2668_, 2);
v_body_2669_ = lean_ctor_get(v___y_2637_, 2);
lean_inc_ref(v_body_2669_);
lean_dec_ref_known(v___y_2637_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_2668_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2670_ = _res.v0;
v___y_2671_ = _res.v1;
}
if (v___y_2671_ == 0)
{
lean_object* v___y_2672_; uint8_t v___y_2673_; 
lean_inc_ref(v_body_2669_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_2669_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2672_ = _res.v0;
v___y_2673_ = _res.v1;
}
if (v___y_2673_ == 0)
{
lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; size_t v___x_2680_; size_t v___x_2681_; uint8_t v___x_2682_; 
v___x_2674_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__5));
v___x_2675_ = lean_box(0);
v___x_2676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2676_, 0, v___y_2672_);
lean_ctor_set(v___x_2676_, 1, v___x_2675_);
v___x_2677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2677_, 0, v___y_2670_);
lean_ctor_set(v___x_2677_, 1, v___x_2676_);
v___x_2678_ = l_Lean_mkConst(v___x_2674_, v___x_2677_);
lean_inc_ref(v_e_x27_2624_);
lean_inc_ref(v_struct_2388_);
v___x_2679_ = l_Lean_mkApp6(v___x_2678_, v_binderType_2668_, v_body_2669_, v_struct_2388_, v_e_x27_2624_, v___x_2636_, v_proof_2625_);
v___x_2680_ = lean_ptr_addr(v_struct_2388_);
v___x_2681_ = lean_ptr_addr(v_e_x27_2624_);
v___x_2682_ = lean_usize_dec_eq(v___x_2680_, v___x_2681_);
if (v___x_2682_ == 0)
{
lean_object* v___y_2683_; uint8_t v___y_2684_; 
lean_inc(v_idx_2387_);
lean_inc(v_typeName_2386_);
lean_dec_ref_known(v_e_2361_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg(v_typeName_2386_, v_idx_2387_, v_e_x27_2624_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2683_ = _res.v0;
v___y_2684_ = _res.v1;
}
if (v___y_2684_ == 0)
{
v___y_2551_ = v___x_2607_;
v___y_2552_ = v___x_2608_;
v___y_2553_ = v_contextDependent_2626_;
v___y_2554_ = v___x_2679_;
v___y_2555_ = v___y_2604_;
v_a_2556_ = v___y_2683_;
goto v___jp_2550_;
}
else
{
lean_dec_ref(v___x_2679_);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2683_;
goto v___jp_2526_;
}
}
else
{
lean_dec_ref(v_e_x27_2624_);
v___y_2551_ = v___x_2607_;
v___y_2552_ = v___x_2608_;
v___y_2553_ = v_contextDependent_2626_;
v___y_2554_ = v___x_2679_;
v___y_2555_ = v___y_2604_;
v_a_2556_ = v_e_2361_;
goto v___jp_2550_;
}
}
else
{
lean_dec(v___y_2670_);
lean_dec_ref(v_body_2669_);
lean_dec_ref(v_binderType_2668_);
lean_dec_ref(v___x_2636_);
lean_dec_ref(v_proof_2625_);
lean_dec_ref(v_e_x27_2624_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2672_;
goto v___jp_2526_;
}
}
else
{
lean_dec_ref(v_body_2669_);
lean_dec_ref(v_binderType_2668_);
lean_dec_ref(v___x_2636_);
lean_dec_ref(v_proof_2625_);
lean_dec_ref(v_e_x27_2624_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2670_;
goto v___jp_2526_;
}
}
else
{
lean_object* v___x_2685_; lean_object* v___x_2686_; 
lean_dec(v___y_2637_);
lean_dec_ref(v___x_2636_);
lean_dec_ref(v_proof_2625_);
lean_dec_ref(v_e_x27_2624_);
lean_dec_ref_known(v_e_2361_, 3);
v___x_2685_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__5(v___x_2685_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___x_2686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2686_, 0, _res.v0);
}
v___y_2545_ = v___x_2608_;
v___y_2546_ = v___y_2604_;
v___y_2547_ = v___x_2686_;
goto v___jp_2544_;
}
}
}
else
{
lean_dec_ref(v___x_2636_);
lean_del_object(v___x_2628_);
lean_dec_ref(v_proof_2625_);
lean_dec_ref(v_e_x27_2624_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2637_;
goto v___jp_2526_;
}
}
else
{
lean_del_object(v___x_2628_);
lean_dec_ref(v_proof_2625_);
lean_dec_ref(v_e_x27_2624_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v___y_2630_;
goto v___jp_2526_;
}
}
}
}
else
{
lean_object* v_a_2688_; 
lean_dec_ref_known(v_e_2361_, 3);
v_a_2688_ = lean_ctor_get(v___x_2609_, 0);
lean_inc(v_a_2688_);
lean_dec_ref_known(v___x_2609_, 1);
v___y_2527_ = v___x_2608_;
v___y_2528_ = v___y_2604_;
v_a_2529_ = v_a_2688_;
goto v___jp_2526_;
}
}
else
{
lean_object* v___x_2689_; lean_object* v___x_2690_; 
v___x_2689_ = lean_io_get_num_heartbeats();
lean_inc_ref(v_struct_2388_);
v___x_2690_ = lean_sym_simp(v_struct_2388_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
if (lean_ptr_tag(v___x_2690_) == 0)
{
lean_object* v_a_2691_; 
v_a_2691_ = lean_ctor_get(v___x_2690_, 0);
lean_inc(v_a_2691_);
lean_dec_ref_known(v___x_2690_, 1);
if (lean_obj_tag(v_a_2691_) == 0)
{
uint8_t v_contextDependent_2692_; uint8_t v___x_2693_; lean_object* v___x_2694_; lean_object* v___f_2695_; lean_object* v___y_2696_; uint8_t v___y_2697_; 
v_contextDependent_2692_ = lean_ctor_get_uint8(v_a_2691_, 1);
lean_dec_ref_known(v_a_2691_, 0);
v___x_2693_ = 1;
v___x_2694_ = lean_box(v___x_2693_);
lean_inc_ref(v_e_2361_);
v___f_2695_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2695_, 0, v___x_2694_);
lean_closure_set(v___f_2695_, 1, v_e_2361_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_2695_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2696_ = _res.v0;
v___y_2697_ = _res.v1;
}
if (v___y_2697_ == 0)
{
if (lean_obj_tag(v___y_2696_) == 1)
{
lean_object* v_val_2698_; lean_object* v___y_2699_; uint8_t v___y_2700_; 
lean_dec_ref_known(v_e_2361_, 3);
v_val_2698_ = lean_ctor_get(v___y_2696_, 0);
lean_inc(v_val_2698_);
lean_dec_ref_known(v___y_2696_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_2698_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2699_ = _res.v0;
v___y_2700_ = _res.v1;
}
if (v___y_2700_ == 0)
{
lean_object* v___y_2701_; uint8_t v___y_2702_; 
lean_inc(v___y_2699_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v___y_2699_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2701_ = _res.v0;
v___y_2702_ = _res.v1;
}
if (v___y_2702_ == 0)
{
uint8_t v___x_2703_; lean_object* v___x_2704_; 
v___x_2703_ = 0;
v___x_2704_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2704_, 0, v___y_2699_);
lean_ctor_set(v___x_2704_, 1, v___y_2701_);
lean_ctor_set_uint8(v___x_2704_, sizeof(void*)*2, v_contextDependent_2692_);
lean_ctor_set_uint8(v___x_2704_, sizeof(void*)*2 + 1, v___x_2703_);
v___y_2577_ = v___x_2689_;
v___y_2578_ = v___y_2604_;
v_a_2579_ = v___x_2704_;
goto v___jp_2576_;
}
else
{
lean_dec(v___y_2699_);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2701_;
goto v___jp_2571_;
}
}
else
{
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2699_;
goto v___jp_2571_;
}
}
else
{
lean_object* v___x_2705_; 
lean_dec(v___y_2696_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg(v_e_2361_, v_contextDependent_2692_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___x_2705_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2705_, 0, _res.v0);
}
v___y_2590_ = v___x_2689_;
v___y_2591_ = v___y_2604_;
v___y_2592_ = v___x_2705_;
goto v___jp_2589_;
}
}
else
{
lean_dec_ref_known(v_e_2361_, 3);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2696_;
goto v___jp_2571_;
}
}
else
{
lean_object* v_e_x27_2706_; lean_object* v_proof_2707_; uint8_t v_contextDependent_2708_; lean_object* v___x_2710_; uint8_t v_isShared_2711_; uint8_t v_isSharedCheck_2769_; 
v_e_x27_2706_ = lean_ctor_get(v_a_2691_, 0);
v_proof_2707_ = lean_ctor_get(v_a_2691_, 1);
v_contextDependent_2708_ = lean_ctor_get_uint8(v_a_2691_, sizeof(void*)*2 + 1);
v_isSharedCheck_2769_ = !lean_is_exclusive(v_a_2691_);
if (v_isSharedCheck_2769_ == 0)
{
v___x_2710_ = v_a_2691_;
v_isShared_2711_ = v_isSharedCheck_2769_;
goto v_resetjp_2709_;
}
else
{
lean_inc(v_proof_2707_);
lean_inc(v_e_x27_2706_);
lean_dec(v_a_2691_);
v___x_2710_ = lean_box(0);
v_isShared_2711_ = v_isSharedCheck_2769_;
goto v_resetjp_2709_;
}
v_resetjp_2709_:
{
lean_object* v___y_2712_; uint8_t v___y_2713_; 
lean_inc_ref(v_e_x27_2706_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_x27_2706_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2712_ = _res.v0;
v___y_2713_ = _res.v1;
}
if (v___y_2713_ == 0)
{
lean_object* v___x_2714_; uint8_t v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___y_2719_; uint8_t v___y_2720_; 
v___x_2714_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__3));
v___x_2715_ = 0;
v___x_2716_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1);
lean_inc(v_idx_2387_);
lean_inc(v_typeName_2386_);
v___x_2717_ = l_Lean_Expr_proj___override(v_typeName_2386_, v_idx_2387_, v___x_2716_);
v___x_2718_ = l_Lean_mkLambda(v___x_2714_, v___x_2715_, v___y_2712_, v___x_2717_);
lean_inc_ref(v___x_2718_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v___x_2718_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2719_ = _res.v0;
v___y_2720_ = _res.v1;
}
if (v___y_2720_ == 0)
{
uint8_t v___x_2721_; 
v___x_2721_ = l_Lean_Expr_isArrow(v___y_2719_);
if (v___x_2721_ == 0)
{
uint8_t v___x_2722_; lean_object* v___x_2723_; lean_object* v___f_2724_; lean_object* v___y_2725_; uint8_t v___y_2726_; 
lean_dec(v___y_2719_);
v___x_2722_ = 1;
v___x_2723_ = lean_box(v___x_2722_);
lean_inc_ref(v_e_2361_);
v___f_2724_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2724_, 0, v___x_2723_);
lean_closure_set(v___f_2724_, 1, v_e_2361_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_2724_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2725_ = _res.v0;
v___y_2726_ = _res.v1;
}
if (v___y_2726_ == 0)
{
if (!lean_is_scalar(v___y_2725_))
{
lean_object* v_val_2742_; lean_object* v___y_2743_; uint8_t v___y_2744_; 
lean_dec_ref(v___x_2718_);
lean_dec_ref(v_proof_2707_);
lean_dec_ref(v_e_x27_2706_);
lean_dec_ref_known(v_e_2361_, 3);
v_val_2742_ = lean_ctor_get(v___y_2725_, 0);
lean_inc(v_val_2742_);
lean_dec_ref_known(v___y_2725_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_2742_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2743_ = _res.v0;
v___y_2744_ = _res.v1;
}
if (v___y_2744_ == 0)
{
lean_object* v___y_2745_; uint8_t v___y_2746_; 
lean_inc(v___y_2743_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v___y_2743_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2745_ = _res.v0;
v___y_2746_ = _res.v1;
}
if (v___y_2746_ == 0)
{
lean_object* v___x_2748_; 
if (v_isShared_2711_ == 0)
{
lean_ctor_set(v___x_2710_, 1, v___y_2745_);
lean_ctor_set(v___x_2710_, 0, v___y_2743_);
v___x_2748_ = v___x_2710_;
goto v_reusejp_2747_;
}
else
{
lean_object* v_reuseFailAlloc_2749_; 
v_reuseFailAlloc_2749_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2749_, 0, v___y_2743_);
lean_ctor_set(v_reuseFailAlloc_2749_, 1, v___y_2745_);
v___x_2748_ = v_reuseFailAlloc_2749_;
goto v_reusejp_2747_;
}
v_reusejp_2747_:
{
lean_ctor_set_uint8(v___x_2748_, sizeof(void*)*2, v_contextDependent_2708_);
lean_ctor_set_uint8(v___x_2748_, sizeof(void*)*2 + 1, v___x_2721_);
v___y_2577_ = v___x_2689_;
v___y_2578_ = v___y_2604_;
v_a_2579_ = v___x_2748_;
goto v___jp_2576_;
}
}
else
{
lean_dec(v___y_2743_);
lean_del_object(v___x_2710_);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2745_;
goto v___jp_2571_;
}
}
else
{
lean_del_object(v___x_2710_);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2743_;
goto v___jp_2571_;
}
}
else
{
lean_object* v___y_2727_; uint8_t v___y_2728_; 
lean_del_object(v___x_2710_);
lean_inc_ref(v_e_x27_2706_);
lean_inc_ref(v_struct_2388_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isDefEqI___redArg(v_struct_2388_, v_e_x27_2706_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2727_ = _res.v0;
v___y_2728_ = _res.v1;
}
if (v___y_2728_ == 0)
{
uint8_t v___x_2729_; 
v___x_2729_ = lean_unbox(v___y_2727_);
lean_dec(v___y_2727_);
if (v___x_2729_ == 0)
{
lean_object* v___x_2730_; 
lean_dec_ref(v___x_2718_);
lean_dec_ref(v_proof_2707_);
lean_dec_ref(v_e_x27_2706_);
lean_dec_ref_known(v_e_2361_, 3);
v___x_2730_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2730_, 0, v___x_2607_);
lean_ctor_set_uint8(v___x_2730_, 1, v_contextDependent_2708_);
v___y_2577_ = v___x_2689_;
v___y_2578_ = v___y_2604_;
v_a_2579_ = v___x_2730_;
goto v___jp_2576_;
}
else
{
lean_object* v___y_2731_; uint8_t v___y_2732_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongr(v___x_2718_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2731_ = _res.v0;
v___y_2732_ = _res.v1;
}
if (v___y_2732_ == 0)
{
lean_object* v_proof_2733_; lean_object* v___x_2734_; lean_object* v___y_2735_; uint8_t v___y_2736_; 
v_proof_2733_ = lean_ctor_get(v___y_2731_, 1);
lean_inc_ref(v_proof_2733_);
lean_dec(v___y_2731_);
lean_inc_ref(v_e_x27_2706_);
lean_inc_ref(v_struct_2388_);
v___x_2734_ = l_Lean_mkApp3(v_proof_2733_, v_struct_2388_, v_e_x27_2706_, v_proof_2707_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___x_2734_, v___x_2721_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2735_ = _res.v0;
v___y_2736_ = _res.v1;
}
if (v___y_2736_ == 0)
{
size_t v___x_2737_; size_t v___x_2738_; uint8_t v___x_2739_; 
v___x_2737_ = lean_ptr_addr(v_struct_2388_);
v___x_2738_ = lean_ptr_addr(v_e_x27_2706_);
v___x_2739_ = lean_usize_dec_eq(v___x_2737_, v___x_2738_);
if (v___x_2739_ == 0)
{
lean_object* v___y_2740_; uint8_t v___y_2741_; 
lean_inc(v_idx_2387_);
lean_inc(v_typeName_2386_);
lean_dec_ref_known(v_e_2361_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg(v_typeName_2386_, v_idx_2387_, v_e_x27_2706_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2740_ = _res.v0;
v___y_2741_ = _res.v1;
}
if (v___y_2741_ == 0)
{
v___y_2582_ = v___y_2735_;
v___y_2583_ = v___x_2721_;
v___y_2584_ = v___x_2689_;
v___y_2585_ = v_contextDependent_2708_;
v___y_2586_ = v___y_2604_;
v_a_2587_ = v___y_2740_;
goto v___jp_2581_;
}
else
{
lean_dec(v___y_2735_);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2740_;
goto v___jp_2571_;
}
}
else
{
lean_dec_ref(v_e_x27_2706_);
v___y_2582_ = v___y_2735_;
v___y_2583_ = v___x_2721_;
v___y_2584_ = v___x_2689_;
v___y_2585_ = v_contextDependent_2708_;
v___y_2586_ = v___y_2604_;
v_a_2587_ = v_e_2361_;
goto v___jp_2581_;
}
}
else
{
lean_dec_ref(v_e_x27_2706_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2735_;
goto v___jp_2571_;
}
}
else
{
lean_dec_ref(v_proof_2707_);
lean_dec_ref(v_e_x27_2706_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2731_;
goto v___jp_2571_;
}
}
}
else
{
lean_dec_ref(v___x_2718_);
lean_dec_ref(v_proof_2707_);
lean_dec_ref(v_e_x27_2706_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2727_;
goto v___jp_2571_;
}
}
}
else
{
lean_dec_ref(v___x_2718_);
lean_del_object(v___x_2710_);
lean_dec_ref(v_proof_2707_);
lean_dec_ref(v_e_x27_2706_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2725_;
goto v___jp_2571_;
}
}
else
{
lean_del_object(v___x_2710_);
if (lean_obj_tag(v___y_2719_) == 7)
{
lean_object* v_binderType_2750_; lean_object* v_body_2751_; lean_object* v___y_2752_; uint8_t v___y_2753_; 
v_binderType_2750_ = lean_ctor_get(v___y_2719_, 1);
lean_inc_ref_n(v_binderType_2750_, 2);
v_body_2751_ = lean_ctor_get(v___y_2719_, 2);
lean_inc_ref(v_body_2751_);
lean_dec_ref_known(v___y_2719_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_2750_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2752_ = _res.v0;
v___y_2753_ = _res.v1;
}
if (v___y_2753_ == 0)
{
lean_object* v___y_2754_; uint8_t v___y_2755_; 
lean_inc_ref(v_body_2751_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_2751_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2754_ = _res.v0;
v___y_2755_ = _res.v1;
}
if (v___y_2755_ == 0)
{
lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; size_t v___x_2762_; size_t v___x_2763_; uint8_t v___x_2764_; 
v___x_2756_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__5));
v___x_2757_ = lean_box(0);
v___x_2758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2758_, 0, v___y_2754_);
lean_ctor_set(v___x_2758_, 1, v___x_2757_);
v___x_2759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2759_, 0, v___y_2752_);
lean_ctor_set(v___x_2759_, 1, v___x_2758_);
v___x_2760_ = l_Lean_mkConst(v___x_2756_, v___x_2759_);
lean_inc_ref(v_e_x27_2706_);
lean_inc_ref(v_struct_2388_);
v___x_2761_ = l_Lean_mkApp6(v___x_2760_, v_binderType_2750_, v_body_2751_, v_struct_2388_, v_e_x27_2706_, v___x_2718_, v_proof_2707_);
v___x_2762_ = lean_ptr_addr(v_struct_2388_);
v___x_2763_ = lean_ptr_addr(v_e_x27_2706_);
v___x_2764_ = lean_usize_dec_eq(v___x_2762_, v___x_2763_);
if (v___x_2764_ == 0)
{
lean_object* v___y_2765_; uint8_t v___y_2766_; 
lean_inc(v_idx_2387_);
lean_inc(v_typeName_2386_);
lean_dec_ref_known(v_e_2361_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg(v_typeName_2386_, v_idx_2387_, v_e_x27_2706_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___y_2765_ = _res.v0;
v___y_2766_ = _res.v1;
}
if (v___y_2766_ == 0)
{
v___y_2596_ = v___x_2761_;
v___y_2597_ = v___x_2689_;
v___y_2598_ = v_contextDependent_2708_;
v___y_2599_ = v___y_2604_;
v_a_2600_ = v___y_2765_;
goto v___jp_2595_;
}
else
{
lean_dec_ref(v___x_2761_);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2765_;
goto v___jp_2571_;
}
}
else
{
lean_dec_ref(v_e_x27_2706_);
v___y_2596_ = v___x_2761_;
v___y_2597_ = v___x_2689_;
v___y_2598_ = v_contextDependent_2708_;
v___y_2599_ = v___y_2604_;
v_a_2600_ = v_e_2361_;
goto v___jp_2595_;
}
}
else
{
lean_dec(v___y_2752_);
lean_dec_ref(v_body_2751_);
lean_dec_ref(v_binderType_2750_);
lean_dec_ref(v___x_2718_);
lean_dec_ref(v_proof_2707_);
lean_dec_ref(v_e_x27_2706_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2754_;
goto v___jp_2571_;
}
}
else
{
lean_dec_ref(v_body_2751_);
lean_dec_ref(v_binderType_2750_);
lean_dec_ref(v___x_2718_);
lean_dec_ref(v_proof_2707_);
lean_dec_ref(v_e_x27_2706_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2752_;
goto v___jp_2571_;
}
}
else
{
lean_object* v___x_2767_; lean_object* v___x_2768_; 
lean_dec(v___y_2719_);
lean_dec_ref(v___x_2718_);
lean_dec_ref(v_proof_2707_);
lean_dec_ref(v_e_x27_2706_);
lean_dec_ref_known(v_e_2361_, 3);
v___x_2767_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__5(v___x_2767_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v___x_2768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2768_, 0, _res.v0);
}
v___y_2590_ = v___x_2689_;
v___y_2591_ = v___y_2604_;
v___y_2592_ = v___x_2768_;
goto v___jp_2589_;
}
}
}
else
{
lean_dec_ref(v___x_2718_);
lean_del_object(v___x_2710_);
lean_dec_ref(v_proof_2707_);
lean_dec_ref(v_e_x27_2706_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2719_;
goto v___jp_2571_;
}
}
else
{
lean_del_object(v___x_2710_);
lean_dec_ref(v_proof_2707_);
lean_dec_ref(v_e_x27_2706_);
lean_dec_ref_known(v_e_2361_, 3);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v___y_2712_;
goto v___jp_2571_;
}
}
}
}
else
{
lean_object* v_a_2770_; 
lean_dec_ref_known(v_e_2361_, 3);
v_a_2770_ = lean_ctor_get(v___x_2690_, 0);
lean_inc(v_a_2770_);
lean_dec_ref_known(v___x_2690_, 1);
v___y_2572_ = v___x_2689_;
v___y_2573_ = v___y_2604_;
v_a_2574_ = v_a_2770_;
goto v___jp_2571_;
}
}
}
}
v___jp_2389_:
{
if (lean_ptr_tag(v_res_2390_) == 0)
{
uint8_t v_contextDependent_2400_; uint8_t v___x_2401_; lean_object* v___x_2402_; lean_object* v___f_2403_; lean_object* v___y_2404_; uint8_t v___y_2405_; 
v_contextDependent_2400_ = lean_ctor_get_uint8(v_res_2390_, 1);
lean_dec_ref_known(v_res_2390_, 0);
v___x_2401_ = 1;
v___x_2402_ = lean_box(v___x_2401_);
lean_inc_ref(v_e_2361_);
v___f_2403_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2403_, 0, v___x_2402_);
lean_closure_set(v___f_2403_, 1, v_e_2361_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_2403_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2404_ = _res.v0;
v___y_2405_ = _res.v1;
}
if (v___y_2405_ == 0)
{
if (lean_obj_tag(v___y_2404_) == 1)
{
lean_object* v_val_2406_; lean_object* v___y_2407_; uint8_t v___y_2408_; 
lean_dec_ref_known(v_e_2361_, 3);
v_val_2406_ = lean_ctor_get(v___y_2404_, 0);
lean_inc(v_val_2406_);
lean_dec_ref_known(v___y_2404_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_2406_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2407_ = _res.v0;
v___y_2408_ = _res.v1;
}
if (v___y_2408_ == 0)
{
lean_object* v___y_2409_; uint8_t v___y_2410_; 
lean_inc(v___y_2407_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v___y_2407_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2409_ = _res.v0;
v___y_2410_ = _res.v1;
}
if (v___y_2410_ == 0)
{
uint8_t v___x_2411_; lean_object* v___x_2412_; uint8_t v_tag_2413_; 
v___x_2411_ = 0;
v___x_2412_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2412_, 0, v___y_2407_);
lean_ctor_set(v___x_2412_, 1, v___y_2409_);
lean_ctor_set_uint8(v___x_2412_, sizeof(void*)*2, v_contextDependent_2400_);
lean_ctor_set_uint8(v___x_2412_, sizeof(void*)*2 + 1, v___x_2411_);
v_tag_2413_ = 0;
struct lean_results_1 _res = {v___x_2412_, v_tag_2413_};
return _res;
}
else
{
uint8_t v_tag_2414_; 
lean_dec(v___y_2407_);
v_tag_2414_ = 1;
struct lean_results_1 _res = {v___y_2409_, v_tag_2414_};
return _res;
}
}
else
{
uint8_t v_tag_2415_; 
v_tag_2415_ = 1;
struct lean_results_1 _res = {v___y_2407_, v_tag_2415_};
return _res;
}
}
else
{
lean_dec(v___y_2404_);
return l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg(v_e_2361_, v_contextDependent_2400_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
}
}
else
{
uint8_t v_tag_2418_; 
lean_dec_ref_known(v_e_2361_, 3);
v_tag_2418_ = 1;
struct lean_results_1 _res = {v___y_2404_, v_tag_2418_};
return _res;
}
}
else
{
lean_object* v_e_x27_2419_; lean_object* v_proof_2420_; uint8_t v_contextDependent_2421_; lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2498_; 
v_e_x27_2419_ = lean_ctor_get(v_res_2390_, 0);
v_proof_2420_ = lean_ctor_get(v_res_2390_, 1);
v_contextDependent_2421_ = lean_ctor_get_uint8(v_res_2390_, sizeof(void*)*2 + 1);
v_isSharedCheck_2498_ = !lean_is_exclusive(v_res_2390_);
if (v_isSharedCheck_2498_ == 0)
{
v___x_2423_ = v_res_2390_;
v_isShared_2424_ = v_isSharedCheck_2498_;
goto v_resetjp_2422_;
}
else
{
lean_inc(v_proof_2420_);
lean_inc(v_e_x27_2419_);
lean_dec(v_res_2390_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2498_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
lean_object* v___y_2425_; uint8_t v___y_2426_; 
lean_inc_ref(v_e_x27_2419_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_x27_2419_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2425_ = _res.v0;
v___y_2426_ = _res.v1;
}
if (v___y_2426_ == 0)
{
lean_object* v___x_2427_; uint8_t v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v___y_2432_; uint8_t v___y_2433_; 
v___x_2427_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__3));
v___x_2428_ = 0;
v___x_2429_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1);
lean_inc(v_idx_2387_);
lean_inc(v_typeName_2386_);
v___x_2430_ = l_Lean_Expr_proj___override(v_typeName_2386_, v_idx_2387_, v___x_2429_);
v___x_2431_ = l_Lean_mkLambda(v___x_2427_, v___x_2428_, v___y_2425_, v___x_2430_);
lean_inc_ref(v___x_2431_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v___x_2431_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2432_ = _res.v0;
v___y_2433_ = _res.v1;
}
if (v___y_2433_ == 0)
{
uint8_t v___x_2434_; 
v___x_2434_ = l_Lean_Expr_isArrow(v___y_2432_);
if (v___x_2434_ == 0)
{
uint8_t v___x_2435_; uint8_t v___x_2436_; lean_object* v___x_2437_; lean_object* v___f_2438_; lean_object* v___y_2439_; uint8_t v___y_2440_; 
lean_dec(v___y_2432_);
v___x_2435_ = 1;
v___x_2436_ = 1;
v___x_2437_ = lean_box(v___x_2436_);
lean_inc_ref(v_e_2361_);
v___f_2438_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2438_, 0, v___x_2437_);
lean_closure_set(v___f_2438_, 1, v_e_2361_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_withCbvOpaqueGuard___redArg(v___f_2438_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2439_ = _res.v0;
v___y_2440_ = _res.v1;
}
if (v___y_2440_ == 0)
{
if (!lean_is_scalar(v___y_2439_))
{
lean_object* v_val_2461_; lean_object* v___y_2462_; uint8_t v___y_2463_; 
lean_dec_ref(v___x_2431_);
lean_dec_ref(v_proof_2420_);
lean_dec_ref(v_e_x27_2419_);
lean_dec_ref_known(v_e_2361_, 3);
v_val_2461_ = lean_ctor_get(v___y_2439_, 0);
lean_inc(v_val_2461_);
lean_dec_ref_known(v___y_2439_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_2461_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2462_ = _res.v0;
v___y_2463_ = _res.v1;
}
if (v___y_2463_ == 0)
{
lean_object* v___y_2464_; uint8_t v___y_2465_; 
lean_inc(v___y_2462_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v___y_2462_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2464_ = _res.v0;
v___y_2465_ = _res.v1;
}
if (v___y_2465_ == 0)
{
lean_object* v___x_2467_; 
if (v_isShared_2424_ == 0)
{
lean_ctor_set(v___x_2423_, 1, v___y_2464_);
lean_ctor_set(v___x_2423_, 0, v___y_2462_);
v___x_2467_ = v___x_2423_;
goto v_reusejp_2466_;
}
else
{
lean_object* v_reuseFailAlloc_2469_; 
v_reuseFailAlloc_2469_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2469_, 0, v___y_2462_);
lean_ctor_set(v_reuseFailAlloc_2469_, 1, v___y_2464_);
v___x_2467_ = v_reuseFailAlloc_2469_;
goto v_reusejp_2466_;
}
v_reusejp_2466_:
{
uint8_t v_tag_2468_; 
lean_ctor_set_uint8(v___x_2467_, sizeof(void*)*2, v_contextDependent_2421_);
lean_ctor_set_uint8(v___x_2467_, sizeof(void*)*2 + 1, v___x_2434_);
v_tag_2468_ = 0;
struct lean_results_1 _res = {v___x_2467_, v_tag_2468_};
return _res;
}
}
else
{
uint8_t v_tag_2470_; 
lean_dec(v___y_2462_);
lean_del_object(v___x_2423_);
v_tag_2470_ = 1;
struct lean_results_1 _res = {v___y_2464_, v_tag_2470_};
return _res;
}
}
else
{
uint8_t v_tag_2471_; 
lean_del_object(v___x_2423_);
v_tag_2471_ = 1;
struct lean_results_1 _res = {v___y_2462_, v_tag_2471_};
return _res;
}
}
else
{
lean_object* v___y_2441_; uint8_t v___y_2442_; 
lean_del_object(v___x_2423_);
lean_inc_ref(v_e_x27_2419_);
lean_inc_ref(v_struct_2388_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isDefEqI___redArg(v_struct_2388_, v_e_x27_2419_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2441_ = _res.v0;
v___y_2442_ = _res.v1;
}
if (v___y_2442_ == 0)
{
uint8_t v___x_2443_; 
v___x_2443_ = lean_unbox(v___y_2441_);
lean_dec(v___y_2441_);
if (v___x_2443_ == 0)
{
lean_object* v___x_2444_; uint8_t v_tag_2445_; 
lean_dec_ref(v___x_2431_);
lean_dec_ref(v_proof_2420_);
lean_dec_ref(v_e_x27_2419_);
lean_dec_ref_known(v_e_2361_, 3);
v___x_2444_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2444_, 0, v___x_2435_);
lean_ctor_set_uint8(v___x_2444_, 1, v_contextDependent_2421_);
v_tag_2445_ = 0;
struct lean_results_1 _res = {v___x_2444_, v_tag_2445_};
return _res;
}
else
{
lean_object* v___y_2446_; uint8_t v___y_2447_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongr(v___x_2431_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2446_ = _res.v0;
v___y_2447_ = _res.v1;
}
if (v___y_2447_ == 0)
{
lean_object* v_proof_2448_; lean_object* v___x_2449_; lean_object* v___y_2450_; uint8_t v___y_2451_; 
v_proof_2448_ = lean_ctor_get(v___y_2446_, 1);
lean_inc_ref(v_proof_2448_);
lean_dec(v___y_2446_);
lean_inc_ref(v_e_x27_2419_);
lean_inc_ref(v_struct_2388_);
v___x_2449_ = l_Lean_mkApp3(v_proof_2448_, v_struct_2388_, v_e_x27_2419_, v_proof_2420_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___x_2449_, v___x_2434_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2450_ = _res.v0;
v___y_2451_ = _res.v1;
}
if (v___y_2451_ == 0)
{
size_t v___x_2452_; size_t v___x_2453_; uint8_t v___x_2454_; 
v___x_2452_ = lean_ptr_addr(v_struct_2388_);
v___x_2453_ = lean_ptr_addr(v_e_x27_2419_);
v___x_2454_ = lean_usize_dec_eq(v___x_2452_, v___x_2453_);
if (v___x_2454_ == 0)
{
lean_object* v___y_2455_; uint8_t v___y_2456_; 
lean_inc(v_idx_2387_);
lean_inc(v_typeName_2386_);
lean_dec_ref_known(v_e_2361_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg(v_typeName_2386_, v_idx_2387_, v_e_x27_2419_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2455_ = _res.v0;
v___y_2456_ = _res.v1;
}
if (v___y_2456_ == 0)
{
v___y_2373_ = v_contextDependent_2421_;
v___y_2374_ = v___x_2434_;
v___y_2375_ = v___y_2450_;
v_a_2376_ = v___y_2455_;
goto v___jp_2372_;
}
else
{
uint8_t v_tag_2457_; 
lean_dec(v___y_2450_);
v_tag_2457_ = 1;
struct lean_results_1 _res = {v___y_2455_, v_tag_2457_};
return _res;
}
}
else
{
lean_dec_ref(v_e_x27_2419_);
v___y_2373_ = v_contextDependent_2421_;
v___y_2374_ = v___x_2434_;
v___y_2375_ = v___y_2450_;
v_a_2376_ = v_e_2361_;
goto v___jp_2372_;
}
}
else
{
uint8_t v_tag_2458_; 
lean_dec_ref(v_e_x27_2419_);
lean_dec_ref_known(v_e_2361_, 3);
v_tag_2458_ = 1;
struct lean_results_1 _res = {v___y_2450_, v_tag_2458_};
return _res;
}
}
else
{
uint8_t v_tag_2459_; 
lean_dec_ref(v_proof_2420_);
lean_dec_ref(v_e_x27_2419_);
lean_dec_ref_known(v_e_2361_, 3);
v_tag_2459_ = 1;
struct lean_results_1 _res = {v___y_2446_, v_tag_2459_};
return _res;
}
}
}
else
{
uint8_t v_tag_2460_; 
lean_dec_ref(v___x_2431_);
lean_dec_ref(v_proof_2420_);
lean_dec_ref(v_e_x27_2419_);
lean_dec_ref_known(v_e_2361_, 3);
v_tag_2460_ = 1;
struct lean_results_1 _res = {v___y_2441_, v_tag_2460_};
return _res;
}
}
}
else
{
uint8_t v_tag_2472_; 
lean_dec_ref(v___x_2431_);
lean_del_object(v___x_2423_);
lean_dec_ref(v_proof_2420_);
lean_dec_ref(v_e_x27_2419_);
lean_dec_ref_known(v_e_2361_, 3);
v_tag_2472_ = 1;
struct lean_results_1 _res = {v___y_2439_, v_tag_2472_};
return _res;
}
}
else
{
lean_del_object(v___x_2423_);
if (lean_obj_tag(v___y_2432_) == 7)
{
lean_object* v_binderType_2473_; lean_object* v_body_2474_; lean_object* v___y_2475_; uint8_t v___y_2476_; 
v_binderType_2473_ = lean_ctor_get(v___y_2432_, 1);
lean_inc_ref_n(v_binderType_2473_, 2);
v_body_2474_ = lean_ctor_get(v___y_2432_, 2);
lean_inc_ref(v_body_2474_);
lean_dec_ref_known(v___y_2432_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_binderType_2473_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2475_ = _res.v0;
v___y_2476_ = _res.v1;
}
if (v___y_2476_ == 0)
{
lean_object* v___y_2477_; uint8_t v___y_2478_; 
lean_inc_ref(v_body_2474_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_body_2474_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2477_ = _res.v0;
v___y_2478_ = _res.v1;
}
if (v___y_2478_ == 0)
{
lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; size_t v___x_2485_; size_t v___x_2486_; uint8_t v___x_2487_; 
v___x_2479_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__5));
v___x_2480_ = lean_box(0);
v___x_2481_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2481_, 0, v___y_2477_);
lean_ctor_set(v___x_2481_, 1, v___x_2480_);
v___x_2482_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2482_, 0, v___y_2475_);
lean_ctor_set(v___x_2482_, 1, v___x_2481_);
v___x_2483_ = l_Lean_mkConst(v___x_2479_, v___x_2482_);
lean_inc_ref(v_e_x27_2419_);
lean_inc_ref(v_struct_2388_);
v___x_2484_ = l_Lean_mkApp6(v___x_2483_, v_binderType_2473_, v_body_2474_, v_struct_2388_, v_e_x27_2419_, v___x_2431_, v_proof_2420_);
v___x_2485_ = lean_ptr_addr(v_struct_2388_);
v___x_2486_ = lean_ptr_addr(v_e_x27_2419_);
v___x_2487_ = lean_usize_dec_eq(v___x_2485_, v___x_2486_);
if (v___x_2487_ == 0)
{
lean_object* v___y_2488_; uint8_t v___y_2489_; 
lean_inc(v_idx_2387_);
lean_inc(v_typeName_2386_);
lean_dec_ref_known(v_e_2361_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkProjS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__1___redArg(v_typeName_2386_, v_idx_2387_, v_e_x27_2419_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2488_ = _res.v0;
v___y_2489_ = _res.v1;
}
if (v___y_2489_ == 0)
{
v___y_2380_ = v_contextDependent_2421_;
v___y_2381_ = v___x_2484_;
v_a_2382_ = v___y_2488_;
goto v___jp_2379_;
}
else
{
uint8_t v_tag_2490_; 
lean_dec_ref(v___x_2484_);
v_tag_2490_ = 1;
struct lean_results_1 _res = {v___y_2488_, v_tag_2490_};
return _res;
}
}
else
{
lean_dec_ref(v_e_x27_2419_);
v___y_2380_ = v_contextDependent_2421_;
v___y_2381_ = v___x_2484_;
v_a_2382_ = v_e_2361_;
goto v___jp_2379_;
}
}
else
{
uint8_t v_tag_2491_; 
lean_dec(v___y_2475_);
lean_dec_ref(v_body_2474_);
lean_dec_ref(v_binderType_2473_);
lean_dec_ref(v___x_2431_);
lean_dec_ref(v_proof_2420_);
lean_dec_ref(v_e_x27_2419_);
lean_dec_ref_known(v_e_2361_, 3);
v_tag_2491_ = 1;
struct lean_results_1 _res = {v___y_2477_, v_tag_2491_};
return _res;
}
}
else
{
uint8_t v_tag_2492_; 
lean_dec_ref(v_body_2474_);
lean_dec_ref(v_binderType_2473_);
lean_dec_ref(v___x_2431_);
lean_dec_ref(v_proof_2420_);
lean_dec_ref(v_e_x27_2419_);
lean_dec_ref_known(v_e_2361_, 3);
v_tag_2492_ = 1;
struct lean_results_1 _res = {v___y_2475_, v_tag_2492_};
return _res;
}
}
else
{
lean_object* v___x_2493_; 
lean_dec(v___y_2432_);
lean_dec_ref(v___x_2431_);
lean_dec_ref(v_proof_2420_);
lean_dec_ref(v_e_x27_2419_);
lean_dec_ref_known(v_e_2361_, 3);
v___x_2493_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___closed__1);
return l_panic___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg_spec__5(v___x_2493_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
}
}
}
else
{
uint8_t v_tag_2496_; 
lean_dec_ref(v___x_2431_);
lean_del_object(v___x_2423_);
lean_dec_ref(v_proof_2420_);
lean_dec_ref(v_e_x27_2419_);
lean_dec_ref_known(v_e_2361_, 3);
v_tag_2496_ = 1;
struct lean_results_1 _res = {v___y_2432_, v_tag_2496_};
return _res;
}
}
else
{
uint8_t v_tag_2497_; 
lean_del_object(v___x_2423_);
lean_dec_ref(v_proof_2420_);
lean_dec_ref(v_e_x27_2419_);
lean_dec_ref_known(v_e_2361_, 3);
v_tag_2497_ = 1;
struct lean_results_1 _res = {v___y_2425_, v_tag_2497_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2775_; uint8_t v_tag_2776_; 
lean_dec_ref(v_e_2361_);
v___x_2775_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_2776_ = 0;
struct lean_results_1 _res = {v___x_2775_, v_tag_2776_};
return _res;
}
v___jp_2372_:
{
lean_object* v___x_2377_; uint8_t v_tag_2378_; 
v___x_2377_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2377_, 0, v_a_2376_);
lean_ctor_set(v___x_2377_, 1, v___y_2375_);
lean_ctor_set_uint8(v___x_2377_, sizeof(void*)*2, v___y_2373_);
lean_ctor_set_uint8(v___x_2377_, sizeof(void*)*2 + 1, v___y_2374_);
v_tag_2378_ = 0;
struct lean_results_1 _res = {v___x_2377_, v_tag_2378_};
return _res;
}
v___jp_2379_:
{
uint8_t v___x_2383_; lean_object* v___x_2384_; uint8_t v_tag_2385_; 
v___x_2383_ = 0;
v___x_2384_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2384_, 0, v_a_2382_);
lean_ctor_set(v___x_2384_, 1, v___y_2381_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*2, v___y_2380_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*2 + 1, v___x_2383_);
v_tag_2385_ = 0;
struct lean_results_1 _res = {v___x_2384_, v_tag_2385_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj___boxed(lean_object* v_e_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_, lean_object* v_a_2786_, lean_object* v_a_2787_){
_start:
{
lean_object* v_res_2788_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj(v_e_2777_, v_a_2778_, v_a_2779_, v_a_2780_, v_a_2781_, v_a_2782_, v_a_2783_, v_a_2784_, v_a_2785_, v_a_2786_);
v_res_2788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2788_, 0, _res.v0);
}
lean_dec(v_a_2786_);
lean_dec_ref(v_a_2785_);
lean_dec(v_a_2784_);
lean_dec_ref(v_a_2783_);
lean_dec(v_a_2782_);
lean_dec_ref(v_a_2781_);
lean_dec(v_a_2780_);
lean_dec_ref(v_a_2779_);
lean_dec(v_a_2778_);
return v_res_2788_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3(lean_object* v_00_u03b1_2789_, lean_object* v_x_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3___redArg(v_x_2790_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3___boxed(lean_object* v_00_u03b1_2803_, lean_object* v_x_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_){
_start:
{
lean_object* v_res_2815_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__3(v_00_u03b1_2803_, v_x_2804_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_, v___y_2813_);
v_res_2815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2815_, 0, _res.v0);
}
lean_dec(v___y_2813_);
lean_dec_ref(v___y_2812_);
lean_dec(v___y_2811_);
lean_dec_ref(v___y_2810_);
lean_dec(v___y_2809_);
lean_dec_ref(v___y_2808_);
lean_dec(v___y_2807_);
lean_dec_ref(v___y_2806_);
lean_dec(v___y_2805_);
lean_dec_ref(v_x_2804_);
return v_res_2815_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2(lean_object* v_oldTraces_2816_, lean_object* v_data_2817_, lean_object* v_ref_2818_, lean_object* v_msg_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2___redArg(v_oldTraces_2816_, v_data_2817_, v_ref_2818_, v_msg_2819_, v___y_2825_, v___y_2826_, v___y_2827_, v___y_2828_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2___boxed(lean_object* v_oldTraces_2832_, lean_object* v_data_2833_, lean_object* v_ref_2834_, lean_object* v_msg_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_){
_start:
{
lean_object* v_res_2846_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2(v_oldTraces_2832_, v_data_2833_, v_ref_2834_, v_msg_2835_, v___y_2836_, v___y_2837_, v___y_2838_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_);
v_res_2846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2846_, 0, _res.v0);
}
lean_dec(v___y_2844_);
lean_dec_ref(v___y_2843_);
lean_dec(v___y_2842_);
lean_dec_ref(v___y_2841_);
lean_dec(v___y_2840_);
lean_dec_ref(v___y_2839_);
lean_dec(v___y_2838_);
lean_dec_ref(v___y_2837_);
lean_dec(v___y_2836_);
return v_res_2846_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1___redArg(lean_object* v_f_2847_, lean_object* v_a_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_, lean_object* v___y_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_){
_start:
{
lean_object* v___y_2857_; lean_object* v___x_2861_; uint8_t v_debug_2862_; 
v___x_2861_ = lean_st_ref_get(v___y_2850_);
v_debug_2862_ = lean_ctor_get_uint8(v___x_2861_, sizeof(void*)*13);
lean_dec(v___x_2861_);
if (v_debug_2862_ == 0)
{
v___y_2857_ = v___y_2850_;
goto v___jp_2856_;
}
else
{
lean_object* v___y_2863_; uint8_t v___y_2864_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_2847_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_, v___y_2854_);
v___y_2863_ = _res.v0;
v___y_2864_ = _res.v1;
}
if (v___y_2864_ == 0)
{
lean_object* v___y_2865_; uint8_t v___y_2866_; 
lean_dec(v___y_2863_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_2848_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_, v___y_2854_);
v___y_2865_ = _res.v0;
v___y_2866_ = _res.v1;
}
if (v___y_2866_ == 0)
{
lean_dec(v___y_2865_);
v___y_2857_ = v___y_2850_;
goto v___jp_2856_;
}
else
{
uint8_t v_tag_2867_; 
lean_dec_ref(v_a_2848_);
lean_dec_ref(v_f_2847_);
v_tag_2867_ = 1;
struct lean_results_1 _res = {v___y_2865_, v_tag_2867_};
return _res;
}
}
else
{
uint8_t v_tag_2868_; 
lean_dec_ref(v_a_2848_);
lean_dec_ref(v_f_2847_);
v_tag_2868_ = 1;
struct lean_results_1 _res = {v___y_2863_, v_tag_2868_};
return _res;
}
}
v___jp_2856_:
{
lean_object* v___x_2858_; 
v___x_2858_ = l_Lean_Expr_app___override(v_f_2847_, v_a_2848_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_2858_, v___y_2857_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_2869_, lean_object* v_a_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_){
_start:
{
lean_object* v_res_2878_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1___redArg(v_f_2869_, v_a_2870_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_);
v_res_2878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2878_, 0, _res.v0);
}
lean_dec(v___y_2876_);
lean_dec_ref(v___y_2875_);
lean_dec(v___y_2874_);
lean_dec_ref(v___y_2873_);
lean_dec(v___y_2872_);
lean_dec_ref(v___y_2871_);
return v_res_2878_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0(lean_object* v_args_2879_, lean_object* v_endIdx_2880_, lean_object* v_b_2881_, lean_object* v_i_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_){
_start:
{
uint8_t v___x_2893_; 
v___x_2893_ = lean_nat_dec_le(v_endIdx_2880_, v_i_2882_);
if (v___x_2893_ == 0)
{
lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___y_2896_; uint8_t v___y_2897_; 
v___x_2894_ = l_Lean_instInhabitedExpr;
v___x_2895_ = lean_array_get_borrowed(v___x_2894_, v_args_2879_, v_i_2882_);
lean_inc(v___x_2895_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1___redArg(v_b_2881_, v___x_2895_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_, v___y_2890_, v___y_2891_);
v___y_2896_ = _res.v0;
v___y_2897_ = _res.v1;
}
if (v___y_2897_ == 0)
{
lean_object* v___x_2898_; lean_object* v___x_2899_; 
v___x_2898_ = lean_unsigned_to_nat(1u);
v___x_2899_ = lean_nat_add(v_i_2882_, v___x_2898_);
lean_dec(v_i_2882_);
v_b_2881_ = v___y_2896_;
v_i_2882_ = v___x_2899_;
goto _start;
}
else
{
lean_dec(v_i_2882_);
struct lean_results_1 _res = {v___y_2896_, v___y_2897_};
return _res;
}
}
else
{
uint8_t v_tag_2902_; 
lean_dec(v_i_2882_);
v_tag_2902_ = 0;
struct lean_results_1 _res = {v_b_2881_, v_tag_2902_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0___boxed(lean_object* v_args_2903_, lean_object* v_endIdx_2904_, lean_object* v_b_2905_, lean_object* v_i_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_){
_start:
{
lean_object* v_res_2917_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0(v_args_2903_, v_endIdx_2904_, v_b_2905_, v_i_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_, v___y_2915_);
v_res_2917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2917_, 0, _res.v0);
}
lean_dec(v___y_2915_);
lean_dec_ref(v___y_2914_);
lean_dec(v___y_2913_);
lean_dec_ref(v___y_2912_);
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
lean_dec(v___y_2907_);
lean_dec(v_endIdx_2904_);
lean_dec_ref(v_args_2903_);
return v_res_2917_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0(lean_object* v_f_2918_, lean_object* v_args_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_){
_start:
{
lean_object* v___x_2930_; lean_object* v___x_2931_; 
v___x_2930_ = lean_unsigned_to_nat(0u);
v___x_2931_ = lean_array_get_size(v_args_2919_);
return l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0(v_args_2919_, v___x_2931_, v_f_2918_, v___x_2930_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_, v___y_2927_, v___y_2928_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0___boxed(lean_object* v_f_2934_, lean_object* v_args_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_){
_start:
{
lean_object* v_res_2946_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0(v_f_2934_, v_args_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_, v___y_2940_, v___y_2941_, v___y_2942_, v___y_2943_, v___y_2944_);
v_res_2946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2946_, 0, _res.v0);
}
lean_dec(v___y_2944_);
lean_dec_ref(v___y_2943_);
lean_dec(v___y_2942_);
lean_dec_ref(v___y_2941_);
lean_dec(v___y_2940_);
lean_dec_ref(v___y_2939_);
lean_dec(v___y_2938_);
lean_dec_ref(v___y_2937_);
lean_dec(v___y_2936_);
lean_dec_ref(v_args_2935_);
return v_res_2946_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___closed__1(void){
_start:
{
lean_object* v___x_2948_; lean_object* v___x_2949_; 
v___x_2948_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___closed__0));
v___x_2949_ = l_Lean_stringToMessageData(v___x_2948_);
return v___x_2949_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn(lean_object* v_e_2950_, lean_object* v_a_2951_, lean_object* v_a_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_, lean_object* v_a_2955_, lean_object* v_a_2956_, lean_object* v_a_2957_, lean_object* v_a_2958_, lean_object* v_a_2959_){
_start:
{
uint8_t v___x_2964_; 
v___x_2964_ = l_Lean_Expr_isApp(v_e_2950_);
if (v___x_2964_ == 0)
{
lean_object* v___x_2965_; uint8_t v_tag_2966_; 
lean_dec_ref(v_e_2950_);
v___x_2965_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2965_, 0, v___x_2964_);
lean_ctor_set_uint8(v___x_2965_, 1, v___x_2964_);
v_tag_2966_ = 0;
struct lean_results_1 _res = {v___x_2965_, v_tag_2966_};
return _res;
}
else
{
lean_object* v_fn_2967_; uint8_t v___x_2968_; 
v_fn_2967_ = l_Lean_Expr_getAppFn(v_e_2950_);
v___x_2968_ = l_Lean_Expr_isLambda(v_fn_2967_);
if (v___x_2968_ == 0)
{
uint8_t v___x_2969_; 
v___x_2969_ = l_Lean_Expr_isConst(v_fn_2967_);
if (v___x_2969_ == 0)
{
lean_object* v___x_2970_; 
lean_inc_ref(v_fn_2967_);
v___x_2970_ = lean_sym_simp(v_fn_2967_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_, v_a_2955_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_);
if (lean_ptr_tag(v___x_2970_) == 0)
{
lean_object* v_a_2971_; 
v_a_2971_ = lean_ctor_get(v___x_2970_, 0);
lean_inc(v_a_2971_);
if (lean_obj_tag(v_a_2971_) == 0)
{
lean_dec_ref_known(v_a_2971_, 0);
lean_dec_ref(v_fn_2967_);
lean_dec_ref(v_e_2950_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2970_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2970_);
lean_dec_ref(v___x_2970_);
return _res;
}
else
{
lean_object* v_e_x27_2972_; lean_object* v_proof_2973_; uint8_t v_contextDependent_2974_; lean_object* v___x_2976_; uint8_t v_isShared_2977_; uint8_t v_isSharedCheck_3028_; 
lean_dec_ref_known(v___x_2970_, 1);
v_e_x27_2972_ = lean_ctor_get(v_a_2971_, 0);
v_proof_2973_ = lean_ctor_get(v_a_2971_, 1);
v_contextDependent_2974_ = lean_ctor_get_uint8(v_a_2971_, sizeof(void*)*2 + 1);
v_isSharedCheck_3028_ = !lean_is_exclusive(v_a_2971_);
if (v_isSharedCheck_3028_ == 0)
{
v___x_2976_ = v_a_2971_;
v_isShared_2977_ = v_isSharedCheck_3028_;
goto v_resetjp_2975_;
}
else
{
lean_inc(v_proof_2973_);
lean_inc(v_e_x27_2972_);
lean_dec(v_a_2971_);
v___x_2976_ = lean_box(0);
v_isShared_2977_ = v_isSharedCheck_3028_;
goto v_resetjp_2975_;
}
v_resetjp_2975_:
{
lean_object* v___y_2978_; uint8_t v___y_2979_; 
lean_inc_ref(v_e_x27_2972_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_x27_2972_, v_a_2954_, v_a_2955_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_);
v___y_2978_ = _res.v0;
v___y_2979_ = _res.v1;
}
if (v___y_2979_ == 0)
{
lean_object* v___x_2980_; uint8_t v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___y_2987_; uint8_t v___y_2988_; 
v___x_2980_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__3));
v___x_2981_ = 0;
v___x_2982_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__1);
v___x_2983_ = l_Lean_Expr_getAppNumArgs(v_e_2950_);
v___x_2984_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2983_, v_e_2950_);
lean_dec(v___x_2983_);
v___x_2985_ = l_Lean_mkAppN(v___x_2982_, v___x_2984_);
lean_inc(v___y_2978_);
v___x_2986_ = l_Lean_mkLambda(v___x_2980_, v___x_2981_, v___y_2978_, v___x_2985_);
lean_inc_ref(v_e_x27_2972_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0(v_e_x27_2972_, v___x_2984_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_, v_a_2955_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_);
v___y_2987_ = _res.v0;
v___y_2988_ = _res.v1;
}
lean_dec_ref(v___x_2984_);
if (v___y_2988_ == 0)
{
lean_object* v___y_2989_; uint8_t v___y_2990_; 
lean_inc_ref(v_e_2950_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_2950_, v_a_2954_, v_a_2955_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_);
v___y_2989_ = _res.v0;
v___y_2990_ = _res.v1;
}
if (v___y_2990_ == 0)
{
lean_object* v___y_2991_; uint8_t v___y_2992_; 
lean_inc(v___y_2978_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_2978_, v_a_2955_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_);
v___y_2991_ = _res.v0;
v___y_2992_ = _res.v1;
}
if (v___y_2992_ == 0)
{
lean_object* v___y_2993_; uint8_t v___y_2994_; 
lean_inc(v___y_2989_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_2989_, v_a_2955_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_);
v___y_2993_ = _res.v0;
v___y_2994_ = _res.v1;
}
if (v___y_2994_ == 0)
{
lean_object* v_toCold_2995_; lean_object* v_options_2996_; lean_object* v_inheritedTraceOptions_2997_; uint8_t v_hasTrace_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; 
v_toCold_2995_ = lean_ctor_get(v_a_2958_, 0);
v_options_2996_ = lean_ctor_get(v_toCold_2995_, 2);
v_inheritedTraceOptions_2997_ = lean_ctor_get(v_toCold_2995_, 11);
v_hasTrace_2998_ = lean_ctor_get_uint8(v_options_2996_, sizeof(void*)*1);
v___x_2999_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_trySpineCongrArg___closed__5));
v___x_3000_ = lean_box(0);
v___x_3001_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3001_, 0, v___y_2993_);
lean_ctor_set(v___x_3001_, 1, v___x_3000_);
v___x_3002_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3002_, 0, v___y_2991_);
lean_ctor_set(v___x_3002_, 1, v___x_3001_);
v___x_3003_ = l_Lean_mkConst(v___x_2999_, v___x_3002_);
v___x_3004_ = l_Lean_mkApp6(v___x_3003_, v___y_2978_, v___y_2989_, v_fn_2967_, v_e_x27_2972_, v___x_2986_, v_proof_2973_);
if (v_hasTrace_2998_ == 0)
{
lean_dec_ref(v_e_2950_);
goto v___jp_3005_;
}
else
{
lean_object* v___x_3010_; lean_object* v___x_3011_; uint8_t v___x_3012_; 
v___x_3010_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__2));
v___x_3011_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg___closed__3);
v___x_3012_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2997_, v_options_2996_, v___x_3011_);
if (v___x_3012_ == 0)
{
lean_dec_ref(v_e_2950_);
goto v___jp_3005_;
}
else
{
lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___y_3020_; uint8_t v___y_3021_; 
v___x_3013_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___closed__1);
v___x_3014_ = l_Lean_indentExpr(v_e_2950_);
v___x_3015_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3015_, 0, v___x_3013_);
lean_ctor_set(v___x_3015_, 1, v___x_3014_);
v___x_3016_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_3017_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3017_, 0, v___x_3015_);
lean_ctor_set(v___x_3017_, 1, v___x_3016_);
lean_inc(v___y_2987_);
v___x_3018_ = l_Lean_indentExpr(v___y_2987_);
v___x_3019_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3019_, 0, v___x_3017_);
lean_ctor_set(v___x_3019_, 1, v___x_3018_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg(v___x_3010_, v___x_3019_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_);
v___y_3020_ = _res.v0;
v___y_3021_ = _res.v1;
}
if (v___y_3021_ == 0)
{
lean_dec(v___y_3020_);
goto v___jp_3005_;
}
else
{
uint8_t v_tag_3022_; 
lean_dec_ref(v___x_3004_);
lean_dec(v___y_2987_);
lean_del_object(v___x_2976_);
v_tag_3022_ = 1;
struct lean_results_1 _res = {v___y_3020_, v_tag_3022_};
return _res;
}
}
}
v___jp_3005_:
{
lean_object* v___x_3007_; 
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 1, v___x_3004_);
lean_ctor_set(v___x_2976_, 0, v___y_2987_);
v___x_3007_ = v___x_2976_;
goto v_reusejp_3006_;
}
else
{
lean_object* v_reuseFailAlloc_3009_; 
v_reuseFailAlloc_3009_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3009_, 0, v___y_2987_);
lean_ctor_set(v_reuseFailAlloc_3009_, 1, v___x_3004_);
v___x_3007_ = v_reuseFailAlloc_3009_;
goto v_reusejp_3006_;
}
v_reusejp_3006_:
{
uint8_t v_tag_3008_; 
lean_ctor_set_uint8(v___x_3007_, sizeof(void*)*2, v_contextDependent_2974_);
lean_ctor_set_uint8(v___x_3007_, sizeof(void*)*2 + 1, v___x_2969_);
v_tag_3008_ = 0;
struct lean_results_1 _res = {v___x_3007_, v_tag_3008_};
return _res;
}
}
}
else
{
uint8_t v_tag_3023_; 
lean_dec(v___y_2991_);
lean_dec(v___y_2989_);
lean_dec(v___y_2987_);
lean_dec_ref(v___x_2986_);
lean_dec(v___y_2978_);
lean_del_object(v___x_2976_);
lean_dec_ref(v_proof_2973_);
lean_dec_ref(v_e_x27_2972_);
lean_dec_ref(v_fn_2967_);
lean_dec_ref(v_e_2950_);
v_tag_3023_ = 1;
struct lean_results_1 _res = {v___y_2993_, v_tag_3023_};
return _res;
}
}
else
{
uint8_t v_tag_3024_; 
lean_dec(v___y_2989_);
lean_dec(v___y_2987_);
lean_dec_ref(v___x_2986_);
lean_dec(v___y_2978_);
lean_del_object(v___x_2976_);
lean_dec_ref(v_proof_2973_);
lean_dec_ref(v_e_x27_2972_);
lean_dec_ref(v_fn_2967_);
lean_dec_ref(v_e_2950_);
v_tag_3024_ = 1;
struct lean_results_1 _res = {v___y_2991_, v_tag_3024_};
return _res;
}
}
else
{
uint8_t v_tag_3025_; 
lean_dec(v___y_2987_);
lean_dec_ref(v___x_2986_);
lean_dec(v___y_2978_);
lean_del_object(v___x_2976_);
lean_dec_ref(v_proof_2973_);
lean_dec_ref(v_e_x27_2972_);
lean_dec_ref(v_fn_2967_);
lean_dec_ref(v_e_2950_);
v_tag_3025_ = 1;
struct lean_results_1 _res = {v___y_2989_, v_tag_3025_};
return _res;
}
}
else
{
uint8_t v_tag_3026_; 
lean_dec_ref(v___x_2986_);
lean_dec(v___y_2978_);
lean_del_object(v___x_2976_);
lean_dec_ref(v_proof_2973_);
lean_dec_ref(v_e_x27_2972_);
lean_dec_ref(v_fn_2967_);
lean_dec_ref(v_e_2950_);
v_tag_3026_ = 1;
struct lean_results_1 _res = {v___y_2987_, v_tag_3026_};
return _res;
}
}
else
{
uint8_t v_tag_3027_; 
lean_del_object(v___x_2976_);
lean_dec_ref(v_proof_2973_);
lean_dec_ref(v_e_x27_2972_);
lean_dec_ref(v_fn_2967_);
lean_dec_ref(v_e_2950_);
v_tag_3027_ = 1;
struct lean_results_1 _res = {v___y_2978_, v_tag_3027_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_fn_2967_);
lean_dec_ref(v_e_2950_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2970_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2970_);
lean_dec_ref(v___x_2970_);
return _res;
}
}
else
{
lean_dec_ref(v_fn_2967_);
lean_dec_ref(v_e_2950_);
goto v___jp_2961_;
}
}
else
{
lean_dec_ref(v_fn_2967_);
lean_dec_ref(v_e_2950_);
goto v___jp_2961_;
}
}
v___jp_2961_:
{
lean_object* v___x_2962_; uint8_t v_tag_2963_; 
v___x_2962_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_2963_ = 0;
struct lean_results_1 _res = {v___x_2962_, v_tag_2963_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn___boxed(lean_object* v_e_3029_, lean_object* v_a_3030_, lean_object* v_a_3031_, lean_object* v_a_3032_, lean_object* v_a_3033_, lean_object* v_a_3034_, lean_object* v_a_3035_, lean_object* v_a_3036_, lean_object* v_a_3037_, lean_object* v_a_3038_, lean_object* v_a_3039_){
_start:
{
lean_object* v_res_3040_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn(v_e_3029_, v_a_3030_, v_a_3031_, v_a_3032_, v_a_3033_, v_a_3034_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_);
v_res_3040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3040_, 0, _res.v0);
}
lean_dec(v_a_3038_);
lean_dec_ref(v_a_3037_);
lean_dec(v_a_3036_);
lean_dec_ref(v_a_3035_);
lean_dec(v_a_3034_);
lean_dec_ref(v_a_3033_);
lean_dec(v_a_3032_);
lean_dec_ref(v_a_3031_);
lean_dec(v_a_3030_);
return v_res_3040_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1(lean_object* v_f_3041_, lean_object* v_a_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_, lean_object* v___y_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1___redArg(v_f_3041_, v_a_3042_, v___y_3046_, v___y_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1___boxed(lean_object* v_f_3055_, lean_object* v_a_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_){
_start:
{
lean_object* v_res_3067_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn_spec__0_spec__0_spec__1(v_f_3055_, v_a_3056_, v___y_3057_, v___y_3058_, v___y_3059_, v___y_3060_, v___y_3061_, v___y_3062_, v___y_3063_, v___y_3064_, v___y_3065_);
v_res_3067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3067_, 0, _res.v0);
}
lean_dec(v___y_3065_);
lean_dec_ref(v___y_3064_);
lean_dec(v___y_3063_);
lean_dec_ref(v___y_3062_);
lean_dec(v___y_3061_);
lean_dec_ref(v___y_3060_);
lean_dec(v___y_3059_);
lean_dec_ref(v___y_3058_);
lean_dec(v___y_3057_);
return v_res_3067_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___closed__1(void){
_start:
{
lean_object* v___x_3069_; lean_object* v___x_3070_; 
v___x_3069_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___closed__0));
v___x_3070_ = l_Lean_stringToMessageData(v___x_3069_);
return v___x_3070_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst(lean_object* v_e_3071_, lean_object* v_a_3072_, lean_object* v_a_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_){
_start:
{
if (lean_ptr_tag(v_e_3071_) == 4)
{
lean_object* v_declName_3082_; lean_object* v_us_3083_; lean_object* v___y_3084_; uint8_t v___y_3085_; 
v_declName_3082_ = lean_ctor_get(v_e_3071_, 0);
v_us_3083_ = lean_ctor_get(v_e_3071_, 1);
lean_inc(v_declName_3082_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp_spec__0(v_declName_3082_, v_a_3072_, v_a_3073_, v_a_3074_, v_a_3075_, v_a_3076_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_);
v___y_3084_ = _res.v0;
v___y_3085_ = _res.v1;
}
if (v___y_3085_ == 0)
{
uint8_t v___x_3086_; 
v___x_3086_ = l_Lean_ConstantInfo_isDefinition(v___y_3084_);
if (v___x_3086_ == 0)
{
lean_object* v___x_3087_; uint8_t v_tag_3088_; 
lean_dec(v___y_3084_);
lean_dec_ref_known(v_e_3071_, 2);
v___x_3087_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3087_, 0, v___x_3086_);
lean_ctor_set_uint8(v___x_3087_, 1, v___x_3086_);
v_tag_3088_ = 0;
struct lean_results_1 _res = {v___x_3087_, v_tag_3088_};
return _res;
}
else
{
lean_object* v___y_3089_; uint8_t v___y_3090_; 
lean_inc_ref(v_e_3071_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_isPartialApp(v_e_3071_, v_a_3075_, v_a_3076_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_);
v___y_3089_ = _res.v0;
v___y_3090_ = _res.v1;
}
if (v___y_3090_ == 0)
{
uint8_t v___x_3096_; 
v___x_3096_ = lean_unbox(v___y_3089_);
if (v___x_3096_ == 0)
{
uint8_t v___x_3097_; uint8_t v___x_3098_; 
v___x_3097_ = lean_unbox(v___y_3089_);
v___x_3098_ = l_Lean_ConstantInfo_hasValue(v___y_3084_, v___x_3097_);
if (v___x_3098_ == 0)
{
lean_dec(v___y_3084_);
lean_dec_ref_known(v_e_3071_, 2);
goto v___jp_3091_;
}
else
{
lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; uint8_t v___x_3102_; 
v___x_3099_ = l_Lean_ConstantInfo_levelParams(v___y_3084_);
v___x_3100_ = l_List_lengthTR___redArg(v___x_3099_);
lean_dec(v___x_3099_);
v___x_3101_ = l_List_lengthTR___redArg(v_us_3083_);
v___x_3102_ = lean_nat_dec_eq(v___x_3100_, v___x_3101_);
lean_dec(v___x_3101_);
lean_dec(v___x_3100_);
if (v___x_3102_ == 0)
{
lean_dec(v___y_3084_);
lean_dec_ref_known(v_e_3071_, 2);
goto v___jp_3091_;
}
else
{
uint8_t v___x_3103_; lean_object* v___y_3104_; uint8_t v___y_3105_; 
v___x_3103_ = lean_unbox(v___y_3089_);
lean_inc(v_us_3083_);
{
struct lean_results_1 _res = l_Lean_Core_instantiateValueLevelParams(v___y_3084_, v_us_3083_, v___x_3103_, v_a_3079_, v_a_3080_);
v___y_3104_ = _res.v0;
v___y_3105_ = _res.v1;
}
lean_dec(v___y_3084_);
if (v___y_3105_ == 0)
{
lean_object* v___y_3106_; uint8_t v___y_3107_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v___y_3104_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_);
v___y_3106_ = _res.v0;
v___y_3107_ = _res.v1;
}
if (v___y_3107_ == 0)
{
lean_object* v___y_3108_; uint8_t v___y_3109_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___y_3106_, v_a_3075_, v_a_3076_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_);
v___y_3108_ = _res.v0;
v___y_3109_ = _res.v1;
}
if (v___y_3109_ == 0)
{
lean_object* v___y_3111_; lean_object* v___y_3112_; lean_object* v___y_3113_; lean_object* v___y_3114_; lean_object* v___y_3115_; lean_object* v___y_3116_; lean_object* v_toCold_3124_; lean_object* v_options_3125_; uint8_t v_hasTrace_3126_; 
v_toCold_3124_ = lean_ctor_get(v_a_3079_, 0);
v_options_3125_ = lean_ctor_get(v_toCold_3124_, 2);
v_hasTrace_3126_ = lean_ctor_get_uint8(v_options_3125_, sizeof(void*)*1);
if (v_hasTrace_3126_ == 0)
{
lean_dec_ref_known(v_e_3071_, 2);
v___y_3111_ = v_a_3075_;
v___y_3112_ = v_a_3076_;
v___y_3113_ = v_a_3077_;
v___y_3114_ = v_a_3078_;
v___y_3115_ = v_a_3079_;
v___y_3116_ = v_a_3080_;
goto v___jp_3110_;
}
else
{
lean_object* v_inheritedTraceOptions_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; uint8_t v___x_3130_; 
v_inheritedTraceOptions_3127_ = lean_ctor_get(v_toCold_3124_, 11);
v___x_3128_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__1));
v___x_3129_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__2, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__2_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryUnfold___closed__2);
v___x_3130_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3127_, v_options_3125_, v___x_3129_);
if (v___x_3130_ == 0)
{
lean_dec_ref_known(v_e_3071_, 2);
v___y_3111_ = v_a_3075_;
v___y_3112_ = v_a_3076_;
v___y_3113_ = v_a_3077_;
v___y_3114_ = v_a_3078_;
v___y_3115_ = v_a_3079_;
v___y_3116_ = v_a_3080_;
goto v___jp_3110_;
}
else
{
lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___y_3142_; uint8_t v___y_3143_; 
v___x_3131_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___closed__1, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___closed__1);
lean_inc(v_declName_3082_);
v___x_3132_ = l_Lean_MessageData_ofName(v_declName_3082_);
v___x_3133_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3133_, 0, v___x_3131_);
lean_ctor_set(v___x_3133_, 1, v___x_3132_);
v___x_3134_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9);
v___x_3135_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3135_, 0, v___x_3133_);
lean_ctor_set(v___x_3135_, 1, v___x_3134_);
v___x_3136_ = l_Lean_indentExpr(v_e_3071_);
v___x_3137_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3137_, 0, v___x_3135_);
lean_ctor_set(v___x_3137_, 1, v___x_3136_);
v___x_3138_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_3139_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3139_, 0, v___x_3137_);
lean_ctor_set(v___x_3139_, 1, v___x_3138_);
lean_inc(v___y_3108_);
v___x_3140_ = l_Lean_indentExpr(v___y_3108_);
v___x_3141_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3141_, 0, v___x_3139_);
lean_ctor_set(v___x_3141_, 1, v___x_3140_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg(v___x_3128_, v___x_3141_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_);
v___y_3142_ = _res.v0;
v___y_3143_ = _res.v1;
}
if (v___y_3143_ == 0)
{
lean_dec(v___y_3142_);
v___y_3111_ = v_a_3075_;
v___y_3112_ = v_a_3076_;
v___y_3113_ = v_a_3077_;
v___y_3114_ = v_a_3078_;
v___y_3115_ = v_a_3079_;
v___y_3116_ = v_a_3080_;
goto v___jp_3110_;
}
else
{
uint8_t v_tag_3144_; 
lean_dec(v___y_3108_);
lean_dec(v___y_3089_);
v_tag_3144_ = 1;
struct lean_results_1 _res = {v___y_3142_, v_tag_3144_};
return _res;
}
}
}
v___jp_3110_:
{
lean_object* v___y_3117_; uint8_t v___y_3118_; 
lean_inc(v___y_3108_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v___y_3108_, v___y_3111_, v___y_3112_, v___y_3113_, v___y_3114_, v___y_3115_, v___y_3116_);
v___y_3117_ = _res.v0;
v___y_3118_ = _res.v1;
}
if (v___y_3118_ == 0)
{
lean_object* v___x_3119_; uint8_t v___x_3120_; uint8_t v___x_3121_; uint8_t v_tag_3122_; 
v___x_3119_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3119_, 0, v___y_3108_);
lean_ctor_set(v___x_3119_, 1, v___y_3117_);
v___x_3120_ = lean_unbox(v___y_3089_);
lean_ctor_set_uint8(v___x_3119_, sizeof(void*)*2, v___x_3120_);
v___x_3121_ = lean_unbox(v___y_3089_);
lean_dec(v___y_3089_);
lean_ctor_set_uint8(v___x_3119_, sizeof(void*)*2 + 1, v___x_3121_);
v_tag_3122_ = 0;
struct lean_results_1 _res = {v___x_3119_, v_tag_3122_};
return _res;
}
else
{
uint8_t v_tag_3123_; 
lean_dec(v___y_3108_);
lean_dec(v___y_3089_);
v_tag_3123_ = 1;
struct lean_results_1 _res = {v___y_3117_, v_tag_3123_};
return _res;
}
}
}
else
{
uint8_t v_tag_3145_; 
lean_dec(v___y_3089_);
lean_dec_ref_known(v_e_3071_, 2);
v_tag_3145_ = 1;
struct lean_results_1 _res = {v___y_3108_, v_tag_3145_};
return _res;
}
}
else
{
uint8_t v_tag_3146_; 
lean_dec(v___y_3089_);
lean_dec_ref_known(v_e_3071_, 2);
v_tag_3146_ = 1;
struct lean_results_1 _res = {v___y_3106_, v_tag_3146_};
return _res;
}
}
else
{
uint8_t v_tag_3147_; 
lean_dec(v___y_3089_);
lean_dec_ref_known(v_e_3071_, 2);
v_tag_3147_ = 1;
struct lean_results_1 _res = {v___y_3104_, v_tag_3147_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3148_; uint8_t v_tag_3149_; 
lean_dec(v___y_3089_);
lean_dec(v___y_3084_);
lean_dec_ref_known(v_e_3071_, 2);
v___x_3148_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_3149_ = 0;
struct lean_results_1 _res = {v___x_3148_, v_tag_3149_};
return _res;
}
v___jp_3091_:
{
lean_object* v___x_3092_; uint8_t v___x_3093_; uint8_t v___x_3094_; uint8_t v_tag_3095_; 
v___x_3092_ = lean_alloc_ctor(0, 0, 2);
v___x_3093_ = lean_unbox(v___y_3089_);
lean_ctor_set_uint8(v___x_3092_, 0, v___x_3093_);
v___x_3094_ = lean_unbox(v___y_3089_);
lean_dec(v___y_3089_);
lean_ctor_set_uint8(v___x_3092_, 1, v___x_3094_);
v_tag_3095_ = 0;
struct lean_results_1 _res = {v___x_3092_, v_tag_3095_};
return _res;
}
}
else
{
uint8_t v_tag_3150_; 
lean_dec(v___y_3084_);
lean_dec_ref_known(v_e_3071_, 2);
v_tag_3150_ = 1;
struct lean_results_1 _res = {v___y_3089_, v_tag_3150_};
return _res;
}
}
}
else
{
uint8_t v_tag_3151_; 
lean_dec_ref_known(v_e_3071_, 2);
v_tag_3151_ = 1;
struct lean_results_1 _res = {v___y_3084_, v_tag_3151_};
return _res;
}
}
else
{
lean_object* v___x_3152_; uint8_t v_tag_3153_; 
lean_dec_ref(v_e_3071_);
v___x_3152_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_3153_ = 0;
struct lean_results_1 _res = {v___x_3152_, v_tag_3153_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst___boxed(lean_object* v_e_3154_, lean_object* v_a_3155_, lean_object* v_a_3156_, lean_object* v_a_3157_, lean_object* v_a_3158_, lean_object* v_a_3159_, lean_object* v_a_3160_, lean_object* v_a_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_){
_start:
{
lean_object* v_res_3165_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst(v_e_3154_, v_a_3155_, v_a_3156_, v_a_3157_, v_a_3158_, v_a_3159_, v_a_3160_, v_a_3161_, v_a_3162_, v_a_3163_);
v_res_3165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3165_, 0, _res.v0);
}
lean_dec(v_a_3163_);
lean_dec_ref(v_a_3162_);
lean_dec(v_a_3161_);
lean_dec_ref(v_a_3160_);
lean_dec(v_a_3159_);
lean_dec_ref(v_a_3158_);
lean_dec(v_a_3157_);
lean_dec_ref(v_a_3156_);
lean_dec(v_a_3155_);
return v_res_3165_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___lam__0(lean_object* v_x_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_){
_start:
{
lean_object* v___y_3178_; uint8_t v___y_3179_; 
lean_inc_ref(v___y_3167_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryCbvTheorems(v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_, v___y_3176_);
v___y_3178_ = _res.v0;
v___y_3179_ = _res.v1;
}
if (v___y_3179_ == 0)
{
if (lean_obj_tag(v___y_3178_) == 0)
{
uint8_t v_done_3180_; 
v_done_3180_ = lean_ctor_get_uint8(v___y_3178_, 0);
if (v_done_3180_ == 0)
{
uint8_t v_contextDependent_3181_; lean_object* v___y_3182_; uint8_t v___y_3183_; 
v_contextDependent_3181_ = lean_ctor_get_uint8(v___y_3178_, 1);
lean_dec_ref_known(v___y_3178_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleConst(v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_, v___y_3176_);
v___y_3182_ = _res.v0;
v___y_3183_ = _res.v1;
}
if (v___y_3183_ == 0)
{
uint8_t v___y_3185_; 
if (v_contextDependent_3181_ == 0)
{
struct lean_results_1 _res = {v___y_3182_, v___y_3183_};
return _res;
}
else
{
if (lean_obj_tag(v___y_3182_) == 0)
{
uint8_t v_contextDependent_3188_; 
v_contextDependent_3188_ = lean_ctor_get_uint8(v___y_3182_, 1);
v___y_3185_ = v_contextDependent_3188_;
goto v___jp_3184_;
}
else
{
uint8_t v_contextDependent_3189_; 
v_contextDependent_3189_ = lean_ctor_get_uint8(v___y_3182_, sizeof(void*)*2 + 1);
v___y_3185_ = v_contextDependent_3189_;
goto v___jp_3184_;
}
}
v___jp_3184_:
{
if (v___y_3185_ == 0)
{
lean_object* v___x_3186_; uint8_t v_tag_3187_; 
v___x_3186_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_3182_);
v_tag_3187_ = 0;
struct lean_results_1 _res = {v___x_3186_, v_tag_3187_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3182_, v___y_3183_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_3182_, v___y_3183_};
return _res;
}
}
else
{
lean_dec_ref(v___y_3167_);
struct lean_results_1 _res = {v___y_3178_, v___y_3179_};
return _res;
}
}
else
{
lean_dec_ref(v___y_3167_);
struct lean_results_1 _res = {v___y_3178_, v___y_3179_};
return _res;
}
}
else
{
lean_dec_ref(v___y_3167_);
struct lean_results_1 _res = {v___y_3178_, v___y_3179_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___lam__0___boxed(lean_object* v_x_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_, lean_object* v___y_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_){
_start:
{
lean_object* v_res_3202_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___lam__0(v_x_3190_, v___y_3191_, v___y_3192_, v___y_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_);
v_res_3202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3202_, 0, _res.v0);
}
lean_dec(v___y_3200_);
lean_dec_ref(v___y_3199_);
lean_dec(v___y_3198_);
lean_dec_ref(v___y_3197_);
lean_dec(v___y_3196_);
lean_dec_ref(v___y_3195_);
lean_dec(v___y_3194_);
lean_dec_ref(v___y_3193_);
lean_dec(v___y_3192_);
return v_res_3202_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep(lean_object* v_e_3206_, lean_object* v_a_3207_, lean_object* v_a_3208_, lean_object* v_a_3209_, lean_object* v_a_3210_, lean_object* v_a_3211_, lean_object* v_a_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_){
_start:
{
switch(lean_ptr_tag(v_e_3206_))
{
case 9:
{
return l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_foldLit___redArg(v_e_3206_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
}
case 11:
{
return l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj(v_e_3206_, v_a_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
}
case 4:
{
lean_object* v___x_3224_; lean_object* v___y_3225_; uint8_t v___y_3226_; 
v___x_3224_ = lean_box(0);
lean_inc_ref(v_e_3206_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleOpaqueConst(v_e_3206_, v_a_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
v___y_3225_ = _res.v0;
v___y_3226_ = _res.v1;
}
if (v___y_3226_ == 0)
{
if (lean_obj_tag(v___y_3225_) == 0)
{
uint8_t v_done_3227_; 
v_done_3227_ = lean_ctor_get_uint8(v___y_3225_, 0);
if (v_done_3227_ == 0)
{
uint8_t v_contextDependent_3228_; lean_object* v___y_3229_; uint8_t v___y_3230_; 
v_contextDependent_3228_ = lean_ctor_get_uint8(v___y_3225_, 1);
lean_dec_ref_known(v___y_3225_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___lam__0(v___x_3224_, v_e_3206_, v_a_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
v___y_3229_ = _res.v0;
v___y_3230_ = _res.v1;
}
if (v___y_3230_ == 0)
{
uint8_t v___y_3232_; 
if (v_contextDependent_3228_ == 0)
{
struct lean_results_1 _res = {v___y_3229_, v___y_3230_};
return _res;
}
else
{
if (lean_obj_tag(v___y_3229_) == 0)
{
uint8_t v_contextDependent_3235_; 
v_contextDependent_3235_ = lean_ctor_get_uint8(v___y_3229_, 1);
v___y_3232_ = v_contextDependent_3235_;
goto v___jp_3231_;
}
else
{
uint8_t v_contextDependent_3236_; 
v_contextDependent_3236_ = lean_ctor_get_uint8(v___y_3229_, sizeof(void*)*2 + 1);
v___y_3232_ = v_contextDependent_3236_;
goto v___jp_3231_;
}
}
v___jp_3231_:
{
if (v___y_3232_ == 0)
{
lean_object* v___x_3233_; uint8_t v_tag_3234_; 
v___x_3233_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_3229_);
v_tag_3234_ = 0;
struct lean_results_1 _res = {v___x_3233_, v_tag_3234_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3229_, v___y_3230_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_3229_, v___y_3230_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_3206_, 2);
struct lean_results_1 _res = {v___y_3225_, v___y_3226_};
return _res;
}
}
else
{
uint8_t v_done_3237_; 
v_done_3237_ = lean_ctor_get_uint8(v___y_3225_, sizeof(void*)*2);
if (v_done_3237_ == 0)
{
lean_object* v_e_x27_3238_; lean_object* v_proof_3239_; uint8_t v_contextDependent_3240_; lean_object* v___x_3242_; uint8_t v_isShared_3243_; uint8_t v_isSharedCheck_3271_; 
v_e_x27_3238_ = lean_ctor_get(v___y_3225_, 0);
v_proof_3239_ = lean_ctor_get(v___y_3225_, 1);
v_contextDependent_3240_ = lean_ctor_get_uint8(v___y_3225_, sizeof(void*)*2 + 1);
v_isSharedCheck_3271_ = !lean_is_exclusive(v___y_3225_);
if (v_isSharedCheck_3271_ == 0)
{
v___x_3242_ = v___y_3225_;
v_isShared_3243_ = v_isSharedCheck_3271_;
goto v_resetjp_3241_;
}
else
{
lean_inc(v_proof_3239_);
lean_inc(v_e_x27_3238_);
lean_dec(v___y_3225_);
v___x_3242_ = lean_box(0);
v_isShared_3243_ = v_isSharedCheck_3271_;
goto v_resetjp_3241_;
}
v_resetjp_3241_:
{
lean_object* v___y_3244_; uint8_t v___y_3245_; 
lean_inc_ref(v_e_x27_3238_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___lam__0(v___x_3224_, v_e_x27_3238_, v_a_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
v___y_3244_ = _res.v0;
v___y_3245_ = _res.v1;
}
if (v___y_3245_ == 0)
{
if (lean_obj_tag(v___y_3244_) == 0)
{
uint8_t v_done_3246_; uint8_t v_contextDependent_3247_; uint8_t v___y_3249_; 
lean_dec_ref_known(v_e_3206_, 2);
v_done_3246_ = lean_ctor_get_uint8(v___y_3244_, 0);
v_contextDependent_3247_ = lean_ctor_get_uint8(v___y_3244_, 1);
lean_dec_ref_known(v___y_3244_, 0);
if (v_contextDependent_3240_ == 0)
{
v___y_3249_ = v_contextDependent_3247_;
goto v___jp_3248_;
}
else
{
v___y_3249_ = v_contextDependent_3240_;
goto v___jp_3248_;
}
v___jp_3248_:
{
lean_object* v___x_3251_; 
if (v_isShared_3243_ == 0)
{
v___x_3251_ = v___x_3242_;
goto v_reusejp_3250_;
}
else
{
lean_object* v_reuseFailAlloc_3253_; 
v_reuseFailAlloc_3253_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3253_, 0, v_e_x27_3238_);
lean_ctor_set(v_reuseFailAlloc_3253_, 1, v_proof_3239_);
v___x_3251_ = v_reuseFailAlloc_3253_;
goto v_reusejp_3250_;
}
v_reusejp_3250_:
{
uint8_t v_tag_3252_; 
lean_ctor_set_uint8(v___x_3251_, sizeof(void*)*2, v_done_3246_);
lean_ctor_set_uint8(v___x_3251_, sizeof(void*)*2 + 1, v___y_3249_);
v_tag_3252_ = 0;
struct lean_results_1 _res = {v___x_3251_, v_tag_3252_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_3254_; lean_object* v_proof_3255_; uint8_t v_done_3256_; uint8_t v_contextDependent_3257_; lean_object* v___x_3259_; uint8_t v_isShared_3260_; uint8_t v_isSharedCheck_3270_; 
lean_del_object(v___x_3242_);
v_e_x27_3254_ = lean_ctor_get(v___y_3244_, 0);
v_proof_3255_ = lean_ctor_get(v___y_3244_, 1);
v_done_3256_ = lean_ctor_get_uint8(v___y_3244_, sizeof(void*)*2);
v_contextDependent_3257_ = lean_ctor_get_uint8(v___y_3244_, sizeof(void*)*2 + 1);
v_isSharedCheck_3270_ = !lean_is_exclusive(v___y_3244_);
if (v_isSharedCheck_3270_ == 0)
{
v___x_3259_ = v___y_3244_;
v_isShared_3260_ = v_isSharedCheck_3270_;
goto v_resetjp_3258_;
}
else
{
lean_inc(v_proof_3255_);
lean_inc(v_e_x27_3254_);
lean_dec(v___y_3244_);
v___x_3259_ = lean_box(0);
v_isShared_3260_ = v_isSharedCheck_3270_;
goto v_resetjp_3258_;
}
v_resetjp_3258_:
{
lean_object* v___y_3261_; uint8_t v___y_3262_; 
lean_inc_ref(v_e_x27_3254_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_3206_, v_e_x27_3238_, v_proof_3239_, v_e_x27_3254_, v_proof_3255_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
v___y_3261_ = _res.v0;
v___y_3262_ = _res.v1;
}
if (v___y_3262_ == 0)
{
uint8_t v___y_3264_; 
if (v_contextDependent_3240_ == 0)
{
v___y_3264_ = v_contextDependent_3257_;
goto v___jp_3263_;
}
else
{
v___y_3264_ = v_contextDependent_3240_;
goto v___jp_3263_;
}
v___jp_3263_:
{
lean_object* v___x_3266_; 
if (v_isShared_3260_ == 0)
{
lean_ctor_set(v___x_3259_, 1, v___y_3261_);
v___x_3266_ = v___x_3259_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3268_; 
v_reuseFailAlloc_3268_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3268_, 0, v_e_x27_3254_);
lean_ctor_set(v_reuseFailAlloc_3268_, 1, v___y_3261_);
lean_ctor_set_uint8(v_reuseFailAlloc_3268_, sizeof(void*)*2, v_done_3256_);
v___x_3266_ = v_reuseFailAlloc_3268_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
uint8_t v_tag_3267_; 
lean_ctor_set_uint8(v___x_3266_, sizeof(void*)*2 + 1, v___y_3264_);
v_tag_3267_ = 0;
struct lean_results_1 _res = {v___x_3266_, v_tag_3267_};
return _res;
}
}
}
else
{
uint8_t v_tag_3269_; 
lean_del_object(v___x_3259_);
lean_dec_ref(v_e_x27_3254_);
v_tag_3269_ = 1;
struct lean_results_1 _res = {v___y_3261_, v_tag_3269_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_3242_);
lean_dec_ref(v_proof_3239_);
lean_dec_ref(v_e_x27_3238_);
lean_dec_ref_known(v_e_3206_, 2);
struct lean_results_1 _res = {v___y_3244_, v___y_3245_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_e_3206_, 2);
struct lean_results_1 _res = {v___y_3225_, v___y_3226_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_e_3206_, 2);
struct lean_results_1 _res = {v___y_3225_, v___y_3226_};
return _res;
}
}
case 5:
{
lean_object* v___y_3272_; uint8_t v___y_3273_; 
lean_inc_ref(v_e_3206_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_tryMatcher(v_e_3206_, v_a_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
v___y_3272_ = _res.v0;
v___y_3273_ = _res.v1;
}
if (v___y_3273_ == 0)
{
if (lean_obj_tag(v___y_3272_) == 0)
{
uint8_t v_done_3274_; 
v_done_3274_ = lean_ctor_get_uint8(v___y_3272_, 0);
if (v_done_3274_ == 0)
{
uint8_t v_contextDependent_3275_; lean_object* v___y_3276_; uint8_t v___y_3277_; 
v_contextDependent_3275_ = lean_ctor_get_uint8(v___y_3272_, 1);
lean_dec_ref_known(v___y_3272_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_simplifyAppFn(v_e_3206_, v_a_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
v___y_3276_ = _res.v0;
v___y_3277_ = _res.v1;
}
if (v___y_3277_ == 0)
{
uint8_t v___y_3279_; 
if (v_contextDependent_3275_ == 0)
{
struct lean_results_1 _res = {v___y_3276_, v___y_3277_};
return _res;
}
else
{
if (lean_obj_tag(v___y_3276_) == 0)
{
uint8_t v_contextDependent_3282_; 
v_contextDependent_3282_ = lean_ctor_get_uint8(v___y_3276_, 1);
v___y_3279_ = v_contextDependent_3282_;
goto v___jp_3278_;
}
else
{
uint8_t v_contextDependent_3283_; 
v_contextDependent_3283_ = lean_ctor_get_uint8(v___y_3276_, sizeof(void*)*2 + 1);
v___y_3279_ = v_contextDependent_3283_;
goto v___jp_3278_;
}
}
v___jp_3278_:
{
if (v___y_3279_ == 0)
{
lean_object* v___x_3280_; uint8_t v_tag_3281_; 
v___x_3280_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_3276_);
v_tag_3281_ = 0;
struct lean_results_1 _res = {v___x_3280_, v_tag_3281_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3276_, v___y_3277_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_3276_, v___y_3277_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_3206_, 2);
struct lean_results_1 _res = {v___y_3272_, v___y_3273_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_3206_, 2);
struct lean_results_1 _res = {v___y_3272_, v___y_3273_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_3206_, 2);
struct lean_results_1 _res = {v___y_3272_, v___y_3273_};
return _res;
}
}
case 8:
{
uint8_t v___x_3284_; 
v___x_3284_ = l_Lean_Expr_letNondep_x21(v_e_3206_);
if (v___x_3284_ == 0)
{
lean_object* v___y_3285_; uint8_t v___y_3286_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_zeta___redArg(v_e_3206_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
v___y_3285_ = _res.v0;
v___y_3286_ = _res.v1;
}
lean_dec_ref_known(v_e_3206_, 4);
struct lean_results_1 _res = {v___y_3285_, v___y_3286_};
return _res;
}
else
{
lean_object* v___y_3287_; uint8_t v___y_3288_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_toBetaApp(v_e_3206_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
v___y_3287_ = _res.v0;
v___y_3288_ = _res.v1;
}
if (v___y_3288_ == 0)
{
lean_object* v_e_3289_; lean_object* v_h_3290_; uint8_t v___x_3291_; lean_object* v___x_3292_; uint8_t v_tag_3293_; 
v_e_3289_ = lean_ctor_get(v___y_3287_, 2);
lean_inc_ref(v_e_3289_);
v_h_3290_ = lean_ctor_get(v___y_3287_, 3);
lean_inc_ref(v_h_3290_);
lean_dec(v___y_3287_);
v___x_3291_ = 0;
v___x_3292_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3292_, 0, v_e_3289_);
lean_ctor_set(v___x_3292_, 1, v_h_3290_);
lean_ctor_set_uint8(v___x_3292_, sizeof(void*)*2, v___x_3291_);
lean_ctor_set_uint8(v___x_3292_, sizeof(void*)*2 + 1, v___x_3291_);
v_tag_3293_ = 0;
struct lean_results_1 _res = {v___x_3292_, v_tag_3293_};
return _res;
}
else
{
uint8_t v_tag_3294_; 
v_tag_3294_ = 1;
struct lean_results_1 _res = {v___y_3287_, v_tag_3294_};
return _res;
}
}
}
case 7:
{
lean_dec_ref_known(v_e_3206_, 3);
goto v___jp_3217_;
}
case 6:
{
lean_dec_ref_known(v_e_3206_, 3);
goto v___jp_3217_;
}
case 1:
{
lean_object* v___x_3295_; uint8_t v_tag_3296_; 
lean_dec_ref_known(v_e_3206_, 1);
v___x_3295_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___closed__0));
v_tag_3296_ = 0;
struct lean_results_1 _res = {v___x_3295_, v_tag_3296_};
return _res;
}
case 2:
{
lean_object* v___x_3297_; uint8_t v_tag_3298_; 
lean_dec_ref_known(v_e_3206_, 1);
v___x_3297_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___closed__0));
v_tag_3298_ = 0;
struct lean_results_1 _res = {v___x_3297_, v_tag_3298_};
return _res;
}
case 0:
{
lean_object* v___x_3299_; uint8_t v_tag_3300_; 
lean_dec_ref_known(v_e_3206_, 1);
v___x_3299_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___closed__0));
v_tag_3300_ = 0;
struct lean_results_1 _res = {v___x_3299_, v_tag_3300_};
return _res;
}
case 3:
{
lean_object* v___x_3301_; uint8_t v_tag_3302_; 
lean_dec_ref_known(v_e_3206_, 1);
v___x_3301_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___closed__0));
v_tag_3302_ = 0;
struct lean_results_1 _res = {v___x_3301_, v_tag_3302_};
return _res;
}
default: 
{
lean_object* v___x_3303_; uint8_t v_tag_3304_; 
lean_dec_ref(v_e_3206_);
v___x_3303_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__12));
v_tag_3304_ = 0;
struct lean_results_1 _res = {v___x_3303_, v_tag_3304_};
return _res;
}
}
v___jp_3217_:
{
lean_object* v___x_3218_; uint8_t v_tag_3219_; 
v___x_3218_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___closed__0));
v_tag_3219_ = 0;
struct lean_results_1 _res = {v___x_3218_, v_tag_3219_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep___boxed(lean_object* v_e_3305_, lean_object* v_a_3306_, lean_object* v_a_3307_, lean_object* v_a_3308_, lean_object* v_a_3309_, lean_object* v_a_3310_, lean_object* v_a_3311_, lean_object* v_a_3312_, lean_object* v_a_3313_, lean_object* v_a_3314_, lean_object* v_a_3315_){
_start:
{
lean_object* v_res_3316_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep(v_e_3305_, v_a_3306_, v_a_3307_, v_a_3308_, v_a_3309_, v_a_3310_, v_a_3311_, v_a_3312_, v_a_3313_, v_a_3314_);
v_res_3316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3316_, 0, _res.v0);
}
lean_dec(v_a_3314_);
lean_dec_ref(v_a_3313_);
lean_dec(v_a_3312_);
lean_dec_ref(v_a_3311_);
lean_dec(v_a_3310_);
lean_dec_ref(v_a_3309_);
lean_dec(v_a_3308_);
lean_dec_ref(v_a_3307_);
lean_dec(v_a_3306_);
return v_res_3316_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPre(lean_object* v_simprocs_3317_, lean_object* v_a_3318_, lean_object* v_a_3319_, lean_object* v_a_3320_, lean_object* v_a_3321_, lean_object* v_a_3322_, lean_object* v_a_3323_, lean_object* v_a_3324_, lean_object* v_a_3325_, lean_object* v_a_3326_, lean_object* v_a_3327_){
_start:
{
lean_object* v___y_3330_; lean_object* v___y_3331_; uint8_t v___y_3332_; lean_object* v___y_3335_; uint8_t v___y_3336_; 
lean_inc_ref(v_a_3318_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_isBuiltinValue___redArg(v_a_3318_);
v___y_3335_ = _res.v0;
v___y_3336_ = _res.v1;
}
if (v___y_3336_ == 0)
{
if (lean_obj_tag(v___y_3335_) == 0)
{
uint8_t v_done_3337_; uint8_t v_contextDependent_3338_; lean_object* v___y_3340_; lean_object* v_a_3341_; lean_object* v___y_3345_; lean_object* v___y_3346_; uint8_t v___y_3347_; 
v_done_3337_ = lean_ctor_get_uint8(v___y_3335_, 0);
v_contextDependent_3338_ = lean_ctor_get_uint8(v___y_3335_, 1);
if (v_done_3337_ == 0)
{
lean_object* v___x_3350_; 
lean_dec_ref_known(v___y_3335_, 0);
lean_inc_ref(v_a_3318_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_isProofTerm___redArg(v_a_3318_, v_a_3322_, v_a_3323_, v_a_3324_, v_a_3325_, v_a_3326_, v_a_3327_);
v___x_3350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3350_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_3350_) == 0)
{
lean_object* v_a_3351_; 
v_a_3351_ = lean_ctor_get(v___x_3350_, 0);
lean_inc(v_a_3351_);
if (lean_obj_tag(v_a_3351_) == 0)
{
uint8_t v_done_3352_; uint8_t v_contextDependent_3353_; lean_object* v___y_3355_; lean_object* v_a_3356_; 
v_done_3352_ = lean_ctor_get_uint8(v_a_3351_, 0);
v_contextDependent_3353_ = lean_ctor_get_uint8(v_a_3351_, 1);
if (v_done_3352_ == 0)
{
lean_object* v_pre_3359_; lean_object* v_erased_3360_; lean_object* v___x_3361_; 
lean_dec_ref_known(v_a_3351_, 0);
lean_dec_ref_known(v___x_3350_, 1);
v_pre_3359_ = lean_ctor_get(v_simprocs_3317_, 0);
v_erased_3360_ = lean_ctor_get(v_simprocs_3317_, 4);
lean_inc_ref(v_a_3318_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvSimprocDispatch(v_pre_3359_, v_erased_3360_, v_a_3318_, v_a_3319_, v_a_3320_, v_a_3321_, v_a_3322_, v_a_3323_, v_a_3324_, v_a_3325_, v_a_3326_, v_a_3327_);
v___x_3361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3361_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_3361_) == 0)
{
lean_object* v_a_3362_; 
v_a_3362_ = lean_ctor_get(v___x_3361_, 0);
lean_inc(v_a_3362_);
if (lean_obj_tag(v_a_3362_) == 0)
{
uint8_t v_done_3363_; 
v_done_3363_ = lean_ctor_get_uint8(v_a_3362_, 0);
if (v_done_3363_ == 0)
{
uint8_t v_contextDependent_3364_; lean_object* v___x_3365_; 
lean_dec_ref_known(v___x_3361_, 1);
v_contextDependent_3364_ = lean_ctor_get_uint8(v_a_3362_, 1);
lean_dec_ref_known(v_a_3362_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPreStep(v_a_3318_, v_a_3319_, v_a_3320_, v_a_3321_, v_a_3322_, v_a_3323_, v_a_3324_, v_a_3325_, v_a_3326_, v_a_3327_);
v___x_3365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3365_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_3365_) == 0)
{
lean_object* v_a_3366_; uint8_t v___y_3368_; 
v_a_3366_ = lean_ctor_get(v___x_3365_, 0);
lean_inc(v_a_3366_);
if (v_contextDependent_3364_ == 0)
{
v___y_3355_ = v___x_3365_;
v_a_3356_ = v_a_3366_;
goto v___jp_3354_;
}
else
{
if (lean_obj_tag(v_a_3366_) == 0)
{
uint8_t v_contextDependent_3378_; 
v_contextDependent_3378_ = lean_ctor_get_uint8(v_a_3366_, 1);
v___y_3368_ = v_contextDependent_3378_;
goto v___jp_3367_;
}
else
{
uint8_t v_contextDependent_3379_; 
v_contextDependent_3379_ = lean_ctor_get_uint8(v_a_3366_, sizeof(void*)*2 + 1);
v___y_3368_ = v_contextDependent_3379_;
goto v___jp_3367_;
}
}
v___jp_3367_:
{
if (v___y_3368_ == 0)
{
lean_object* v___x_3370_; uint8_t v_isShared_3371_; uint8_t v_isSharedCheck_3376_; 
v_isSharedCheck_3376_ = !lean_is_exclusive(v___x_3365_);
if (v_isSharedCheck_3376_ == 0)
{
lean_object* v_unused_3377_; 
v_unused_3377_ = lean_ctor_get(v___x_3365_, 0);
lean_dec(v_unused_3377_);
v___x_3370_ = v___x_3365_;
v_isShared_3371_ = v_isSharedCheck_3376_;
goto v_resetjp_3369_;
}
else
{
lean_dec(v___x_3365_);
v___x_3370_ = lean_box(0);
v_isShared_3371_ = v_isSharedCheck_3376_;
goto v_resetjp_3369_;
}
v_resetjp_3369_:
{
lean_object* v___x_3372_; lean_object* v___x_3374_; 
v___x_3372_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_3366_);
lean_inc_ref(v___x_3372_);
if (v_isShared_3371_ == 0)
{
lean_ctor_set(v___x_3370_, 0, v___x_3372_);
v___x_3374_ = v___x_3370_;
goto v_reusejp_3373_;
}
else
{
lean_object* v_reuseFailAlloc_3375_; 
v_reuseFailAlloc_3375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3375_, 0, v___x_3372_);
v___x_3374_ = v_reuseFailAlloc_3375_;
goto v_reusejp_3373_;
}
v_reusejp_3373_:
{
v___y_3355_ = v___x_3374_;
v_a_3356_ = v___x_3372_;
goto v___jp_3354_;
}
}
}
else
{
v___y_3355_ = v___x_3365_;
v_a_3356_ = v_a_3366_;
goto v___jp_3354_;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3365_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3365_);
lean_dec_ref(v___x_3365_);
return _res;
}
}
else
{
lean_dec_ref(v_a_3318_);
v___y_3355_ = v___x_3361_;
v_a_3356_ = v_a_3362_;
goto v___jp_3354_;
}
}
else
{
lean_dec_ref(v_a_3318_);
v___y_3355_ = v___x_3361_;
v_a_3356_ = v_a_3362_;
goto v___jp_3354_;
}
}
else
{
lean_dec_ref(v_a_3318_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3361_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3361_);
lean_dec_ref(v___x_3361_);
return _res;
}
}
else
{
lean_dec_ref(v_a_3318_);
v___y_3340_ = v___x_3350_;
v_a_3341_ = v_a_3351_;
goto v___jp_3339_;
}
v___jp_3354_:
{
if (v_contextDependent_3353_ == 0)
{
v___y_3340_ = v___y_3355_;
v_a_3341_ = v_a_3356_;
goto v___jp_3339_;
}
else
{
if (lean_ptr_tag(v_a_3356_) == 0)
{
uint8_t v_contextDependent_3357_; 
v_contextDependent_3357_ = lean_ctor_get_uint8(v_a_3356_, 1);
v___y_3345_ = v___y_3355_;
v___y_3346_ = v_a_3356_;
v___y_3347_ = v_contextDependent_3357_;
goto v___jp_3344_;
}
else
{
uint8_t v_contextDependent_3358_; 
v_contextDependent_3358_ = lean_ctor_get_uint8(v_a_3356_, sizeof(void*)*2 + 1);
v___y_3345_ = v___y_3355_;
v___y_3346_ = v_a_3356_;
v___y_3347_ = v_contextDependent_3358_;
goto v___jp_3344_;
}
}
}
}
else
{
lean_dec_ref(v_a_3318_);
v___y_3340_ = v___x_3350_;
v_a_3341_ = v_a_3351_;
goto v___jp_3339_;
}
}
else
{
lean_dec_ref(v_a_3318_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3350_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3350_);
lean_dec_ref(v___x_3350_);
return _res;
}
}
else
{
lean_dec_ref(v_a_3318_);
struct lean_results_1 _res = {v___y_3335_, v___y_3336_};
return _res;
}
v___jp_3339_:
{
if (v_contextDependent_3338_ == 0)
{
lean_dec_ref(v_a_3341_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3340_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3340_);
lean_dec_ref(v___y_3340_);
return _res;
}
else
{
if (lean_ptr_tag(v_a_3341_) == 0)
{
uint8_t v_contextDependent_3342_; 
v_contextDependent_3342_ = lean_ctor_get_uint8(v_a_3341_, 1);
v___y_3330_ = v___y_3340_;
v___y_3331_ = v_a_3341_;
v___y_3332_ = v_contextDependent_3342_;
goto v___jp_3329_;
}
else
{
uint8_t v_contextDependent_3343_; 
v_contextDependent_3343_ = lean_ctor_get_uint8(v_a_3341_, sizeof(void*)*2 + 1);
v___y_3330_ = v___y_3340_;
v___y_3331_ = v_a_3341_;
v___y_3332_ = v_contextDependent_3343_;
goto v___jp_3329_;
}
}
}
v___jp_3344_:
{
if (v___y_3347_ == 0)
{
lean_object* v___x_3348_; lean_object* v___x_3349_; 
lean_dec_ref(v___y_3345_);
v___x_3348_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_3346_);
lean_inc_ref(v___x_3348_);
v___x_3349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3349_, 0, v___x_3348_);
v___y_3340_ = v___x_3349_;
v_a_3341_ = v___x_3348_;
goto v___jp_3339_;
}
else
{
v___y_3340_ = v___y_3345_;
v_a_3341_ = v___y_3346_;
goto v___jp_3339_;
}
}
}
else
{
lean_dec_ref(v_a_3318_);
struct lean_results_1 _res = {v___y_3335_, v___y_3336_};
return _res;
}
}
else
{
lean_dec_ref(v_a_3318_);
struct lean_results_1 _res = {v___y_3335_, v___y_3336_};
return _res;
}
v___jp_3329_:
{
if (v___y_3332_ == 0)
{
lean_object* v___x_3333_; uint8_t v_tag_3334_; 
lean_dec_ref(v___y_3330_);
v___x_3333_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_3331_);
v_tag_3334_ = 0;
struct lean_results_1 _res = {v___x_3333_, v_tag_3334_};
return _res;
}
else
{
lean_dec_ref(v___y_3331_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3330_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3330_);
lean_dec_ref(v___y_3330_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPre___boxed(lean_object* v_simprocs_3380_, lean_object* v_a_3381_, lean_object* v_a_3382_, lean_object* v_a_3383_, lean_object* v_a_3384_, lean_object* v_a_3385_, lean_object* v_a_3386_, lean_object* v_a_3387_, lean_object* v_a_3388_, lean_object* v_a_3389_, lean_object* v_a_3390_, lean_object* v_a_3391_){
_start:
{
lean_object* v_res_3392_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPre(v_simprocs_3380_, v_a_3381_, v_a_3382_, v_a_3383_, v_a_3384_, v_a_3385_, v_a_3386_, v_a_3387_, v_a_3388_, v_a_3389_, v_a_3390_);
v_res_3392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3392_, 0, _res.v0);
}
lean_dec(v_a_3390_);
lean_dec_ref(v_a_3389_);
lean_dec(v_a_3388_);
lean_dec_ref(v_a_3387_);
lean_dec(v_a_3386_);
lean_dec_ref(v_a_3385_);
lean_dec(v_a_3384_);
lean_dec_ref(v_a_3383_);
lean_dec(v_a_3382_);
lean_dec_ref(v_simprocs_3380_);
return v_res_3392_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPost(lean_object* v_simprocs_3397_, lean_object* v_a_3398_, lean_object* v_a_3399_, lean_object* v_a_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_, lean_object* v_a_3407_){
_start:
{
lean_object* v___y_3410_; lean_object* v___y_3411_; uint8_t v___y_3412_; lean_object* v___x_3415_; lean_object* v___y_3416_; uint8_t v___y_3417_; 
v___x_3415_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPost___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_EvalGround_0__Lean_Meta_Sym_Simp_evalGroundCore___redArg(v_a_3398_, v___x_3415_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_, v_a_3407_);
v___y_3416_ = _res.v0;
v___y_3417_ = _res.v1;
}
if (v___y_3417_ == 0)
{
if (lean_obj_tag(v___y_3416_) == 0)
{
uint8_t v_done_3418_; uint8_t v_contextDependent_3419_; lean_object* v___y_3421_; lean_object* v_a_3422_; lean_object* v___y_3426_; lean_object* v___y_3427_; uint8_t v___y_3428_; 
v_done_3418_ = lean_ctor_get_uint8(v___y_3416_, 0);
v_contextDependent_3419_ = lean_ctor_get_uint8(v___y_3416_, 1);
if (v_done_3418_ == 0)
{
lean_object* v_eval_3431_; lean_object* v_post_3432_; lean_object* v_erased_3433_; lean_object* v___x_3434_; 
lean_dec_ref_known(v___y_3416_, 0);
v_eval_3431_ = lean_ctor_get(v_simprocs_3397_, 1);
v_post_3432_ = lean_ctor_get(v_simprocs_3397_, 2);
v_erased_3433_ = lean_ctor_get(v_simprocs_3397_, 4);
lean_inc_ref(v_a_3398_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvSimprocDispatch(v_eval_3431_, v_erased_3433_, v_a_3398_, v_a_3399_, v_a_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_, v_a_3407_);
v___x_3434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3434_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_3434_) == 0)
{
lean_object* v_a_3435_; 
v_a_3435_ = lean_ctor_get(v___x_3434_, 0);
lean_inc(v_a_3435_);
if (lean_obj_tag(v_a_3435_) == 0)
{
uint8_t v_done_3436_; uint8_t v_contextDependent_3437_; lean_object* v___y_3439_; lean_object* v_a_3440_; 
v_done_3436_ = lean_ctor_get_uint8(v_a_3435_, 0);
v_contextDependent_3437_ = lean_ctor_get_uint8(v_a_3435_, 1);
if (v_done_3436_ == 0)
{
lean_object* v___x_3443_; 
lean_dec_ref_known(v_a_3435_, 0);
lean_dec_ref_known(v___x_3434_, 1);
lean_inc_ref(v_a_3398_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleApp(v_a_3398_, v_a_3399_, v_a_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_, v_a_3407_);
v___x_3443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3443_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_3443_) == 0)
{
lean_object* v_a_3444_; 
v_a_3444_ = lean_ctor_get(v___x_3443_, 0);
lean_inc(v_a_3444_);
if (lean_obj_tag(v_a_3444_) == 0)
{
uint8_t v_done_3445_; 
v_done_3445_ = lean_ctor_get_uint8(v_a_3444_, 0);
if (v_done_3445_ == 0)
{
uint8_t v_contextDependent_3446_; lean_object* v___x_3447_; 
lean_dec_ref_known(v___x_3443_, 1);
v_contextDependent_3446_ = lean_ctor_get_uint8(v_a_3444_, 1);
lean_dec_ref_known(v_a_3444_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvSimprocDispatch(v_post_3432_, v_erased_3433_, v_a_3398_, v_a_3399_, v_a_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_, v_a_3407_);
v___x_3447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3447_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_3447_) == 0)
{
lean_object* v_a_3448_; uint8_t v___y_3450_; 
v_a_3448_ = lean_ctor_get(v___x_3447_, 0);
lean_inc(v_a_3448_);
if (v_contextDependent_3446_ == 0)
{
v___y_3439_ = v___x_3447_;
v_a_3440_ = v_a_3448_;
goto v___jp_3438_;
}
else
{
if (lean_obj_tag(v_a_3448_) == 0)
{
uint8_t v_contextDependent_3460_; 
v_contextDependent_3460_ = lean_ctor_get_uint8(v_a_3448_, 1);
v___y_3450_ = v_contextDependent_3460_;
goto v___jp_3449_;
}
else
{
uint8_t v_contextDependent_3461_; 
v_contextDependent_3461_ = lean_ctor_get_uint8(v_a_3448_, sizeof(void*)*2 + 1);
v___y_3450_ = v_contextDependent_3461_;
goto v___jp_3449_;
}
}
v___jp_3449_:
{
if (v___y_3450_ == 0)
{
lean_object* v___x_3452_; uint8_t v_isShared_3453_; uint8_t v_isSharedCheck_3458_; 
v_isSharedCheck_3458_ = !lean_is_exclusive(v___x_3447_);
if (v_isSharedCheck_3458_ == 0)
{
lean_object* v_unused_3459_; 
v_unused_3459_ = lean_ctor_get(v___x_3447_, 0);
lean_dec(v_unused_3459_);
v___x_3452_ = v___x_3447_;
v_isShared_3453_ = v_isSharedCheck_3458_;
goto v_resetjp_3451_;
}
else
{
lean_dec(v___x_3447_);
v___x_3452_ = lean_box(0);
v_isShared_3453_ = v_isSharedCheck_3458_;
goto v_resetjp_3451_;
}
v_resetjp_3451_:
{
lean_object* v___x_3454_; lean_object* v___x_3456_; 
v___x_3454_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_3448_);
lean_inc_ref(v___x_3454_);
if (v_isShared_3453_ == 0)
{
lean_ctor_set(v___x_3452_, 0, v___x_3454_);
v___x_3456_ = v___x_3452_;
goto v_reusejp_3455_;
}
else
{
lean_object* v_reuseFailAlloc_3457_; 
v_reuseFailAlloc_3457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3457_, 0, v___x_3454_);
v___x_3456_ = v_reuseFailAlloc_3457_;
goto v_reusejp_3455_;
}
v_reusejp_3455_:
{
v___y_3439_ = v___x_3456_;
v_a_3440_ = v___x_3454_;
goto v___jp_3438_;
}
}
}
else
{
v___y_3439_ = v___x_3447_;
v_a_3440_ = v_a_3448_;
goto v___jp_3438_;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3447_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3447_);
lean_dec_ref(v___x_3447_);
return _res;
}
}
else
{
lean_dec_ref(v_a_3398_);
v___y_3439_ = v___x_3443_;
v_a_3440_ = v_a_3444_;
goto v___jp_3438_;
}
}
else
{
lean_dec_ref(v_a_3398_);
v___y_3439_ = v___x_3443_;
v_a_3440_ = v_a_3444_;
goto v___jp_3438_;
}
}
else
{
lean_dec_ref(v_a_3398_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3443_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3443_);
lean_dec_ref(v___x_3443_);
return _res;
}
}
else
{
lean_dec_ref(v_a_3398_);
v___y_3421_ = v___x_3434_;
v_a_3422_ = v_a_3435_;
goto v___jp_3420_;
}
v___jp_3438_:
{
if (v_contextDependent_3437_ == 0)
{
v___y_3421_ = v___y_3439_;
v_a_3422_ = v_a_3440_;
goto v___jp_3420_;
}
else
{
if (lean_ptr_tag(v_a_3440_) == 0)
{
uint8_t v_contextDependent_3441_; 
v_contextDependent_3441_ = lean_ctor_get_uint8(v_a_3440_, 1);
v___y_3426_ = v___y_3439_;
v___y_3427_ = v_a_3440_;
v___y_3428_ = v_contextDependent_3441_;
goto v___jp_3425_;
}
else
{
uint8_t v_contextDependent_3442_; 
v_contextDependent_3442_ = lean_ctor_get_uint8(v_a_3440_, sizeof(void*)*2 + 1);
v___y_3426_ = v___y_3439_;
v___y_3427_ = v_a_3440_;
v___y_3428_ = v_contextDependent_3442_;
goto v___jp_3425_;
}
}
}
}
else
{
lean_dec_ref(v_a_3398_);
v___y_3421_ = v___x_3434_;
v_a_3422_ = v_a_3435_;
goto v___jp_3420_;
}
}
else
{
lean_dec_ref(v_a_3398_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3434_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3434_);
lean_dec_ref(v___x_3434_);
return _res;
}
}
else
{
lean_dec_ref(v_a_3398_);
struct lean_results_1 _res = {v___y_3416_, v___y_3417_};
return _res;
}
v___jp_3420_:
{
if (v_contextDependent_3419_ == 0)
{
lean_dec_ref(v_a_3422_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3421_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3421_);
lean_dec_ref(v___y_3421_);
return _res;
}
else
{
if (lean_ptr_tag(v_a_3422_) == 0)
{
uint8_t v_contextDependent_3423_; 
v_contextDependent_3423_ = lean_ctor_get_uint8(v_a_3422_, 1);
v___y_3410_ = v___y_3421_;
v___y_3411_ = v_a_3422_;
v___y_3412_ = v_contextDependent_3423_;
goto v___jp_3409_;
}
else
{
uint8_t v_contextDependent_3424_; 
v_contextDependent_3424_ = lean_ctor_get_uint8(v_a_3422_, sizeof(void*)*2 + 1);
v___y_3410_ = v___y_3421_;
v___y_3411_ = v_a_3422_;
v___y_3412_ = v_contextDependent_3424_;
goto v___jp_3409_;
}
}
}
v___jp_3425_:
{
if (v___y_3428_ == 0)
{
lean_object* v___x_3429_; lean_object* v___x_3430_; 
lean_dec_ref(v___y_3426_);
v___x_3429_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_3427_);
lean_inc_ref(v___x_3429_);
v___x_3430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3430_, 0, v___x_3429_);
v___y_3421_ = v___x_3430_;
v_a_3422_ = v___x_3429_;
goto v___jp_3420_;
}
else
{
v___y_3421_ = v___y_3426_;
v_a_3422_ = v___y_3427_;
goto v___jp_3420_;
}
}
}
else
{
lean_dec_ref(v_a_3398_);
struct lean_results_1 _res = {v___y_3416_, v___y_3417_};
return _res;
}
}
else
{
lean_dec_ref(v_a_3398_);
struct lean_results_1 _res = {v___y_3416_, v___y_3417_};
return _res;
}
v___jp_3409_:
{
if (v___y_3412_ == 0)
{
lean_object* v___x_3413_; uint8_t v_tag_3414_; 
lean_dec_ref(v___y_3410_);
v___x_3413_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_3411_);
v_tag_3414_ = 0;
struct lean_results_1 _res = {v___x_3413_, v_tag_3414_};
return _res;
}
else
{
lean_dec_ref(v___y_3411_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3410_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3410_);
lean_dec_ref(v___y_3410_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPost___boxed(lean_object* v_simprocs_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_, lean_object* v_a_3467_, lean_object* v_a_3468_, lean_object* v_a_3469_, lean_object* v_a_3470_, lean_object* v_a_3471_, lean_object* v_a_3472_, lean_object* v_a_3473_){
_start:
{
lean_object* v_res_3474_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPost(v_simprocs_3462_, v_a_3463_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_, v_a_3468_, v_a_3469_, v_a_3470_, v_a_3471_, v_a_3472_);
v_res_3474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3474_, 0, _res.v0);
}
lean_dec(v_a_3472_);
lean_dec_ref(v_a_3471_);
lean_dec(v_a_3470_);
lean_dec_ref(v_a_3469_);
lean_dec(v_a_3468_);
lean_dec_ref(v_a_3467_);
lean_dec(v_a_3466_);
lean_dec_ref(v_a_3465_);
lean_dec(v_a_3464_);
lean_dec_ref(v_simprocs_3462_);
return v_res_3474_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_mkCbvMethods(lean_object* v_simprocs_3475_){
_start:
{
lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; 
lean_inc_ref(v_simprocs_3475_);
v___x_3476_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPre___boxed), 12, 1);
lean_closure_set(v___x_3476_, 0, v_simprocs_3475_);
v___x_3477_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvPost___boxed), 12, 1);
lean_closure_set(v___x_3477_, 0, v_simprocs_3475_);
v___x_3478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3478_, 0, v___x_3476_);
lean_ctor_set(v___x_3478_, 1, v___x_3477_);
return v___x_3478_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___redArg(lean_object* v_x_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_){
_start:
{
lean_object* v_config_3487_; lean_object* v_sharedExprs_3488_; uint8_t v_verbose_3489_; uint8_t v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; 
v_config_3487_ = lean_ctor_get(v___y_3480_, 1);
v_sharedExprs_3488_ = lean_ctor_get(v___y_3480_, 0);
v_verbose_3489_ = lean_ctor_get_uint8(v_config_3487_, 0);
v___x_3490_ = 0;
v___x_3491_ = lean_alloc_ctor(0, 0, 3);
lean_ctor_set_uint8(v___x_3491_, 0, v_verbose_3489_);
lean_ctor_set_uint8(v___x_3491_, 1, v___x_3490_);
lean_ctor_set_uint8(v___x_3491_, 2, v___x_3490_);
lean_inc_ref(v_sharedExprs_3488_);
v___x_3492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3492_, 0, v_sharedExprs_3488_);
lean_ctor_set(v___x_3492_, 1, v___x_3491_);
lean_inc(v___y_3485_);
lean_inc_ref(v___y_3484_);
lean_inc(v___y_3483_);
lean_inc_ref(v___y_3482_);
lean_inc(v___y_3481_);
v___x_3493_ = lean_apply_7(v_x_3479_, v___x_3492_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3493_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3493_);
lean_dec_ref(v___x_3493_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___redArg___boxed(lean_object* v_x_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_){
_start:
{
lean_object* v_res_3502_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___redArg(v_x_3494_, v___y_3495_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_);
v_res_3502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3502_, 0, _res.v0);
}
lean_dec(v___y_3500_);
lean_dec_ref(v___y_3499_);
lean_dec(v___y_3498_);
lean_dec_ref(v___y_3497_);
lean_dec(v___y_3496_);
lean_dec_ref(v___y_3495_);
return v_res_3502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0(lean_object* v_00_u03b1_3503_, lean_object* v_x_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_){
_start:
{
return l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___redArg(v_x_3504_, v___y_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_, v___y_3510_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___boxed(lean_object* v_00_u03b1_3514_, lean_object* v_x_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_){
_start:
{
lean_object* v_res_3523_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0(v_00_u03b1_3514_, v_x_3515_, v___y_3516_, v___y_3517_, v___y_3518_, v___y_3519_, v___y_3520_, v___y_3521_);
v_res_3523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3523_, 0, _res.v0);
}
lean_dec(v___y_3521_);
lean_dec_ref(v___y_3520_);
lean_dec(v___y_3519_);
lean_dec_ref(v___y_3518_);
lean_dec(v___y_3517_);
lean_dec_ref(v___y_3516_);
return v_res_3523_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore___lam__0(lean_object* v_e_3524_, lean_object* v_config_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_){
_start:
{
lean_object* v___y_3533_; uint8_t v___y_3534_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_getCbvSimprocs___redArg(v___y_3531_);
v___y_3533_ = _res.v0;
v___y_3534_ = _res.v1;
}
if (v___y_3534_ == 0)
{
lean_object* v_methods_3535_; lean_object* v___x_3536_; 
v_methods_3535_ = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_mkCbvMethods(v___y_3533_);
v___x_3536_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_3536_, 0, v_e_3524_);
return l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_3536_, v_methods_3535_, v_config_3525_, v___y_3526_, v___y_3527_, v___y_3528_, v___y_3529_, v___y_3530_, v___y_3531_);
}
else
{
uint8_t v_tag_3539_; 
lean_dec_ref(v_config_3525_);
lean_dec_ref(v_e_3524_);
v_tag_3539_ = 1;
struct lean_results_1 _res = {v___y_3533_, v_tag_3539_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore___lam__0___boxed(lean_object* v_e_3540_, lean_object* v_config_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_){
_start:
{
lean_object* v_res_3549_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore___lam__0(v_e_3540_, v_config_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_);
v_res_3549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3549_, 0, _res.v0);
}
lean_dec(v___y_3547_);
lean_dec_ref(v___y_3546_);
lean_dec(v___y_3545_);
lean_dec_ref(v___y_3544_);
lean_dec(v___y_3543_);
lean_dec_ref(v___y_3542_);
return v_res_3549_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore(lean_object* v_e_3550_, lean_object* v_config_3551_, lean_object* v_a_3552_, lean_object* v_a_3553_, lean_object* v_a_3554_, lean_object* v_a_3555_, lean_object* v_a_3556_, lean_object* v_a_3557_){
_start:
{
lean_object* v___f_3559_; 
v___f_3559_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore___lam__0___boxed), 9, 2);
lean_closure_set(v___f_3559_, 0, v_e_3550_);
lean_closure_set(v___f_3559_, 1, v_config_3551_);
return l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___redArg(v___f_3559_, v_a_3552_, v_a_3553_, v_a_3554_, v_a_3555_, v_a_3556_, v_a_3557_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore___boxed(lean_object* v_e_3562_, lean_object* v_config_3563_, lean_object* v_a_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_){
_start:
{
lean_object* v_res_3571_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore(v_e_3562_, v_config_3563_, v_a_3564_, v_a_3565_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_);
v_res_3571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3571_, 0, _res.v0);
}
lean_dec(v_a_3569_);
lean_dec_ref(v_a_3568_);
lean_dec(v_a_3567_);
lean_dec_ref(v_a_3566_);
lean_dec(v_a_3565_);
lean_dec_ref(v_a_3564_);
return v_res_3571_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0___redArg(lean_object* v___y_3572_){
_start:
{
lean_object* v___x_3574_; lean_object* v_traceState_3575_; lean_object* v_traces_3576_; lean_object* v___x_3577_; lean_object* v_traceState_3578_; lean_object* v_env_3579_; lean_object* v_nextMacroScope_3580_; lean_object* v_ngen_3581_; lean_object* v_auxDeclNGen_3582_; lean_object* v_cache_3583_; lean_object* v_recordedDeps_3584_; lean_object* v_messages_3585_; lean_object* v_infoState_3586_; lean_object* v_snapshotTasks_3587_; lean_object* v___x_3589_; uint8_t v_isShared_3590_; uint8_t v_isSharedCheck_3608_; 
v___x_3574_ = lean_st_ref_get(v___y_3572_);
v_traceState_3575_ = lean_ctor_get(v___x_3574_, 4);
lean_inc_ref(v_traceState_3575_);
lean_dec(v___x_3574_);
v_traces_3576_ = lean_ctor_get(v_traceState_3575_, 0);
lean_inc_ref(v_traces_3576_);
lean_dec_ref(v_traceState_3575_);
v___x_3577_ = lean_st_ref_take(v___y_3572_);
v_traceState_3578_ = lean_ctor_get(v___x_3577_, 4);
v_env_3579_ = lean_ctor_get(v___x_3577_, 0);
v_nextMacroScope_3580_ = lean_ctor_get(v___x_3577_, 1);
v_ngen_3581_ = lean_ctor_get(v___x_3577_, 2);
v_auxDeclNGen_3582_ = lean_ctor_get(v___x_3577_, 3);
v_cache_3583_ = lean_ctor_get(v___x_3577_, 5);
v_recordedDeps_3584_ = lean_ctor_get(v___x_3577_, 6);
v_messages_3585_ = lean_ctor_get(v___x_3577_, 7);
v_infoState_3586_ = lean_ctor_get(v___x_3577_, 8);
v_snapshotTasks_3587_ = lean_ctor_get(v___x_3577_, 9);
v_isSharedCheck_3608_ = !lean_is_exclusive(v___x_3577_);
if (v_isSharedCheck_3608_ == 0)
{
v___x_3589_ = v___x_3577_;
v_isShared_3590_ = v_isSharedCheck_3608_;
goto v_resetjp_3588_;
}
else
{
lean_inc(v_snapshotTasks_3587_);
lean_inc(v_infoState_3586_);
lean_inc(v_messages_3585_);
lean_inc(v_recordedDeps_3584_);
lean_inc(v_cache_3583_);
lean_inc(v_traceState_3578_);
lean_inc(v_auxDeclNGen_3582_);
lean_inc(v_ngen_3581_);
lean_inc(v_nextMacroScope_3580_);
lean_inc(v_env_3579_);
lean_dec(v___x_3577_);
v___x_3589_ = lean_box(0);
v_isShared_3590_ = v_isSharedCheck_3608_;
goto v_resetjp_3588_;
}
v_resetjp_3588_:
{
uint64_t v_tid_3591_; lean_object* v___x_3593_; uint8_t v_isShared_3594_; uint8_t v_isSharedCheck_3606_; 
v_tid_3591_ = lean_ctor_get_uint64(v_traceState_3578_, sizeof(void*)*1);
v_isSharedCheck_3606_ = !lean_is_exclusive(v_traceState_3578_);
if (v_isSharedCheck_3606_ == 0)
{
lean_object* v_unused_3607_; 
v_unused_3607_ = lean_ctor_get(v_traceState_3578_, 0);
lean_dec(v_unused_3607_);
v___x_3593_ = v_traceState_3578_;
v_isShared_3594_ = v_isSharedCheck_3606_;
goto v_resetjp_3592_;
}
else
{
lean_dec(v_traceState_3578_);
v___x_3593_ = lean_box(0);
v_isShared_3594_ = v_isSharedCheck_3606_;
goto v_resetjp_3592_;
}
v_resetjp_3592_:
{
lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3599_; 
v___x_3595_ = lean_unsigned_to_nat(32u);
v___x_3596_ = lean_mk_empty_array_with_capacity(v___x_3595_);
lean_dec_ref(v___x_3596_);
v___x_3597_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1);
if (v_isShared_3594_ == 0)
{
lean_ctor_set(v___x_3593_, 0, v___x_3597_);
v___x_3599_ = v___x_3593_;
goto v_reusejp_3598_;
}
else
{
lean_object* v_reuseFailAlloc_3605_; 
v_reuseFailAlloc_3605_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3605_, 0, v___x_3597_);
lean_ctor_set_uint64(v_reuseFailAlloc_3605_, sizeof(void*)*1, v_tid_3591_);
v___x_3599_ = v_reuseFailAlloc_3605_;
goto v_reusejp_3598_;
}
v_reusejp_3598_:
{
lean_object* v___x_3601_; 
if (v_isShared_3590_ == 0)
{
lean_ctor_set(v___x_3589_, 4, v___x_3599_);
v___x_3601_ = v___x_3589_;
goto v_reusejp_3600_;
}
else
{
lean_object* v_reuseFailAlloc_3604_; 
v_reuseFailAlloc_3604_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3604_, 0, v_env_3579_);
lean_ctor_set(v_reuseFailAlloc_3604_, 1, v_nextMacroScope_3580_);
lean_ctor_set(v_reuseFailAlloc_3604_, 2, v_ngen_3581_);
lean_ctor_set(v_reuseFailAlloc_3604_, 3, v_auxDeclNGen_3582_);
lean_ctor_set(v_reuseFailAlloc_3604_, 4, v___x_3599_);
lean_ctor_set(v_reuseFailAlloc_3604_, 5, v_cache_3583_);
lean_ctor_set(v_reuseFailAlloc_3604_, 6, v_recordedDeps_3584_);
lean_ctor_set(v_reuseFailAlloc_3604_, 7, v_messages_3585_);
lean_ctor_set(v_reuseFailAlloc_3604_, 8, v_infoState_3586_);
lean_ctor_set(v_reuseFailAlloc_3604_, 9, v_snapshotTasks_3587_);
v___x_3601_ = v_reuseFailAlloc_3604_;
goto v_reusejp_3600_;
}
v_reusejp_3600_:
{
lean_object* v___x_3602_; uint8_t v_tag_3603_; 
v___x_3602_ = lean_st_ref_put(v___y_3572_, v___x_3601_);
v_tag_3603_ = 0;
struct lean_results_1 _res = {v_traces_3576_, v_tag_3603_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0___redArg___boxed(lean_object* v___y_3609_, lean_object* v___y_3610_){
_start:
{
lean_object* v_res_3611_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0___redArg(v___y_3609_);
v_res_3611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3611_, 0, _res.v0);
}
lean_dec(v___y_3609_);
return v_res_3611_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0(lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0___redArg(v___y_3615_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0___boxed(lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_){
_start:
{
lean_object* v_res_3624_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0(v___y_3619_, v___y_3620_, v___y_3621_, v___y_3622_);
v_res_3624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3624_, 0, _res.v0);
}
lean_dec(v___y_3622_);
lean_dec_ref(v___y_3621_);
lean_dec(v___y_3620_);
lean_dec_ref(v___y_3619_);
return v_res_3624_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__0(lean_object* v_a_3625_, lean_object* v___x_3626_, lean_object* v___x_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_){
_start:
{
lean_object* v___y_3635_; uint8_t v___y_3636_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_a_3625_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_);
v___y_3635_ = _res.v0;
v___y_3636_ = _res.v1;
}
if (v___y_3636_ == 0)
{
lean_object* v___x_3637_; 
v___x_3637_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_3637_, 0, v___y_3635_);
return l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_3637_, v___x_3626_, v___x_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_);
}
else
{
uint8_t v_tag_3640_; 
lean_dec_ref(v___x_3627_);
lean_dec_ref(v___x_3626_);
v_tag_3640_ = 1;
struct lean_results_1 _res = {v___y_3635_, v_tag_3640_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__0___boxed(lean_object* v_a_3641_, lean_object* v___x_3642_, lean_object* v___x_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_){
_start:
{
lean_object* v_res_3651_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__0(v_a_3641_, v___x_3642_, v___x_3643_, v___y_3644_, v___y_3645_, v___y_3646_, v___y_3647_, v___y_3648_, v___y_3649_);
v_res_3651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3651_, 0, _res.v0);
}
lean_dec(v___y_3649_);
lean_dec_ref(v___y_3648_);
lean_dec(v___y_3647_);
lean_dec_ref(v___y_3646_);
lean_dec(v___y_3645_);
lean_dec_ref(v___y_3644_);
return v_res_3651_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__1(void){
_start:
{
lean_object* v___x_3653_; lean_object* v___x_3654_; 
v___x_3653_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__0));
v___x_3654_ = l_Lean_stringToMessageData(v___x_3653_);
return v___x_3654_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__3(void){
_start:
{
lean_object* v___x_3656_; lean_object* v___x_3657_; 
v___x_3656_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__2));
v___x_3657_ = l_Lean_stringToMessageData(v___x_3656_);
return v___x_3657_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__5(void){
_start:
{
lean_object* v___x_3659_; lean_object* v___x_3660_; 
v___x_3659_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__4));
v___x_3660_ = l_Lean_stringToMessageData(v___x_3659_);
return v___x_3660_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1(lean_object* v_e_3661_, lean_object* v_x_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_){
_start:
{
if (lean_ptr_tag(v_x_3662_) == 0)
{
lean_object* v_a_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; uint8_t v_tag_3672_; 
lean_dec_ref(v_e_3661_);
v_a_3668_ = lean_ctor_get(v_x_3662_, 0);
lean_inc(v_a_3668_);
lean_dec_ref_known(v_x_3662_, 1);
v___x_3669_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__1);
v___x_3670_ = l_Lean_Exception_toMessageData(v_a_3668_);
lean_dec(v_a_3668_);
v___x_3671_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3671_, 0, v___x_3669_);
lean_ctor_set(v___x_3671_, 1, v___x_3670_);
v_tag_3672_ = 0;
struct lean_results_1 _res = {v___x_3671_, v_tag_3672_};
return _res;
}
else
{
lean_object* v_a_3673_; 
v_a_3673_ = lean_ctor_get(v_x_3662_, 0);
lean_inc(v_a_3673_);
lean_dec_ref_known(v_x_3662_, 1);
if (lean_obj_tag(v_a_3673_) == 0)
{
lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; uint8_t v_tag_3677_; 
lean_dec_ref_known(v_a_3673_, 0);
v___x_3674_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__3, &l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__3_once, _init_l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__3);
v___x_3675_ = l_Lean_indentExpr(v_e_3661_);
v___x_3676_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3676_, 0, v___x_3674_);
lean_ctor_set(v___x_3676_, 1, v___x_3675_);
v_tag_3677_ = 0;
struct lean_results_1 _res = {v___x_3676_, v_tag_3677_};
return _res;
}
else
{
lean_object* v_e_x27_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; uint8_t v_tag_3686_; 
v_e_x27_3678_ = lean_ctor_get(v_a_3673_, 0);
lean_inc_ref(v_e_x27_3678_);
lean_dec_ref_known(v_a_3673_, 2);
v___x_3679_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__5, &l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__5_once, _init_l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___closed__5);
v___x_3680_ = l_Lean_indentExpr(v_e_3661_);
v___x_3681_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3681_, 0, v___x_3679_);
lean_ctor_set(v___x_3681_, 1, v___x_3680_);
v___x_3682_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_3683_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3683_, 0, v___x_3681_);
lean_ctor_set(v___x_3683_, 1, v___x_3682_);
v___x_3684_ = l_Lean_indentExpr(v_e_x27_3678_);
v___x_3685_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3685_, 0, v___x_3683_);
lean_ctor_set(v___x_3685_, 1, v___x_3684_);
v_tag_3686_ = 0;
struct lean_results_1 _res = {v___x_3685_, v_tag_3686_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___boxed(lean_object* v_e_3687_, lean_object* v_x_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_){
_start:
{
lean_object* v_res_3694_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1(v_e_3687_, v_x_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_);
v_res_3694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3694_, 0, _res.v0);
}
lean_dec(v___y_3692_);
lean_dec_ref(v___y_3691_);
lean_dec(v___y_3690_);
lean_dec_ref(v___y_3689_);
return v_res_3694_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___redArg(lean_object* v_x_3695_){
_start:
{
if (lean_ptr_tag(v_x_3695_) == 0)
{
lean_object* v_a_3697_; uint8_t v_tag_3698_; 
v_a_3697_ = lean_ctor_get(v_x_3695_, 0);
v_tag_3698_ = 1;
lean_inc(v_a_3697_);
struct lean_results_1 _res = {v_a_3697_, v_tag_3698_};
return _res;
}
else
{
lean_object* v_a_3699_; uint8_t v_tag_3700_; 
v_a_3699_ = lean_ctor_get(v_x_3695_, 0);
v_tag_3700_ = 0;
lean_inc(v_a_3699_);
struct lean_results_1 _res = {v_a_3699_, v_tag_3700_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___redArg___boxed(lean_object* v_x_3701_, lean_object* v___y_3702_){
_start:
{
lean_object* v_res_3703_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___redArg(v_x_3701_);
v_res_3703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3703_, 0, _res.v0);
}
lean_dec_ref(v_x_3701_);
return v_res_3703_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__1(lean_object* v_oldTraces_3704_, lean_object* v_data_3705_, lean_object* v_ref_3706_, lean_object* v_msg_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_){
_start:
{
lean_object* v_toCold_3713_; lean_object* v_currRecDepth_3714_; lean_object* v_ref_3715_; uint16_t v_optionFlags_3716_; uint8_t v_suppressElabErrors_3717_; uint8_t v_checkDeprecated_3718_; uint8_t v_isRecordingDeps_3719_; lean_object* v_ref_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; lean_object* v_traceState_3723_; lean_object* v_traces_3724_; lean_object* v___x_3725_; size_t v_sz_3726_; size_t v___x_3727_; lean_object* v___x_3728_; lean_object* v_msg_3729_; lean_object* v___y_3730_; uint8_t v___y_3731_; lean_object* v___x_3732_; lean_object* v_traceState_3733_; lean_object* v_env_3734_; lean_object* v_nextMacroScope_3735_; lean_object* v_ngen_3736_; lean_object* v_auxDeclNGen_3737_; lean_object* v_cache_3738_; lean_object* v_recordedDeps_3739_; lean_object* v_messages_3740_; lean_object* v_infoState_3741_; lean_object* v_snapshotTasks_3742_; lean_object* v___x_3744_; uint8_t v_isShared_3745_; uint8_t v_isSharedCheck_3763_; 
v_toCold_3713_ = lean_ctor_get(v___y_3710_, 0);
v_currRecDepth_3714_ = lean_ctor_get(v___y_3710_, 1);
v_ref_3715_ = lean_ctor_get(v___y_3710_, 2);
v_optionFlags_3716_ = lean_ctor_get_uint16(v___y_3710_, sizeof(void*)*3);
v_suppressElabErrors_3717_ = lean_ctor_get_uint8(v___y_3710_, sizeof(void*)*3 + 2);
v_checkDeprecated_3718_ = lean_ctor_get_uint8(v___y_3710_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3719_ = lean_ctor_get_uint8(v___y_3710_, sizeof(void*)*3 + 4);
v_ref_3720_ = l_Lean_replaceRef(v_ref_3706_, v_ref_3715_);
lean_inc(v_currRecDepth_3714_);
lean_inc_ref(v_toCold_3713_);
v___x_3721_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3721_, 0, v_toCold_3713_);
lean_ctor_set(v___x_3721_, 1, v_currRecDepth_3714_);
lean_ctor_set(v___x_3721_, 2, v_ref_3720_);
lean_ctor_set_uint16(v___x_3721_, sizeof(void*)*3, v_optionFlags_3716_);
lean_ctor_set_uint8(v___x_3721_, sizeof(void*)*3 + 2, v_suppressElabErrors_3717_);
lean_ctor_set_uint8(v___x_3721_, sizeof(void*)*3 + 3, v_checkDeprecated_3718_);
lean_ctor_set_uint8(v___x_3721_, sizeof(void*)*3 + 4, v_isRecordingDeps_3719_);
v___x_3722_ = lean_st_ref_get(v___y_3711_);
v_traceState_3723_ = lean_ctor_get(v___x_3722_, 4);
lean_inc_ref(v_traceState_3723_);
lean_dec(v___x_3722_);
v_traces_3724_ = lean_ctor_get(v_traceState_3723_, 0);
lean_inc_ref(v_traces_3724_);
lean_dec_ref(v_traceState_3723_);
v___x_3725_ = l_Lean_PersistentArray_toArray___redArg(v_traces_3724_);
lean_dec_ref(v_traces_3724_);
v_sz_3726_ = lean_array_size(v___x_3725_);
v___x_3727_ = ((size_t)0ULL);
v___x_3728_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2_spec__3(v_sz_3726_, v___x_3727_, v___x_3725_);
v_msg_3729_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_3729_, 0, v_data_3705_);
lean_ctor_set(v_msg_3729_, 1, v_msg_3707_);
lean_ctor_set(v_msg_3729_, 2, v___x_3728_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0(v_msg_3729_, v___y_3708_, v___y_3709_, v___x_3721_, v___y_3711_);
v___y_3730_ = _res.v0;
v___y_3731_ = _res.v1;
}
lean_dec_ref_known(v___x_3721_, 3);
v___x_3732_ = lean_st_ref_take(v___y_3711_);
v_traceState_3733_ = lean_ctor_get(v___x_3732_, 4);
v_env_3734_ = lean_ctor_get(v___x_3732_, 0);
v_nextMacroScope_3735_ = lean_ctor_get(v___x_3732_, 1);
v_ngen_3736_ = lean_ctor_get(v___x_3732_, 2);
v_auxDeclNGen_3737_ = lean_ctor_get(v___x_3732_, 3);
v_cache_3738_ = lean_ctor_get(v___x_3732_, 5);
v_recordedDeps_3739_ = lean_ctor_get(v___x_3732_, 6);
v_messages_3740_ = lean_ctor_get(v___x_3732_, 7);
v_infoState_3741_ = lean_ctor_get(v___x_3732_, 8);
v_snapshotTasks_3742_ = lean_ctor_get(v___x_3732_, 9);
v_isSharedCheck_3763_ = !lean_is_exclusive(v___x_3732_);
if (v_isSharedCheck_3763_ == 0)
{
v___x_3744_ = v___x_3732_;
v_isShared_3745_ = v_isSharedCheck_3763_;
goto v_resetjp_3743_;
}
else
{
lean_inc(v_snapshotTasks_3742_);
lean_inc(v_infoState_3741_);
lean_inc(v_messages_3740_);
lean_inc(v_recordedDeps_3739_);
lean_inc(v_cache_3738_);
lean_inc(v_traceState_3733_);
lean_inc(v_auxDeclNGen_3737_);
lean_inc(v_ngen_3736_);
lean_inc(v_nextMacroScope_3735_);
lean_inc(v_env_3734_);
lean_dec(v___x_3732_);
v___x_3744_ = lean_box(0);
v_isShared_3745_ = v_isSharedCheck_3763_;
goto v_resetjp_3743_;
}
v_resetjp_3743_:
{
uint64_t v_tid_3746_; lean_object* v___x_3748_; uint8_t v_isShared_3749_; uint8_t v_isSharedCheck_3761_; 
v_tid_3746_ = lean_ctor_get_uint64(v_traceState_3733_, sizeof(void*)*1);
v_isSharedCheck_3761_ = !lean_is_exclusive(v_traceState_3733_);
if (v_isSharedCheck_3761_ == 0)
{
lean_object* v_unused_3762_; 
v_unused_3762_ = lean_ctor_get(v_traceState_3733_, 0);
lean_dec(v_unused_3762_);
v___x_3748_ = v_traceState_3733_;
v_isShared_3749_ = v_isSharedCheck_3761_;
goto v_resetjp_3747_;
}
else
{
lean_dec(v_traceState_3733_);
v___x_3748_ = lean_box(0);
v_isShared_3749_ = v_isSharedCheck_3761_;
goto v_resetjp_3747_;
}
v_resetjp_3747_:
{
lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3754_; 
v___x_3750_ = lean_box(0);
v___x_3751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3751_, 0, v_ref_3706_);
lean_ctor_set(v___x_3751_, 1, v___y_3730_);
v___x_3752_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_3704_, v___x_3751_);
if (v_isShared_3749_ == 0)
{
lean_ctor_set(v___x_3748_, 0, v___x_3752_);
v___x_3754_ = v___x_3748_;
goto v_reusejp_3753_;
}
else
{
lean_object* v_reuseFailAlloc_3760_; 
v_reuseFailAlloc_3760_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3760_, 0, v___x_3752_);
lean_ctor_set_uint64(v_reuseFailAlloc_3760_, sizeof(void*)*1, v_tid_3746_);
v___x_3754_ = v_reuseFailAlloc_3760_;
goto v_reusejp_3753_;
}
v_reusejp_3753_:
{
lean_object* v___x_3756_; 
if (v_isShared_3745_ == 0)
{
lean_ctor_set(v___x_3744_, 4, v___x_3754_);
v___x_3756_ = v___x_3744_;
goto v_reusejp_3755_;
}
else
{
lean_object* v_reuseFailAlloc_3759_; 
v_reuseFailAlloc_3759_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3759_, 0, v_env_3734_);
lean_ctor_set(v_reuseFailAlloc_3759_, 1, v_nextMacroScope_3735_);
lean_ctor_set(v_reuseFailAlloc_3759_, 2, v_ngen_3736_);
lean_ctor_set(v_reuseFailAlloc_3759_, 3, v_auxDeclNGen_3737_);
lean_ctor_set(v_reuseFailAlloc_3759_, 4, v___x_3754_);
lean_ctor_set(v_reuseFailAlloc_3759_, 5, v_cache_3738_);
lean_ctor_set(v_reuseFailAlloc_3759_, 6, v_recordedDeps_3739_);
lean_ctor_set(v_reuseFailAlloc_3759_, 7, v_messages_3740_);
lean_ctor_set(v_reuseFailAlloc_3759_, 8, v_infoState_3741_);
lean_ctor_set(v_reuseFailAlloc_3759_, 9, v_snapshotTasks_3742_);
v___x_3756_ = v_reuseFailAlloc_3759_;
goto v_reusejp_3755_;
}
v_reusejp_3755_:
{
lean_object* v___x_3757_; uint8_t v_tag_3758_; 
v___x_3757_ = lean_st_ref_put(v___y_3711_, v___x_3756_);
v_tag_3758_ = 0;
struct lean_results_1 _res = {v___x_3750_, v_tag_3758_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__1___boxed(lean_object* v_oldTraces_3764_, lean_object* v_data_3765_, lean_object* v_ref_3766_, lean_object* v_msg_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_){
_start:
{
lean_object* v_res_3773_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__1(v_oldTraces_3764_, v_data_3765_, v_ref_3766_, v_msg_3767_, v___y_3768_, v___y_3769_, v___y_3770_, v___y_3771_);
v_res_3773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3773_, 0, _res.v0);
}
lean_dec(v___y_3771_);
lean_dec_ref(v___y_3770_);
lean_dec(v___y_3769_);
lean_dec_ref(v___y_3768_);
return v_res_3773_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1(lean_object* v_cls_3774_, uint8_t v_collapsed_3775_, lean_object* v_tag_3776_, lean_object* v_opts_3777_, uint8_t v_clsEnabled_3778_, lean_object* v_oldTraces_3779_, lean_object* v_msg_3780_, lean_object* v_resStartStop_3781_, lean_object* v___y_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_){
_start:
{
lean_object* v_fst_3787_; lean_object* v_snd_3788_; lean_object* v___y_3790_; lean_object* v___y_3791_; lean_object* v_data_3792_; lean_object* v_fst_3798_; lean_object* v_snd_3799_; lean_object* v___x_3800_; uint8_t v___x_3801_; lean_object* v___y_3803_; lean_object* v_a_3804_; uint8_t v___y_3819_; double v___y_3852_; 
v_fst_3787_ = lean_ctor_get(v_resStartStop_3781_, 0);
lean_inc(v_fst_3787_);
v_snd_3788_ = lean_ctor_get(v_resStartStop_3781_, 1);
lean_inc(v_snd_3788_);
lean_dec_ref(v_resStartStop_3781_);
v_fst_3798_ = lean_ctor_get(v_snd_3788_, 0);
lean_inc(v_fst_3798_);
v_snd_3799_ = lean_ctor_get(v_snd_3788_, 1);
lean_inc(v_snd_3799_);
lean_dec(v_snd_3788_);
v___x_3800_ = l_Lean_trace_profiler;
v___x_3801_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_opts_3777_, v___x_3800_);
if (v___x_3801_ == 0)
{
v___y_3819_ = v___x_3801_;
goto v___jp_3818_;
}
else
{
lean_object* v___x_3857_; uint8_t v___x_3858_; 
v___x_3857_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3858_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_opts_3777_, v___x_3857_);
if (v___x_3858_ == 0)
{
lean_object* v___x_3859_; lean_object* v___x_3860_; double v___x_3861_; double v___x_3862_; double v___x_3863_; 
v___x_3859_ = l_Lean_trace_profiler_threshold;
v___x_3860_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v_opts_3777_, v___x_3859_);
v___x_3861_ = lean_float_of_nat(v___x_3860_);
lean_dec(v___x_3860_);
v___x_3862_ = lean_float_of_bits(4652007308841189376ULL);
v___x_3863_ = lean_float_div(v___x_3861_, v___x_3862_);
v___y_3852_ = v___x_3863_;
goto v___jp_3851_;
}
else
{
lean_object* v___x_3864_; lean_object* v___x_3865_; double v___x_3866_; 
v___x_3864_ = l_Lean_trace_profiler_threshold;
v___x_3865_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v_opts_3777_, v___x_3864_);
v___x_3866_ = lean_float_of_nat(v___x_3865_);
lean_dec(v___x_3865_);
v___y_3852_ = v___x_3866_;
goto v___jp_3851_;
}
}
v___jp_3789_:
{
lean_object* v___y_3793_; uint8_t v___y_3794_; 
lean_inc(v___y_3791_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__1(v_oldTraces_3779_, v_data_3792_, v___y_3791_, v___y_3790_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
v___y_3793_ = _res.v0;
v___y_3794_ = _res.v1;
}
if (v___y_3794_ == 0)
{
lean_object* v___y_3795_; uint8_t v___y_3796_; 
lean_dec(v___y_3793_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___redArg(v_fst_3787_);
v___y_3795_ = _res.v0;
v___y_3796_ = _res.v1;
}
lean_dec(v_fst_3787_);
struct lean_results_1 _res = {v___y_3795_, v___y_3796_};
return _res;
}
else
{
uint8_t v_tag_3797_; 
lean_dec(v_fst_3787_);
v_tag_3797_ = 1;
struct lean_results_1 _res = {v___y_3793_, v_tag_3797_};
return _res;
}
}
v___jp_3802_:
{
uint8_t v_result_3805_; lean_object* v___x_3806_; lean_object* v___x_3807_; double v___x_3808_; lean_object* v_data_3809_; 
v_result_3805_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__4(v_fst_3787_);
v___x_3806_ = lean_box(v_result_3805_);
v___x_3807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3807_, 0, v___x_3806_);
v___x_3808_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_3776_);
lean_inc_ref(v___x_3807_);
lean_inc(v_cls_3774_);
v_data_3809_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3809_, 0, v_cls_3774_);
lean_ctor_set(v_data_3809_, 1, v___x_3807_);
lean_ctor_set(v_data_3809_, 2, v_tag_3776_);
lean_ctor_set_float(v_data_3809_, sizeof(void*)*3, v___x_3808_);
lean_ctor_set_float(v_data_3809_, sizeof(void*)*3 + 8, v___x_3808_);
lean_ctor_set_uint8(v_data_3809_, sizeof(void*)*3 + 16, v_collapsed_3775_);
if (v___x_3801_ == 0)
{
lean_dec_ref_known(v___x_3807_, 1);
lean_dec(v_snd_3799_);
lean_dec(v_fst_3798_);
lean_dec_ref(v_tag_3776_);
lean_dec(v_cls_3774_);
v___y_3790_ = v_a_3804_;
v___y_3791_ = v___y_3803_;
v_data_3792_ = v_data_3809_;
goto v___jp_3789_;
}
else
{
lean_object* v_data_3810_; double v___x_3811_; double v___x_3812_; 
lean_dec_ref_known(v_data_3809_, 3);
v_data_3810_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3810_, 0, v_cls_3774_);
lean_ctor_set(v_data_3810_, 1, v___x_3807_);
lean_ctor_set(v_data_3810_, 2, v_tag_3776_);
v___x_3811_ = lean_unbox_float(v_fst_3798_);
lean_dec(v_fst_3798_);
lean_ctor_set_float(v_data_3810_, sizeof(void*)*3, v___x_3811_);
v___x_3812_ = lean_unbox_float(v_snd_3799_);
lean_dec(v_snd_3799_);
lean_ctor_set_float(v_data_3810_, sizeof(void*)*3 + 8, v___x_3812_);
lean_ctor_set_uint8(v_data_3810_, sizeof(void*)*3 + 16, v_collapsed_3775_);
v___y_3790_ = v_a_3804_;
v___y_3791_ = v___y_3803_;
v_data_3792_ = v_data_3810_;
goto v___jp_3789_;
}
}
v___jp_3813_:
{
lean_object* v_ref_3814_; lean_object* v___x_3815_; 
v_ref_3814_ = lean_ctor_get(v___y_3784_, 2);
lean_inc(v___y_3785_);
lean_inc_ref(v___y_3784_);
lean_inc(v___y_3783_);
lean_inc_ref(v___y_3782_);
lean_inc(v_fst_3787_);
v___x_3815_ = lean_apply_6(v_msg_3780_, v_fst_3787_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_, lean_box(0));
if (lean_ptr_tag(v___x_3815_) == 0)
{
lean_object* v_a_3816_; 
v_a_3816_ = lean_ctor_get(v___x_3815_, 0);
lean_inc(v_a_3816_);
lean_dec_ref_known(v___x_3815_, 1);
v___y_3803_ = v_ref_3814_;
v_a_3804_ = v_a_3816_;
goto v___jp_3802_;
}
else
{
lean_object* v___x_3817_; 
lean_dec_ref_known(v___x_3815_, 1);
v___x_3817_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1);
v___y_3803_ = v_ref_3814_;
v_a_3804_ = v___x_3817_;
goto v___jp_3802_;
}
}
v___jp_3818_:
{
if (v_clsEnabled_3778_ == 0)
{
if (v___y_3819_ == 0)
{
lean_object* v___x_3820_; lean_object* v_traceState_3821_; lean_object* v_env_3822_; lean_object* v_nextMacroScope_3823_; lean_object* v_ngen_3824_; lean_object* v_auxDeclNGen_3825_; lean_object* v_cache_3826_; lean_object* v_recordedDeps_3827_; lean_object* v_messages_3828_; lean_object* v_infoState_3829_; lean_object* v_snapshotTasks_3830_; lean_object* v___x_3832_; uint8_t v_isShared_3833_; uint8_t v_isSharedCheck_3850_; 
lean_dec(v_snd_3799_);
lean_dec(v_fst_3798_);
lean_dec_ref(v_msg_3780_);
lean_dec_ref(v_tag_3776_);
lean_dec(v_cls_3774_);
v___x_3820_ = lean_st_ref_take(v___y_3785_);
v_traceState_3821_ = lean_ctor_get(v___x_3820_, 4);
v_env_3822_ = lean_ctor_get(v___x_3820_, 0);
v_nextMacroScope_3823_ = lean_ctor_get(v___x_3820_, 1);
v_ngen_3824_ = lean_ctor_get(v___x_3820_, 2);
v_auxDeclNGen_3825_ = lean_ctor_get(v___x_3820_, 3);
v_cache_3826_ = lean_ctor_get(v___x_3820_, 5);
v_recordedDeps_3827_ = lean_ctor_get(v___x_3820_, 6);
v_messages_3828_ = lean_ctor_get(v___x_3820_, 7);
v_infoState_3829_ = lean_ctor_get(v___x_3820_, 8);
v_snapshotTasks_3830_ = lean_ctor_get(v___x_3820_, 9);
v_isSharedCheck_3850_ = !lean_is_exclusive(v___x_3820_);
if (v_isSharedCheck_3850_ == 0)
{
v___x_3832_ = v___x_3820_;
v_isShared_3833_ = v_isSharedCheck_3850_;
goto v_resetjp_3831_;
}
else
{
lean_inc(v_snapshotTasks_3830_);
lean_inc(v_infoState_3829_);
lean_inc(v_messages_3828_);
lean_inc(v_recordedDeps_3827_);
lean_inc(v_cache_3826_);
lean_inc(v_traceState_3821_);
lean_inc(v_auxDeclNGen_3825_);
lean_inc(v_ngen_3824_);
lean_inc(v_nextMacroScope_3823_);
lean_inc(v_env_3822_);
lean_dec(v___x_3820_);
v___x_3832_ = lean_box(0);
v_isShared_3833_ = v_isSharedCheck_3850_;
goto v_resetjp_3831_;
}
v_resetjp_3831_:
{
uint64_t v_tid_3834_; lean_object* v_traces_3835_; lean_object* v___x_3837_; uint8_t v_isShared_3838_; uint8_t v_isSharedCheck_3849_; 
v_tid_3834_ = lean_ctor_get_uint64(v_traceState_3821_, sizeof(void*)*1);
v_traces_3835_ = lean_ctor_get(v_traceState_3821_, 0);
v_isSharedCheck_3849_ = !lean_is_exclusive(v_traceState_3821_);
if (v_isSharedCheck_3849_ == 0)
{
v___x_3837_ = v_traceState_3821_;
v_isShared_3838_ = v_isSharedCheck_3849_;
goto v_resetjp_3836_;
}
else
{
lean_inc(v_traces_3835_);
lean_dec(v_traceState_3821_);
v___x_3837_ = lean_box(0);
v_isShared_3838_ = v_isSharedCheck_3849_;
goto v_resetjp_3836_;
}
v_resetjp_3836_:
{
lean_object* v___x_3839_; lean_object* v___x_3841_; 
v___x_3839_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_3779_, v_traces_3835_);
lean_dec_ref(v_traces_3835_);
if (v_isShared_3838_ == 0)
{
lean_ctor_set(v___x_3837_, 0, v___x_3839_);
v___x_3841_ = v___x_3837_;
goto v_reusejp_3840_;
}
else
{
lean_object* v_reuseFailAlloc_3848_; 
v_reuseFailAlloc_3848_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3848_, 0, v___x_3839_);
lean_ctor_set_uint64(v_reuseFailAlloc_3848_, sizeof(void*)*1, v_tid_3834_);
v___x_3841_ = v_reuseFailAlloc_3848_;
goto v_reusejp_3840_;
}
v_reusejp_3840_:
{
lean_object* v___x_3843_; 
if (v_isShared_3833_ == 0)
{
lean_ctor_set(v___x_3832_, 4, v___x_3841_);
v___x_3843_ = v___x_3832_;
goto v_reusejp_3842_;
}
else
{
lean_object* v_reuseFailAlloc_3847_; 
v_reuseFailAlloc_3847_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3847_, 0, v_env_3822_);
lean_ctor_set(v_reuseFailAlloc_3847_, 1, v_nextMacroScope_3823_);
lean_ctor_set(v_reuseFailAlloc_3847_, 2, v_ngen_3824_);
lean_ctor_set(v_reuseFailAlloc_3847_, 3, v_auxDeclNGen_3825_);
lean_ctor_set(v_reuseFailAlloc_3847_, 4, v___x_3841_);
lean_ctor_set(v_reuseFailAlloc_3847_, 5, v_cache_3826_);
lean_ctor_set(v_reuseFailAlloc_3847_, 6, v_recordedDeps_3827_);
lean_ctor_set(v_reuseFailAlloc_3847_, 7, v_messages_3828_);
lean_ctor_set(v_reuseFailAlloc_3847_, 8, v_infoState_3829_);
lean_ctor_set(v_reuseFailAlloc_3847_, 9, v_snapshotTasks_3830_);
v___x_3843_ = v_reuseFailAlloc_3847_;
goto v_reusejp_3842_;
}
v_reusejp_3842_:
{
lean_object* v___x_3844_; lean_object* v___y_3845_; uint8_t v___y_3846_; 
v___x_3844_ = lean_st_ref_put(v___y_3785_, v___x_3843_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___redArg(v_fst_3787_);
v___y_3845_ = _res.v0;
v___y_3846_ = _res.v1;
}
lean_dec(v_fst_3787_);
struct lean_results_1 _res = {v___y_3845_, v___y_3846_};
return _res;
}
}
}
}
}
else
{
goto v___jp_3813_;
}
}
else
{
goto v___jp_3813_;
}
}
v___jp_3851_:
{
double v___x_3853_; double v___x_3854_; double v___x_3855_; uint8_t v___x_3856_; 
v___x_3853_ = lean_unbox_float(v_snd_3799_);
v___x_3854_ = lean_unbox_float(v_fst_3798_);
v___x_3855_ = lean_float_sub(v___x_3853_, v___x_3854_);
v___x_3856_ = lean_float_decLt(v___y_3852_, v___x_3855_);
v___y_3819_ = v___x_3856_;
goto v___jp_3818_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1___boxed(lean_object* v_cls_3867_, lean_object* v_collapsed_3868_, lean_object* v_tag_3869_, lean_object* v_opts_3870_, lean_object* v_clsEnabled_3871_, lean_object* v_oldTraces_3872_, lean_object* v_msg_3873_, lean_object* v_resStartStop_3874_, lean_object* v___y_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_){
_start:
{
uint8_t v_collapsed_boxed_3880_; uint8_t v_clsEnabled_boxed_3881_; lean_object* v_res_3882_; 
v_collapsed_boxed_3880_ = lean_unbox(v_collapsed_3868_);
v_clsEnabled_boxed_3881_ = lean_unbox(v_clsEnabled_3871_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1(v_cls_3867_, v_collapsed_boxed_3880_, v_tag_3869_, v_opts_3870_, v_clsEnabled_boxed_3881_, v_oldTraces_3872_, v_msg_3873_, v_resStartStop_3874_, v___y_3875_, v___y_3876_, v___y_3877_, v___y_3878_);
v_res_3882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3882_, 0, _res.v0);
}
lean_dec(v___y_3878_);
lean_dec_ref(v___y_3877_);
lean_dec(v___y_3876_);
lean_dec_ref(v___y_3875_);
lean_dec_ref(v_opts_3870_);
return v_res_3882_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1(void){
_start:
{
lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; 
v___x_3887_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0));
v___x_3888_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__4));
v___x_3889_ = l_Lean_Name_append(v___x_3888_, v___x_3887_);
return v___x_3889_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvEntry(lean_object* v_e_3890_, lean_object* v_a_3891_, lean_object* v_a_3892_, lean_object* v_a_3893_, lean_object* v_a_3894_){
_start:
{
lean_object* v_toCold_3896_; lean_object* v_options_3897_; uint8_t v_hasTrace_3898_; 
v_toCold_3896_ = lean_ctor_get(v_a_3893_, 0);
v_options_3897_ = lean_ctor_get(v_toCold_3896_, 2);
v_hasTrace_3898_ = lean_ctor_get_uint8(v_options_3897_, sizeof(void*)*1);
if (v_hasTrace_3898_ == 0)
{
lean_object* v___y_3899_; uint8_t v___y_3900_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_getCbvSimprocs___redArg(v_a_3894_);
v___y_3899_ = _res.v0;
v___y_3900_ = _res.v1;
}
if (v___y_3900_ == 0)
{
lean_object* v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___y_3907_; uint8_t v___y_3908_; 
v___x_3901_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3893_);
v___x_3902_ = l_Lean_Meta_Tactic_Cbv_cbv_maxSteps;
v___x_3903_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v___x_3901_, v___x_3902_);
lean_dec_ref(v___x_3901_);
v___x_3904_ = lean_unsigned_to_nat(2u);
v___x_3905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3905_, 0, v___x_3903_);
lean_ctor_set(v___x_3905_, 1, v___x_3904_);
v___x_3906_ = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_mkCbvMethods(v___y_3899_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v_e_3890_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_);
v___y_3907_ = _res.v0;
v___y_3908_ = _res.v1;
}
if (v___y_3908_ == 0)
{
lean_object* v___f_3909_; lean_object* v___x_3910_; 
v___f_3909_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__0___boxed), 10, 3);
lean_closure_set(v___f_3909_, 0, v___y_3907_);
lean_closure_set(v___f_3909_, 1, v___x_3906_);
lean_closure_set(v___f_3909_, 2, v___x_3905_);
v___x_3910_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___boxed), 9, 2);
lean_closure_set(v___x_3910_, 0, lean_box(0));
lean_closure_set(v___x_3910_, 1, v___f_3909_);
return l_Lean_Meta_Sym_SymM_run___redArg(v___x_3910_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_);
}
else
{
uint8_t v_tag_3913_; 
lean_dec_ref(v___x_3906_);
lean_dec_ref_known(v___x_3905_, 2);
v_tag_3913_ = 1;
struct lean_results_1 _res = {v___y_3907_, v_tag_3913_};
return _res;
}
}
else
{
uint8_t v_tag_3914_; 
lean_dec_ref(v_e_3890_);
v_tag_3914_ = 1;
struct lean_results_1 _res = {v___y_3899_, v_tag_3914_};
return _res;
}
}
else
{
lean_object* v_inheritedTraceOptions_3915_; lean_object* v___f_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; uint8_t v___x_3920_; lean_object* v___y_3922_; lean_object* v___y_3923_; lean_object* v_a_3924_; lean_object* v___y_3938_; lean_object* v___y_3939_; lean_object* v_a_3940_; lean_object* v___y_3943_; lean_object* v___y_3944_; lean_object* v_a_3945_; lean_object* v___y_3956_; lean_object* v___y_3957_; lean_object* v_a_3958_; 
v_inheritedTraceOptions_3915_ = lean_ctor_get(v_toCold_3896_, 11);
lean_inc_ref(v_e_3890_);
v___f_3916_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__1___boxed), 7, 1);
lean_closure_set(v___f_3916_, 0, v_e_3890_);
v___x_3917_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0));
v___x_3918_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__0));
v___x_3919_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1);
v___x_3920_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3915_, v_options_3897_, v___x_3919_);
if (v___x_3920_ == 0)
{
lean_object* v___x_3997_; uint8_t v___x_3998_; 
v___x_3997_ = l_Lean_trace_profiler;
v___x_3998_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_options_3897_, v___x_3997_);
if (v___x_3998_ == 0)
{
lean_object* v___y_3999_; uint8_t v___y_4000_; 
lean_dec_ref(v___f_3916_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_getCbvSimprocs___redArg(v_a_3894_);
v___y_3999_ = _res.v0;
v___y_4000_ = _res.v1;
}
if (v___y_4000_ == 0)
{
lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___y_4007_; uint8_t v___y_4008_; 
v___x_4001_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3893_);
v___x_4002_ = l_Lean_Meta_Tactic_Cbv_cbv_maxSteps;
v___x_4003_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v___x_4001_, v___x_4002_);
lean_dec_ref(v___x_4001_);
v___x_4004_ = lean_unsigned_to_nat(2u);
v___x_4005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4005_, 0, v___x_4003_);
lean_ctor_set(v___x_4005_, 1, v___x_4004_);
v___x_4006_ = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_mkCbvMethods(v___y_3999_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v_e_3890_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_);
v___y_4007_ = _res.v0;
v___y_4008_ = _res.v1;
}
if (v___y_4008_ == 0)
{
lean_object* v___f_4009_; lean_object* v___x_4010_; 
v___f_4009_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__0___boxed), 10, 3);
lean_closure_set(v___f_4009_, 0, v___y_4007_);
lean_closure_set(v___f_4009_, 1, v___x_4006_);
lean_closure_set(v___f_4009_, 2, v___x_4005_);
v___x_4010_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___boxed), 9, 2);
lean_closure_set(v___x_4010_, 0, lean_box(0));
lean_closure_set(v___x_4010_, 1, v___f_4009_);
return l_Lean_Meta_Sym_SymM_run___redArg(v___x_4010_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_);
}
else
{
uint8_t v_tag_4013_; 
lean_dec_ref(v___x_4006_);
lean_dec_ref_known(v___x_4005_, 2);
v_tag_4013_ = 1;
struct lean_results_1 _res = {v___y_4007_, v_tag_4013_};
return _res;
}
}
else
{
uint8_t v_tag_4014_; 
lean_dec_ref(v_e_3890_);
v_tag_4014_ = 1;
struct lean_results_1 _res = {v___y_3999_, v_tag_4014_};
return _res;
}
}
else
{
goto v___jp_3960_;
}
}
else
{
goto v___jp_3960_;
}
v___jp_3921_:
{
lean_object* v___x_3925_; double v___x_3926_; double v___x_3927_; double v___x_3928_; double v___x_3929_; double v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; 
v___x_3925_ = lean_io_mono_nanos_now();
v___x_3926_ = lean_float_of_nat(v___y_3923_);
lean_dec(v___y_3923_);
v___x_3927_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3928_ = lean_float_div(v___x_3926_, v___x_3927_);
v___x_3929_ = lean_float_of_nat(v___x_3925_);
lean_dec(v___x_3925_);
v___x_3930_ = lean_float_div(v___x_3929_, v___x_3927_);
v___x_3931_ = lean_box_float(v___x_3928_);
v___x_3932_ = lean_box_float(v___x_3930_);
v___x_3933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3933_, 0, v___x_3931_);
lean_ctor_set(v___x_3933_, 1, v___x_3932_);
v___x_3934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3934_, 0, v_a_3924_);
lean_ctor_set(v___x_3934_, 1, v___x_3933_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1(v___x_3917_, v_hasTrace_3898_, v___x_3918_, v_options_3897_, v___x_3920_, v___y_3922_, v___f_3916_, v___x_3934_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_);
}
v___jp_3937_:
{
lean_object* v___x_3941_; 
v___x_3941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3941_, 0, v_a_3940_);
v___y_3922_ = v___y_3938_;
v___y_3923_ = v___y_3939_;
v_a_3924_ = v___x_3941_;
goto v___jp_3921_;
}
v___jp_3942_:
{
lean_object* v___x_3946_; double v___x_3947_; double v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; 
v___x_3946_ = lean_io_get_num_heartbeats();
v___x_3947_ = lean_float_of_nat(v___y_3944_);
lean_dec(v___y_3944_);
v___x_3948_ = lean_float_of_nat(v___x_3946_);
lean_dec(v___x_3946_);
v___x_3949_ = lean_box_float(v___x_3947_);
v___x_3950_ = lean_box_float(v___x_3948_);
v___x_3951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3951_, 0, v___x_3949_);
lean_ctor_set(v___x_3951_, 1, v___x_3950_);
v___x_3952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3952_, 0, v_a_3945_);
lean_ctor_set(v___x_3952_, 1, v___x_3951_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1(v___x_3917_, v_hasTrace_3898_, v___x_3918_, v_options_3897_, v___x_3920_, v___y_3943_, v___f_3916_, v___x_3952_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_);
}
v___jp_3955_:
{
lean_object* v___x_3959_; 
v___x_3959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3959_, 0, v_a_3958_);
v___y_3943_ = v___y_3956_;
v___y_3944_ = v___y_3957_;
v_a_3945_ = v___x_3959_;
goto v___jp_3942_;
}
v___jp_3960_:
{
lean_object* v___y_3961_; uint8_t v___y_3962_; lean_object* v___x_3963_; uint8_t v___x_3964_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0___redArg(v_a_3894_);
v___y_3961_ = _res.v0;
v___y_3962_ = _res.v1;
}
v___x_3963_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3964_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_options_3897_, v___x_3963_);
if (v___x_3964_ == 0)
{
lean_object* v___x_3965_; lean_object* v___y_3966_; uint8_t v___y_3967_; 
v___x_3965_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_getCbvSimprocs___redArg(v_a_3894_);
v___y_3966_ = _res.v0;
v___y_3967_ = _res.v1;
}
if (v___y_3967_ == 0)
{
lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; lean_object* v___x_3973_; lean_object* v___y_3974_; uint8_t v___y_3975_; 
v___x_3968_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3893_);
v___x_3969_ = l_Lean_Meta_Tactic_Cbv_cbv_maxSteps;
v___x_3970_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v___x_3968_, v___x_3969_);
lean_dec_ref(v___x_3968_);
v___x_3971_ = lean_unsigned_to_nat(2u);
v___x_3972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3972_, 0, v___x_3970_);
lean_ctor_set(v___x_3972_, 1, v___x_3971_);
v___x_3973_ = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_mkCbvMethods(v___y_3966_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v_e_3890_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_);
v___y_3974_ = _res.v0;
v___y_3975_ = _res.v1;
}
if (v___y_3975_ == 0)
{
lean_object* v___f_3976_; lean_object* v___x_3977_; lean_object* v___y_3978_; uint8_t v___y_3979_; 
v___f_3976_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__0___boxed), 10, 3);
lean_closure_set(v___f_3976_, 0, v___y_3974_);
lean_closure_set(v___f_3976_, 1, v___x_3973_);
lean_closure_set(v___f_3976_, 2, v___x_3972_);
v___x_3977_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___boxed), 9, 2);
lean_closure_set(v___x_3977_, 0, lean_box(0));
lean_closure_set(v___x_3977_, 1, v___f_3976_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymM_run___redArg(v___x_3977_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_);
v___y_3978_ = _res.v0;
v___y_3979_ = _res.v1;
}
if (v___y_3979_ == 0)
{
lean_object* v___x_3980_; 
v___x_3980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3980_, 0, v___y_3978_);
v___y_3922_ = v___y_3961_;
v___y_3923_ = v___x_3965_;
v_a_3924_ = v___x_3980_;
goto v___jp_3921_;
}
else
{
v___y_3938_ = v___y_3961_;
v___y_3939_ = v___x_3965_;
v_a_3940_ = v___y_3978_;
goto v___jp_3937_;
}
}
else
{
lean_dec_ref(v___x_3973_);
lean_dec_ref_known(v___x_3972_, 2);
v___y_3938_ = v___y_3961_;
v___y_3939_ = v___x_3965_;
v_a_3940_ = v___y_3974_;
goto v___jp_3937_;
}
}
else
{
lean_dec_ref(v_e_3890_);
v___y_3938_ = v___y_3961_;
v___y_3939_ = v___x_3965_;
v_a_3940_ = v___y_3966_;
goto v___jp_3937_;
}
}
else
{
lean_object* v___x_3981_; lean_object* v___y_3982_; uint8_t v___y_3983_; 
v___x_3981_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_getCbvSimprocs___redArg(v_a_3894_);
v___y_3982_ = _res.v0;
v___y_3983_ = _res.v1;
}
if (v___y_3983_ == 0)
{
lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___y_3990_; uint8_t v___y_3991_; 
v___x_3984_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3893_);
v___x_3985_ = l_Lean_Meta_Tactic_Cbv_cbv_maxSteps;
v___x_3986_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v___x_3984_, v___x_3985_);
lean_dec_ref(v___x_3984_);
v___x_3987_ = lean_unsigned_to_nat(2u);
v___x_3988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3988_, 0, v___x_3986_);
lean_ctor_set(v___x_3988_, 1, v___x_3987_);
v___x_3989_ = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_mkCbvMethods(v___y_3982_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v_e_3890_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_);
v___y_3990_ = _res.v0;
v___y_3991_ = _res.v1;
}
if (v___y_3991_ == 0)
{
lean_object* v___f_3992_; lean_object* v___x_3993_; lean_object* v___y_3994_; uint8_t v___y_3995_; 
v___f_3992_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___lam__0___boxed), 10, 3);
lean_closure_set(v___f_3992_, 0, v___y_3990_);
lean_closure_set(v___f_3992_, 1, v___x_3989_);
lean_closure_set(v___f_3992_, 2, v___x_3988_);
v___x_3993_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___boxed), 9, 2);
lean_closure_set(v___x_3993_, 0, lean_box(0));
lean_closure_set(v___x_3993_, 1, v___f_3992_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymM_run___redArg(v___x_3993_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_);
v___y_3994_ = _res.v0;
v___y_3995_ = _res.v1;
}
if (v___y_3995_ == 0)
{
lean_object* v___x_3996_; 
v___x_3996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3996_, 0, v___y_3994_);
v___y_3943_ = v___y_3961_;
v___y_3944_ = v___x_3981_;
v_a_3945_ = v___x_3996_;
goto v___jp_3942_;
}
else
{
v___y_3956_ = v___y_3961_;
v___y_3957_ = v___x_3981_;
v_a_3958_ = v___y_3994_;
goto v___jp_3955_;
}
}
else
{
lean_dec_ref(v___x_3989_);
lean_dec_ref_known(v___x_3988_, 2);
v___y_3956_ = v___y_3961_;
v___y_3957_ = v___x_3981_;
v_a_3958_ = v___y_3990_;
goto v___jp_3955_;
}
}
else
{
lean_dec_ref(v_e_3890_);
v___y_3956_ = v___y_3961_;
v___y_3957_ = v___x_3981_;
v_a_3958_ = v___y_3982_;
goto v___jp_3955_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvEntry___boxed(lean_object* v_e_4015_, lean_object* v_a_4016_, lean_object* v_a_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_, lean_object* v_a_4020_){
_start:
{
lean_object* v_res_4021_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvEntry(v_e_4015_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_);
v_res_4021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4021_, 0, _res.v0);
}
lean_dec(v_a_4019_);
lean_dec_ref(v_a_4018_);
lean_dec(v_a_4017_);
lean_dec_ref(v_a_4016_);
return v_res_4021_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2(lean_object* v_00_u03b1_4022_, lean_object* v_x_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___redArg(v_x_4023_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___boxed(lean_object* v_00_u03b1_4031_, lean_object* v_x_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_){
_start:
{
lean_object* v_res_4038_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2(v_00_u03b1_4031_, v_x_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_);
v_res_4038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4038_, 0, _res.v0);
}
lean_dec(v___y_4036_);
lean_dec_ref(v___y_4035_);
lean_dec(v___y_4034_);
lean_dec_ref(v___y_4033_);
lean_dec_ref(v_x_4032_);
return v_res_4038_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1___redArg(lean_object* v___y_4039_){
_start:
{
lean_object* v___x_4041_; lean_object* v_traceState_4042_; lean_object* v_traces_4043_; lean_object* v___x_4044_; lean_object* v_traceState_4045_; lean_object* v_env_4046_; lean_object* v_nextMacroScope_4047_; lean_object* v_ngen_4048_; lean_object* v_auxDeclNGen_4049_; lean_object* v_cache_4050_; lean_object* v_recordedDeps_4051_; lean_object* v_messages_4052_; lean_object* v_infoState_4053_; lean_object* v_snapshotTasks_4054_; lean_object* v___x_4056_; uint8_t v_isShared_4057_; uint8_t v_isSharedCheck_4075_; 
v___x_4041_ = lean_st_ref_get(v___y_4039_);
v_traceState_4042_ = lean_ctor_get(v___x_4041_, 4);
lean_inc_ref(v_traceState_4042_);
lean_dec(v___x_4041_);
v_traces_4043_ = lean_ctor_get(v_traceState_4042_, 0);
lean_inc_ref(v_traces_4043_);
lean_dec_ref(v_traceState_4042_);
v___x_4044_ = lean_st_ref_take(v___y_4039_);
v_traceState_4045_ = lean_ctor_get(v___x_4044_, 4);
v_env_4046_ = lean_ctor_get(v___x_4044_, 0);
v_nextMacroScope_4047_ = lean_ctor_get(v___x_4044_, 1);
v_ngen_4048_ = lean_ctor_get(v___x_4044_, 2);
v_auxDeclNGen_4049_ = lean_ctor_get(v___x_4044_, 3);
v_cache_4050_ = lean_ctor_get(v___x_4044_, 5);
v_recordedDeps_4051_ = lean_ctor_get(v___x_4044_, 6);
v_messages_4052_ = lean_ctor_get(v___x_4044_, 7);
v_infoState_4053_ = lean_ctor_get(v___x_4044_, 8);
v_snapshotTasks_4054_ = lean_ctor_get(v___x_4044_, 9);
v_isSharedCheck_4075_ = !lean_is_exclusive(v___x_4044_);
if (v_isSharedCheck_4075_ == 0)
{
v___x_4056_ = v___x_4044_;
v_isShared_4057_ = v_isSharedCheck_4075_;
goto v_resetjp_4055_;
}
else
{
lean_inc(v_snapshotTasks_4054_);
lean_inc(v_infoState_4053_);
lean_inc(v_messages_4052_);
lean_inc(v_recordedDeps_4051_);
lean_inc(v_cache_4050_);
lean_inc(v_traceState_4045_);
lean_inc(v_auxDeclNGen_4049_);
lean_inc(v_ngen_4048_);
lean_inc(v_nextMacroScope_4047_);
lean_inc(v_env_4046_);
lean_dec(v___x_4044_);
v___x_4056_ = lean_box(0);
v_isShared_4057_ = v_isSharedCheck_4075_;
goto v_resetjp_4055_;
}
v_resetjp_4055_:
{
uint64_t v_tid_4058_; lean_object* v___x_4060_; uint8_t v_isShared_4061_; uint8_t v_isSharedCheck_4073_; 
v_tid_4058_ = lean_ctor_get_uint64(v_traceState_4045_, sizeof(void*)*1);
v_isSharedCheck_4073_ = !lean_is_exclusive(v_traceState_4045_);
if (v_isSharedCheck_4073_ == 0)
{
lean_object* v_unused_4074_; 
v_unused_4074_ = lean_ctor_get(v_traceState_4045_, 0);
lean_dec(v_unused_4074_);
v___x_4060_ = v_traceState_4045_;
v_isShared_4061_ = v_isSharedCheck_4073_;
goto v_resetjp_4059_;
}
else
{
lean_dec(v_traceState_4045_);
v___x_4060_ = lean_box(0);
v_isShared_4061_ = v_isSharedCheck_4073_;
goto v_resetjp_4059_;
}
v_resetjp_4059_:
{
lean_object* v___x_4062_; lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4066_; 
v___x_4062_ = lean_unsigned_to_nat(32u);
v___x_4063_ = lean_mk_empty_array_with_capacity(v___x_4062_);
lean_dec_ref(v___x_4063_);
v___x_4064_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__0___redArg___closed__1);
if (v_isShared_4061_ == 0)
{
lean_ctor_set(v___x_4060_, 0, v___x_4064_);
v___x_4066_ = v___x_4060_;
goto v_reusejp_4065_;
}
else
{
lean_object* v_reuseFailAlloc_4072_; 
v_reuseFailAlloc_4072_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4072_, 0, v___x_4064_);
lean_ctor_set_uint64(v_reuseFailAlloc_4072_, sizeof(void*)*1, v_tid_4058_);
v___x_4066_ = v_reuseFailAlloc_4072_;
goto v_reusejp_4065_;
}
v_reusejp_4065_:
{
lean_object* v___x_4068_; 
if (v_isShared_4057_ == 0)
{
lean_ctor_set(v___x_4056_, 4, v___x_4066_);
v___x_4068_ = v___x_4056_;
goto v_reusejp_4067_;
}
else
{
lean_object* v_reuseFailAlloc_4071_; 
v_reuseFailAlloc_4071_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4071_, 0, v_env_4046_);
lean_ctor_set(v_reuseFailAlloc_4071_, 1, v_nextMacroScope_4047_);
lean_ctor_set(v_reuseFailAlloc_4071_, 2, v_ngen_4048_);
lean_ctor_set(v_reuseFailAlloc_4071_, 3, v_auxDeclNGen_4049_);
lean_ctor_set(v_reuseFailAlloc_4071_, 4, v___x_4066_);
lean_ctor_set(v_reuseFailAlloc_4071_, 5, v_cache_4050_);
lean_ctor_set(v_reuseFailAlloc_4071_, 6, v_recordedDeps_4051_);
lean_ctor_set(v_reuseFailAlloc_4071_, 7, v_messages_4052_);
lean_ctor_set(v_reuseFailAlloc_4071_, 8, v_infoState_4053_);
lean_ctor_set(v_reuseFailAlloc_4071_, 9, v_snapshotTasks_4054_);
v___x_4068_ = v_reuseFailAlloc_4071_;
goto v_reusejp_4067_;
}
v_reusejp_4067_:
{
lean_object* v___x_4069_; uint8_t v_tag_4070_; 
v___x_4069_ = lean_st_ref_put(v___y_4039_, v___x_4068_);
v_tag_4070_ = 0;
struct lean_results_1 _res = {v_traces_4043_, v_tag_4070_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1___redArg___boxed(lean_object* v___y_4076_, lean_object* v___y_4077_){
_start:
{
lean_object* v_res_4078_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1___redArg(v___y_4076_);
v_res_4078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4078_, 0, _res.v0);
}
lean_dec(v___y_4076_);
return v_res_4078_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1(lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1___redArg(v___y_4084_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1___boxed(lean_object* v___y_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_){
_start:
{
lean_object* v_res_4095_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1(v___y_4088_, v___y_4089_, v___y_4090_, v___y_4091_, v___y_4092_, v___y_4093_);
v_res_4095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4095_, 0, _res.v0);
}
lean_dec(v___y_4093_);
lean_dec_ref(v___y_4092_);
lean_dec(v___y_4091_);
lean_dec_ref(v___y_4090_);
lean_dec(v___y_4089_);
lean_dec_ref(v___y_4088_);
return v_res_4095_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg___lam__0(lean_object* v_x_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_, lean_object* v___y_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_){
_start:
{
lean_object* v___x_4104_; 
lean_inc(v___y_4098_);
lean_inc_ref(v___y_4097_);
v___x_4104_ = lean_apply_7(v_x_4096_, v___y_4097_, v___y_4098_, v___y_4099_, v___y_4100_, v___y_4101_, v___y_4102_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4104_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4104_);
lean_dec_ref(v___x_4104_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg___lam__0___boxed(lean_object* v_x_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_){
_start:
{
lean_object* v_res_4113_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg___lam__0(v_x_4105_, v___y_4106_, v___y_4107_, v___y_4108_, v___y_4109_, v___y_4110_, v___y_4111_);
v_res_4113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4113_, 0, _res.v0);
}
lean_dec(v___y_4107_);
lean_dec_ref(v___y_4106_);
return v_res_4113_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg(lean_object* v_mvarId_4114_, lean_object* v_x_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_){
_start:
{
lean_object* v___f_4123_; lean_object* v___y_4124_; uint8_t v___y_4125_; 
lean_inc(v___y_4117_);
lean_inc_ref(v___y_4116_);
v___f_4123_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_4123_, 0, v_x_4115_);
lean_closure_set(v___f_4123_, 1, v___y_4116_);
lean_closure_set(v___f_4123_, 2, v___y_4117_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_4114_, v___f_4123_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
v___y_4124_ = _res.v0;
v___y_4125_ = _res.v1;
}
if (v___y_4125_ == 0)
{
struct lean_results_1 _res = {v___y_4124_, v___y_4125_};
return _res;
}
else
{
uint8_t v_tag_4126_; 
v_tag_4126_ = 1;
struct lean_results_1 _res = {v___y_4124_, v_tag_4126_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg___boxed(lean_object* v_mvarId_4127_, lean_object* v_x_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_, lean_object* v___y_4132_, lean_object* v___y_4133_, lean_object* v___y_4134_, lean_object* v___y_4135_){
_start:
{
lean_object* v_res_4136_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg(v_mvarId_4127_, v_x_4128_, v___y_4129_, v___y_4130_, v___y_4131_, v___y_4132_, v___y_4133_, v___y_4134_);
v_res_4136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4136_, 0, _res.v0);
}
lean_dec(v___y_4134_);
lean_dec_ref(v___y_4133_);
lean_dec(v___y_4132_);
lean_dec_ref(v___y_4131_);
lean_dec(v___y_4130_);
lean_dec_ref(v___y_4129_);
return v_res_4136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3(lean_object* v_00_u03b1_4137_, lean_object* v_mvarId_4138_, lean_object* v_x_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg(v_mvarId_4138_, v_x_4139_, v___y_4140_, v___y_4141_, v___y_4142_, v___y_4143_, v___y_4144_, v___y_4145_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___boxed(lean_object* v_00_u03b1_4149_, lean_object* v_mvarId_4150_, lean_object* v_x_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_, lean_object* v___y_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_, lean_object* v___y_4158_){
_start:
{
lean_object* v_res_4159_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3(v_00_u03b1_4149_, v_mvarId_4150_, v_x_4151_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_);
v_res_4159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4159_, 0, _res.v0);
}
lean_dec(v___y_4157_);
lean_dec_ref(v___y_4156_);
lean_dec(v___y_4155_);
lean_dec_ref(v___y_4154_);
lean_dec(v___y_4153_);
lean_dec_ref(v___y_4152_);
return v_res_4159_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4161_; lean_object* v___x_4162_; 
v___x_4161_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__0));
v___x_4162_ = l_Lean_stringToMessageData(v___x_4161_);
return v___x_4162_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4164_; lean_object* v___x_4165_; 
v___x_4164_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__2));
v___x_4165_ = l_Lean_stringToMessageData(v___x_4164_);
return v___x_4165_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__5(void){
_start:
{
lean_object* v___x_4167_; lean_object* v___x_4168_; 
v___x_4167_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__4));
v___x_4168_ = l_Lean_stringToMessageData(v___x_4167_);
return v___x_4168_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0(lean_object* v_a_4169_, lean_object* v_x_4170_, lean_object* v___y_4171_, lean_object* v___y_4172_, lean_object* v___y_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_){
_start:
{
if (lean_ptr_tag(v_x_4170_) == 0)
{
lean_object* v_a_4178_; lean_object* v___x_4179_; lean_object* v___x_4180_; lean_object* v___x_4181_; uint8_t v_tag_4182_; 
lean_dec_ref(v_a_4169_);
v_a_4178_ = lean_ctor_get(v_x_4170_, 0);
lean_inc(v_a_4178_);
lean_dec_ref_known(v_x_4170_, 1);
v___x_4179_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__1);
v___x_4180_ = l_Lean_Exception_toMessageData(v_a_4178_);
lean_dec(v_a_4178_);
v___x_4181_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4181_, 0, v___x_4179_);
lean_ctor_set(v___x_4181_, 1, v___x_4180_);
v_tag_4182_ = 0;
struct lean_results_1 _res = {v___x_4181_, v_tag_4182_};
return _res;
}
else
{
lean_object* v_a_4183_; 
v_a_4183_ = lean_ctor_get(v_x_4170_, 0);
lean_inc(v_a_4183_);
lean_dec_ref_known(v_x_4170_, 1);
if (lean_obj_tag(v_a_4183_) == 0)
{
lean_object* v___x_4184_; uint8_t v_tag_4185_; 
lean_dec_ref_known(v_a_4183_, 0);
lean_dec_ref(v_a_4169_);
v___x_4184_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__3, &l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__3_once, _init_l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__3);
v_tag_4185_ = 0;
struct lean_results_1 _res = {v___x_4184_, v_tag_4185_};
return _res;
}
else
{
lean_object* v_e_x27_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4192_; lean_object* v___x_4193_; uint8_t v_tag_4194_; 
v_e_x27_4186_ = lean_ctor_get(v_a_4183_, 0);
lean_inc_ref(v_e_x27_4186_);
lean_dec_ref_known(v_a_4183_, 2);
v___x_4187_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__5, &l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__5_once, _init_l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___closed__5);
v___x_4188_ = l_Lean_indentExpr(v_a_4169_);
v___x_4189_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4189_, 0, v___x_4187_);
lean_ctor_set(v___x_4189_, 1, v___x_4188_);
v___x_4190_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_4191_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4191_, 0, v___x_4189_);
lean_ctor_set(v___x_4191_, 1, v___x_4190_);
v___x_4192_ = l_Lean_indentExpr(v_e_x27_4186_);
v___x_4193_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4193_, 0, v___x_4191_);
lean_ctor_set(v___x_4193_, 1, v___x_4192_);
v_tag_4194_ = 0;
struct lean_results_1 _res = {v___x_4193_, v_tag_4194_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___boxed(lean_object* v_a_4195_, lean_object* v_x_4196_, lean_object* v___y_4197_, lean_object* v___y_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_){
_start:
{
lean_object* v_res_4204_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0(v_a_4195_, v_x_4196_, v___y_4197_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_);
v_res_4204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4204_, 0, _res.v0);
}
lean_dec(v___y_4202_);
lean_dec_ref(v___y_4201_);
lean_dec(v___y_4200_);
lean_dec_ref(v___y_4199_);
lean_dec(v___y_4198_);
lean_dec_ref(v___y_4197_);
return v_res_4204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3___redArg(lean_object* v_oldTraces_4205_, lean_object* v_data_4206_, lean_object* v_ref_4207_, lean_object* v_msg_4208_, lean_object* v___y_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_){
_start:
{
lean_object* v_toCold_4214_; lean_object* v_currRecDepth_4215_; lean_object* v_ref_4216_; uint16_t v_optionFlags_4217_; uint8_t v_suppressElabErrors_4218_; uint8_t v_checkDeprecated_4219_; uint8_t v_isRecordingDeps_4220_; lean_object* v_ref_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v_traceState_4224_; lean_object* v_traces_4225_; lean_object* v___x_4226_; size_t v_sz_4227_; size_t v___x_4228_; lean_object* v___x_4229_; lean_object* v_msg_4230_; lean_object* v___y_4231_; uint8_t v___y_4232_; lean_object* v___x_4233_; lean_object* v_traceState_4234_; lean_object* v_env_4235_; lean_object* v_nextMacroScope_4236_; lean_object* v_ngen_4237_; lean_object* v_auxDeclNGen_4238_; lean_object* v_cache_4239_; lean_object* v_recordedDeps_4240_; lean_object* v_messages_4241_; lean_object* v_infoState_4242_; lean_object* v_snapshotTasks_4243_; lean_object* v___x_4245_; uint8_t v_isShared_4246_; uint8_t v_isSharedCheck_4264_; 
v_toCold_4214_ = lean_ctor_get(v___y_4211_, 0);
v_currRecDepth_4215_ = lean_ctor_get(v___y_4211_, 1);
v_ref_4216_ = lean_ctor_get(v___y_4211_, 2);
v_optionFlags_4217_ = lean_ctor_get_uint16(v___y_4211_, sizeof(void*)*3);
v_suppressElabErrors_4218_ = lean_ctor_get_uint8(v___y_4211_, sizeof(void*)*3 + 2);
v_checkDeprecated_4219_ = lean_ctor_get_uint8(v___y_4211_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4220_ = lean_ctor_get_uint8(v___y_4211_, sizeof(void*)*3 + 4);
v_ref_4221_ = l_Lean_replaceRef(v_ref_4207_, v_ref_4216_);
lean_inc(v_currRecDepth_4215_);
lean_inc_ref(v_toCold_4214_);
v___x_4222_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4222_, 0, v_toCold_4214_);
lean_ctor_set(v___x_4222_, 1, v_currRecDepth_4215_);
lean_ctor_set(v___x_4222_, 2, v_ref_4221_);
lean_ctor_set_uint16(v___x_4222_, sizeof(void*)*3, v_optionFlags_4217_);
lean_ctor_set_uint8(v___x_4222_, sizeof(void*)*3 + 2, v_suppressElabErrors_4218_);
lean_ctor_set_uint8(v___x_4222_, sizeof(void*)*3 + 3, v_checkDeprecated_4219_);
lean_ctor_set_uint8(v___x_4222_, sizeof(void*)*3 + 4, v_isRecordingDeps_4220_);
v___x_4223_ = lean_st_ref_get(v___y_4212_);
v_traceState_4224_ = lean_ctor_get(v___x_4223_, 4);
lean_inc_ref(v_traceState_4224_);
lean_dec(v___x_4223_);
v_traces_4225_ = lean_ctor_get(v_traceState_4224_, 0);
lean_inc_ref(v_traces_4225_);
lean_dec_ref(v_traceState_4224_);
v___x_4226_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4225_);
lean_dec_ref(v_traces_4225_);
v_sz_4227_ = lean_array_size(v___x_4226_);
v___x_4228_ = ((size_t)0ULL);
v___x_4229_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__2_spec__3(v_sz_4227_, v___x_4228_, v___x_4226_);
v_msg_4230_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_4230_, 0, v_data_4206_);
lean_ctor_set(v_msg_4230_, 1, v_msg_4208_);
lean_ctor_set(v_msg_4230_, 2, v___x_4229_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0(v_msg_4230_, v___y_4209_, v___y_4210_, v___x_4222_, v___y_4212_);
v___y_4231_ = _res.v0;
v___y_4232_ = _res.v1;
}
lean_dec_ref_known(v___x_4222_, 3);
v___x_4233_ = lean_st_ref_take(v___y_4212_);
v_traceState_4234_ = lean_ctor_get(v___x_4233_, 4);
v_env_4235_ = lean_ctor_get(v___x_4233_, 0);
v_nextMacroScope_4236_ = lean_ctor_get(v___x_4233_, 1);
v_ngen_4237_ = lean_ctor_get(v___x_4233_, 2);
v_auxDeclNGen_4238_ = lean_ctor_get(v___x_4233_, 3);
v_cache_4239_ = lean_ctor_get(v___x_4233_, 5);
v_recordedDeps_4240_ = lean_ctor_get(v___x_4233_, 6);
v_messages_4241_ = lean_ctor_get(v___x_4233_, 7);
v_infoState_4242_ = lean_ctor_get(v___x_4233_, 8);
v_snapshotTasks_4243_ = lean_ctor_get(v___x_4233_, 9);
v_isSharedCheck_4264_ = !lean_is_exclusive(v___x_4233_);
if (v_isSharedCheck_4264_ == 0)
{
v___x_4245_ = v___x_4233_;
v_isShared_4246_ = v_isSharedCheck_4264_;
goto v_resetjp_4244_;
}
else
{
lean_inc(v_snapshotTasks_4243_);
lean_inc(v_infoState_4242_);
lean_inc(v_messages_4241_);
lean_inc(v_recordedDeps_4240_);
lean_inc(v_cache_4239_);
lean_inc(v_traceState_4234_);
lean_inc(v_auxDeclNGen_4238_);
lean_inc(v_ngen_4237_);
lean_inc(v_nextMacroScope_4236_);
lean_inc(v_env_4235_);
lean_dec(v___x_4233_);
v___x_4245_ = lean_box(0);
v_isShared_4246_ = v_isSharedCheck_4264_;
goto v_resetjp_4244_;
}
v_resetjp_4244_:
{
uint64_t v_tid_4247_; lean_object* v___x_4249_; uint8_t v_isShared_4250_; uint8_t v_isSharedCheck_4262_; 
v_tid_4247_ = lean_ctor_get_uint64(v_traceState_4234_, sizeof(void*)*1);
v_isSharedCheck_4262_ = !lean_is_exclusive(v_traceState_4234_);
if (v_isSharedCheck_4262_ == 0)
{
lean_object* v_unused_4263_; 
v_unused_4263_ = lean_ctor_get(v_traceState_4234_, 0);
lean_dec(v_unused_4263_);
v___x_4249_ = v_traceState_4234_;
v_isShared_4250_ = v_isSharedCheck_4262_;
goto v_resetjp_4248_;
}
else
{
lean_dec(v_traceState_4234_);
v___x_4249_ = lean_box(0);
v_isShared_4250_ = v_isSharedCheck_4262_;
goto v_resetjp_4248_;
}
v_resetjp_4248_:
{
lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4255_; 
v___x_4251_ = lean_box(0);
v___x_4252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4252_, 0, v_ref_4207_);
lean_ctor_set(v___x_4252_, 1, v___y_4231_);
v___x_4253_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_4205_, v___x_4252_);
if (v_isShared_4250_ == 0)
{
lean_ctor_set(v___x_4249_, 0, v___x_4253_);
v___x_4255_ = v___x_4249_;
goto v_reusejp_4254_;
}
else
{
lean_object* v_reuseFailAlloc_4261_; 
v_reuseFailAlloc_4261_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4261_, 0, v___x_4253_);
lean_ctor_set_uint64(v_reuseFailAlloc_4261_, sizeof(void*)*1, v_tid_4247_);
v___x_4255_ = v_reuseFailAlloc_4261_;
goto v_reusejp_4254_;
}
v_reusejp_4254_:
{
lean_object* v___x_4257_; 
if (v_isShared_4246_ == 0)
{
lean_ctor_set(v___x_4245_, 4, v___x_4255_);
v___x_4257_ = v___x_4245_;
goto v_reusejp_4256_;
}
else
{
lean_object* v_reuseFailAlloc_4260_; 
v_reuseFailAlloc_4260_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4260_, 0, v_env_4235_);
lean_ctor_set(v_reuseFailAlloc_4260_, 1, v_nextMacroScope_4236_);
lean_ctor_set(v_reuseFailAlloc_4260_, 2, v_ngen_4237_);
lean_ctor_set(v_reuseFailAlloc_4260_, 3, v_auxDeclNGen_4238_);
lean_ctor_set(v_reuseFailAlloc_4260_, 4, v___x_4255_);
lean_ctor_set(v_reuseFailAlloc_4260_, 5, v_cache_4239_);
lean_ctor_set(v_reuseFailAlloc_4260_, 6, v_recordedDeps_4240_);
lean_ctor_set(v_reuseFailAlloc_4260_, 7, v_messages_4241_);
lean_ctor_set(v_reuseFailAlloc_4260_, 8, v_infoState_4242_);
lean_ctor_set(v_reuseFailAlloc_4260_, 9, v_snapshotTasks_4243_);
v___x_4257_ = v_reuseFailAlloc_4260_;
goto v_reusejp_4256_;
}
v_reusejp_4256_:
{
lean_object* v___x_4258_; uint8_t v_tag_4259_; 
v___x_4258_ = lean_st_ref_put(v___y_4212_, v___x_4257_);
v_tag_4259_ = 0;
struct lean_results_1 _res = {v___x_4251_, v_tag_4259_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3___redArg___boxed(lean_object* v_oldTraces_4265_, lean_object* v_data_4266_, lean_object* v_ref_4267_, lean_object* v_msg_4268_, lean_object* v___y_4269_, lean_object* v___y_4270_, lean_object* v___y_4271_, lean_object* v___y_4272_, lean_object* v___y_4273_){
_start:
{
lean_object* v_res_4274_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3___redArg(v_oldTraces_4265_, v_data_4266_, v_ref_4267_, v_msg_4268_, v___y_4269_, v___y_4270_, v___y_4271_, v___y_4272_);
v_res_4274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4274_, 0, _res.v0);
}
lean_dec(v___y_4272_);
lean_dec_ref(v___y_4271_);
lean_dec(v___y_4270_);
lean_dec_ref(v___y_4269_);
return v_res_4274_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4___redArg(lean_object* v_x_4275_){
_start:
{
if (lean_ptr_tag(v_x_4275_) == 0)
{
lean_object* v_a_4277_; uint8_t v_tag_4278_; 
v_a_4277_ = lean_ctor_get(v_x_4275_, 0);
v_tag_4278_ = 1;
lean_inc(v_a_4277_);
struct lean_results_1 _res = {v_a_4277_, v_tag_4278_};
return _res;
}
else
{
lean_object* v_a_4279_; uint8_t v_tag_4280_; 
v_a_4279_ = lean_ctor_get(v_x_4275_, 0);
v_tag_4280_ = 0;
lean_inc(v_a_4279_);
struct lean_results_1 _res = {v_a_4279_, v_tag_4280_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4___redArg___boxed(lean_object* v_x_4281_, lean_object* v___y_4282_){
_start:
{
lean_object* v_res_4283_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4___redArg(v_x_4281_);
v_res_4283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4283_, 0, _res.v0);
}
lean_dec_ref(v_x_4281_);
return v_res_4283_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2(lean_object* v_cls_4284_, uint8_t v_collapsed_4285_, lean_object* v_tag_4286_, lean_object* v_opts_4287_, uint8_t v_clsEnabled_4288_, lean_object* v_oldTraces_4289_, lean_object* v_msg_4290_, lean_object* v_resStartStop_4291_, lean_object* v___y_4292_, lean_object* v___y_4293_, lean_object* v___y_4294_, lean_object* v___y_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_){
_start:
{
lean_object* v_fst_4299_; lean_object* v_snd_4300_; lean_object* v___y_4302_; lean_object* v___y_4303_; lean_object* v_data_4304_; lean_object* v_fst_4310_; lean_object* v_snd_4311_; lean_object* v___x_4312_; uint8_t v___x_4313_; lean_object* v___y_4315_; lean_object* v_a_4316_; uint8_t v___y_4331_; double v___y_4364_; 
v_fst_4299_ = lean_ctor_get(v_resStartStop_4291_, 0);
lean_inc(v_fst_4299_);
v_snd_4300_ = lean_ctor_get(v_resStartStop_4291_, 1);
lean_inc(v_snd_4300_);
lean_dec_ref(v_resStartStop_4291_);
v_fst_4310_ = lean_ctor_get(v_snd_4300_, 0);
lean_inc(v_fst_4310_);
v_snd_4311_ = lean_ctor_get(v_snd_4300_, 1);
lean_inc(v_snd_4311_);
lean_dec(v_snd_4300_);
v___x_4312_ = l_Lean_trace_profiler;
v___x_4313_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_opts_4287_, v___x_4312_);
if (v___x_4313_ == 0)
{
v___y_4331_ = v___x_4313_;
goto v___jp_4330_;
}
else
{
lean_object* v___x_4369_; uint8_t v___x_4370_; 
v___x_4369_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4370_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_opts_4287_, v___x_4369_);
if (v___x_4370_ == 0)
{
lean_object* v___x_4371_; lean_object* v___x_4372_; double v___x_4373_; double v___x_4374_; double v___x_4375_; 
v___x_4371_ = l_Lean_trace_profiler_threshold;
v___x_4372_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v_opts_4287_, v___x_4371_);
v___x_4373_ = lean_float_of_nat(v___x_4372_);
lean_dec(v___x_4372_);
v___x_4374_ = lean_float_of_bits(4652007308841189376ULL);
v___x_4375_ = lean_float_div(v___x_4373_, v___x_4374_);
v___y_4364_ = v___x_4375_;
goto v___jp_4363_;
}
else
{
lean_object* v___x_4376_; lean_object* v___x_4377_; double v___x_4378_; 
v___x_4376_ = l_Lean_trace_profiler_threshold;
v___x_4377_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v_opts_4287_, v___x_4376_);
v___x_4378_ = lean_float_of_nat(v___x_4377_);
lean_dec(v___x_4377_);
v___y_4364_ = v___x_4378_;
goto v___jp_4363_;
}
}
v___jp_4301_:
{
lean_object* v___y_4305_; uint8_t v___y_4306_; 
lean_inc(v___y_4302_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3___redArg(v_oldTraces_4289_, v_data_4304_, v___y_4302_, v___y_4303_, v___y_4294_, v___y_4295_, v___y_4296_, v___y_4297_);
v___y_4305_ = _res.v0;
v___y_4306_ = _res.v1;
}
if (v___y_4306_ == 0)
{
lean_object* v___y_4307_; uint8_t v___y_4308_; 
lean_dec(v___y_4305_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4___redArg(v_fst_4299_);
v___y_4307_ = _res.v0;
v___y_4308_ = _res.v1;
}
lean_dec(v_fst_4299_);
struct lean_results_1 _res = {v___y_4307_, v___y_4308_};
return _res;
}
else
{
uint8_t v_tag_4309_; 
lean_dec(v_fst_4299_);
v_tag_4309_ = 1;
struct lean_results_1 _res = {v___y_4305_, v_tag_4309_};
return _res;
}
}
v___jp_4314_:
{
uint8_t v_result_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; double v___x_4320_; lean_object* v_data_4321_; 
v_result_4317_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__4(v_fst_4299_);
v___x_4318_ = lean_box(v_result_4317_);
v___x_4319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4319_, 0, v___x_4318_);
v___x_4320_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_4286_);
lean_inc_ref(v___x_4319_);
lean_inc(v_cls_4284_);
v_data_4321_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4321_, 0, v_cls_4284_);
lean_ctor_set(v_data_4321_, 1, v___x_4319_);
lean_ctor_set(v_data_4321_, 2, v_tag_4286_);
lean_ctor_set_float(v_data_4321_, sizeof(void*)*3, v___x_4320_);
lean_ctor_set_float(v_data_4321_, sizeof(void*)*3 + 8, v___x_4320_);
lean_ctor_set_uint8(v_data_4321_, sizeof(void*)*3 + 16, v_collapsed_4285_);
if (v___x_4313_ == 0)
{
lean_dec_ref_known(v___x_4319_, 1);
lean_dec(v_snd_4311_);
lean_dec(v_fst_4310_);
lean_dec_ref(v_tag_4286_);
lean_dec(v_cls_4284_);
v___y_4302_ = v___y_4315_;
v___y_4303_ = v_a_4316_;
v_data_4304_ = v_data_4321_;
goto v___jp_4301_;
}
else
{
lean_object* v_data_4322_; double v___x_4323_; double v___x_4324_; 
lean_dec_ref_known(v_data_4321_, 3);
v_data_4322_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4322_, 0, v_cls_4284_);
lean_ctor_set(v_data_4322_, 1, v___x_4319_);
lean_ctor_set(v_data_4322_, 2, v_tag_4286_);
v___x_4323_ = lean_unbox_float(v_fst_4310_);
lean_dec(v_fst_4310_);
lean_ctor_set_float(v_data_4322_, sizeof(void*)*3, v___x_4323_);
v___x_4324_ = lean_unbox_float(v_snd_4311_);
lean_dec(v_snd_4311_);
lean_ctor_set_float(v_data_4322_, sizeof(void*)*3 + 8, v___x_4324_);
lean_ctor_set_uint8(v_data_4322_, sizeof(void*)*3 + 16, v_collapsed_4285_);
v___y_4302_ = v___y_4315_;
v___y_4303_ = v_a_4316_;
v_data_4304_ = v_data_4322_;
goto v___jp_4301_;
}
}
v___jp_4325_:
{
lean_object* v_ref_4326_; lean_object* v___x_4327_; 
v_ref_4326_ = lean_ctor_get(v___y_4296_, 2);
lean_inc(v___y_4297_);
lean_inc_ref(v___y_4296_);
lean_inc(v___y_4295_);
lean_inc_ref(v___y_4294_);
lean_inc(v___y_4293_);
lean_inc_ref(v___y_4292_);
lean_inc(v_fst_4299_);
v___x_4327_ = lean_apply_8(v_msg_4290_, v_fst_4299_, v___y_4292_, v___y_4293_, v___y_4294_, v___y_4295_, v___y_4296_, v___y_4297_, lean_box(0));
if (lean_ptr_tag(v___x_4327_) == 0)
{
lean_object* v_a_4328_; 
v_a_4328_ = lean_ctor_get(v___x_4327_, 0);
lean_inc(v_a_4328_);
lean_dec_ref_known(v___x_4327_, 1);
v___y_4315_ = v_ref_4326_;
v_a_4316_ = v_a_4328_;
goto v___jp_4314_;
}
else
{
lean_object* v___x_4329_; 
lean_dec_ref_known(v___x_4327_, 1);
v___x_4329_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1);
v___y_4315_ = v_ref_4326_;
v_a_4316_ = v___x_4329_;
goto v___jp_4314_;
}
}
v___jp_4330_:
{
if (v_clsEnabled_4288_ == 0)
{
if (v___y_4331_ == 0)
{
lean_object* v___x_4332_; lean_object* v_traceState_4333_; lean_object* v_env_4334_; lean_object* v_nextMacroScope_4335_; lean_object* v_ngen_4336_; lean_object* v_auxDeclNGen_4337_; lean_object* v_cache_4338_; lean_object* v_recordedDeps_4339_; lean_object* v_messages_4340_; lean_object* v_infoState_4341_; lean_object* v_snapshotTasks_4342_; lean_object* v___x_4344_; uint8_t v_isShared_4345_; uint8_t v_isSharedCheck_4362_; 
lean_dec(v_snd_4311_);
lean_dec(v_fst_4310_);
lean_dec_ref(v_msg_4290_);
lean_dec_ref(v_tag_4286_);
lean_dec(v_cls_4284_);
v___x_4332_ = lean_st_ref_take(v___y_4297_);
v_traceState_4333_ = lean_ctor_get(v___x_4332_, 4);
v_env_4334_ = lean_ctor_get(v___x_4332_, 0);
v_nextMacroScope_4335_ = lean_ctor_get(v___x_4332_, 1);
v_ngen_4336_ = lean_ctor_get(v___x_4332_, 2);
v_auxDeclNGen_4337_ = lean_ctor_get(v___x_4332_, 3);
v_cache_4338_ = lean_ctor_get(v___x_4332_, 5);
v_recordedDeps_4339_ = lean_ctor_get(v___x_4332_, 6);
v_messages_4340_ = lean_ctor_get(v___x_4332_, 7);
v_infoState_4341_ = lean_ctor_get(v___x_4332_, 8);
v_snapshotTasks_4342_ = lean_ctor_get(v___x_4332_, 9);
v_isSharedCheck_4362_ = !lean_is_exclusive(v___x_4332_);
if (v_isSharedCheck_4362_ == 0)
{
v___x_4344_ = v___x_4332_;
v_isShared_4345_ = v_isSharedCheck_4362_;
goto v_resetjp_4343_;
}
else
{
lean_inc(v_snapshotTasks_4342_);
lean_inc(v_infoState_4341_);
lean_inc(v_messages_4340_);
lean_inc(v_recordedDeps_4339_);
lean_inc(v_cache_4338_);
lean_inc(v_traceState_4333_);
lean_inc(v_auxDeclNGen_4337_);
lean_inc(v_ngen_4336_);
lean_inc(v_nextMacroScope_4335_);
lean_inc(v_env_4334_);
lean_dec(v___x_4332_);
v___x_4344_ = lean_box(0);
v_isShared_4345_ = v_isSharedCheck_4362_;
goto v_resetjp_4343_;
}
v_resetjp_4343_:
{
uint64_t v_tid_4346_; lean_object* v_traces_4347_; lean_object* v___x_4349_; uint8_t v_isShared_4350_; uint8_t v_isSharedCheck_4361_; 
v_tid_4346_ = lean_ctor_get_uint64(v_traceState_4333_, sizeof(void*)*1);
v_traces_4347_ = lean_ctor_get(v_traceState_4333_, 0);
v_isSharedCheck_4361_ = !lean_is_exclusive(v_traceState_4333_);
if (v_isSharedCheck_4361_ == 0)
{
v___x_4349_ = v_traceState_4333_;
v_isShared_4350_ = v_isSharedCheck_4361_;
goto v_resetjp_4348_;
}
else
{
lean_inc(v_traces_4347_);
lean_dec(v_traceState_4333_);
v___x_4349_ = lean_box(0);
v_isShared_4350_ = v_isSharedCheck_4361_;
goto v_resetjp_4348_;
}
v_resetjp_4348_:
{
lean_object* v___x_4351_; lean_object* v___x_4353_; 
v___x_4351_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_4289_, v_traces_4347_);
lean_dec_ref(v_traces_4347_);
if (v_isShared_4350_ == 0)
{
lean_ctor_set(v___x_4349_, 0, v___x_4351_);
v___x_4353_ = v___x_4349_;
goto v_reusejp_4352_;
}
else
{
lean_object* v_reuseFailAlloc_4360_; 
v_reuseFailAlloc_4360_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4360_, 0, v___x_4351_);
lean_ctor_set_uint64(v_reuseFailAlloc_4360_, sizeof(void*)*1, v_tid_4346_);
v___x_4353_ = v_reuseFailAlloc_4360_;
goto v_reusejp_4352_;
}
v_reusejp_4352_:
{
lean_object* v___x_4355_; 
if (v_isShared_4345_ == 0)
{
lean_ctor_set(v___x_4344_, 4, v___x_4353_);
v___x_4355_ = v___x_4344_;
goto v_reusejp_4354_;
}
else
{
lean_object* v_reuseFailAlloc_4359_; 
v_reuseFailAlloc_4359_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4359_, 0, v_env_4334_);
lean_ctor_set(v_reuseFailAlloc_4359_, 1, v_nextMacroScope_4335_);
lean_ctor_set(v_reuseFailAlloc_4359_, 2, v_ngen_4336_);
lean_ctor_set(v_reuseFailAlloc_4359_, 3, v_auxDeclNGen_4337_);
lean_ctor_set(v_reuseFailAlloc_4359_, 4, v___x_4353_);
lean_ctor_set(v_reuseFailAlloc_4359_, 5, v_cache_4338_);
lean_ctor_set(v_reuseFailAlloc_4359_, 6, v_recordedDeps_4339_);
lean_ctor_set(v_reuseFailAlloc_4359_, 7, v_messages_4340_);
lean_ctor_set(v_reuseFailAlloc_4359_, 8, v_infoState_4341_);
lean_ctor_set(v_reuseFailAlloc_4359_, 9, v_snapshotTasks_4342_);
v___x_4355_ = v_reuseFailAlloc_4359_;
goto v_reusejp_4354_;
}
v_reusejp_4354_:
{
lean_object* v___x_4356_; lean_object* v___y_4357_; uint8_t v___y_4358_; 
v___x_4356_ = lean_st_ref_put(v___y_4297_, v___x_4355_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4___redArg(v_fst_4299_);
v___y_4357_ = _res.v0;
v___y_4358_ = _res.v1;
}
lean_dec(v_fst_4299_);
struct lean_results_1 _res = {v___y_4357_, v___y_4358_};
return _res;
}
}
}
}
}
else
{
goto v___jp_4325_;
}
}
else
{
goto v___jp_4325_;
}
}
v___jp_4363_:
{
double v___x_4365_; double v___x_4366_; double v___x_4367_; uint8_t v___x_4368_; 
v___x_4365_ = lean_unbox_float(v_snd_4311_);
v___x_4366_ = lean_unbox_float(v_fst_4310_);
v___x_4367_ = lean_float_sub(v___x_4365_, v___x_4366_);
v___x_4368_ = lean_float_decLt(v___y_4364_, v___x_4367_);
v___y_4331_ = v___x_4368_;
goto v___jp_4330_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2___boxed(lean_object* v_cls_4379_, lean_object* v_collapsed_4380_, lean_object* v_tag_4381_, lean_object* v_opts_4382_, lean_object* v_clsEnabled_4383_, lean_object* v_oldTraces_4384_, lean_object* v_msg_4385_, lean_object* v_resStartStop_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_, lean_object* v___y_4390_, lean_object* v___y_4391_, lean_object* v___y_4392_, lean_object* v___y_4393_){
_start:
{
uint8_t v_collapsed_boxed_4394_; uint8_t v_clsEnabled_boxed_4395_; lean_object* v_res_4396_; 
v_collapsed_boxed_4394_ = lean_unbox(v_collapsed_4380_);
v_clsEnabled_boxed_4395_ = lean_unbox(v_clsEnabled_4383_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2(v_cls_4379_, v_collapsed_boxed_4394_, v_tag_4381_, v_opts_4382_, v_clsEnabled_boxed_4395_, v_oldTraces_4384_, v_msg_4385_, v_resStartStop_4386_, v___y_4387_, v___y_4388_, v___y_4389_, v___y_4390_, v___y_4391_, v___y_4392_);
v_res_4396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4396_, 0, _res.v0);
}
lean_dec(v___y_4392_);
lean_dec_ref(v___y_4391_);
lean_dec(v___y_4390_);
lean_dec_ref(v___y_4389_);
lean_dec(v___y_4388_);
lean_dec_ref(v___y_4387_);
lean_dec_ref(v_opts_4382_);
return v_res_4396_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6_spec__8___redArg(lean_object* v_x_4397_, lean_object* v_x_4398_, lean_object* v_x_4399_, lean_object* v_x_4400_){
_start:
{
lean_object* v_ks_4401_; lean_object* v_vs_4402_; lean_object* v___x_4404_; uint8_t v_isShared_4405_; uint8_t v_isSharedCheck_4426_; 
v_ks_4401_ = lean_ctor_get(v_x_4397_, 0);
v_vs_4402_ = lean_ctor_get(v_x_4397_, 1);
v_isSharedCheck_4426_ = !lean_is_exclusive(v_x_4397_);
if (v_isSharedCheck_4426_ == 0)
{
v___x_4404_ = v_x_4397_;
v_isShared_4405_ = v_isSharedCheck_4426_;
goto v_resetjp_4403_;
}
else
{
lean_inc(v_vs_4402_);
lean_inc(v_ks_4401_);
lean_dec(v_x_4397_);
v___x_4404_ = lean_box(0);
v_isShared_4405_ = v_isSharedCheck_4426_;
goto v_resetjp_4403_;
}
v_resetjp_4403_:
{
lean_object* v___x_4406_; uint8_t v___x_4407_; 
v___x_4406_ = lean_array_get_size(v_ks_4401_);
v___x_4407_ = lean_nat_dec_lt(v_x_4398_, v___x_4406_);
if (v___x_4407_ == 0)
{
lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4411_; 
lean_dec(v_x_4398_);
v___x_4408_ = lean_array_push(v_ks_4401_, v_x_4399_);
v___x_4409_ = lean_array_push(v_vs_4402_, v_x_4400_);
if (v_isShared_4405_ == 0)
{
lean_ctor_set(v___x_4404_, 1, v___x_4409_);
lean_ctor_set(v___x_4404_, 0, v___x_4408_);
v___x_4411_ = v___x_4404_;
goto v_reusejp_4410_;
}
else
{
lean_object* v_reuseFailAlloc_4412_; 
v_reuseFailAlloc_4412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4412_, 0, v___x_4408_);
lean_ctor_set(v_reuseFailAlloc_4412_, 1, v___x_4409_);
v___x_4411_ = v_reuseFailAlloc_4412_;
goto v_reusejp_4410_;
}
v_reusejp_4410_:
{
return v___x_4411_;
}
}
else
{
lean_object* v_k_x27_4413_; uint8_t v___x_4414_; 
v_k_x27_4413_ = lean_array_fget_borrowed(v_ks_4401_, v_x_4398_);
v___x_4414_ = l_Lean_instBEqMVarId_beq(v_x_4399_, v_k_x27_4413_);
if (v___x_4414_ == 0)
{
lean_object* v___x_4416_; 
if (v_isShared_4405_ == 0)
{
v___x_4416_ = v___x_4404_;
goto v_reusejp_4415_;
}
else
{
lean_object* v_reuseFailAlloc_4420_; 
v_reuseFailAlloc_4420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4420_, 0, v_ks_4401_);
lean_ctor_set(v_reuseFailAlloc_4420_, 1, v_vs_4402_);
v___x_4416_ = v_reuseFailAlloc_4420_;
goto v_reusejp_4415_;
}
v_reusejp_4415_:
{
lean_object* v___x_4417_; lean_object* v___x_4418_; 
v___x_4417_ = lean_unsigned_to_nat(1u);
v___x_4418_ = lean_nat_add(v_x_4398_, v___x_4417_);
lean_dec(v_x_4398_);
v_x_4397_ = v___x_4416_;
v_x_4398_ = v___x_4418_;
goto _start;
}
}
else
{
lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4424_; 
v___x_4421_ = lean_array_fset(v_ks_4401_, v_x_4398_, v_x_4399_);
v___x_4422_ = lean_array_fset(v_vs_4402_, v_x_4398_, v_x_4400_);
lean_dec(v_x_4398_);
if (v_isShared_4405_ == 0)
{
lean_ctor_set(v___x_4404_, 1, v___x_4422_);
lean_ctor_set(v___x_4404_, 0, v___x_4421_);
v___x_4424_ = v___x_4404_;
goto v_reusejp_4423_;
}
else
{
lean_object* v_reuseFailAlloc_4425_; 
v_reuseFailAlloc_4425_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4425_, 0, v___x_4421_);
lean_ctor_set(v_reuseFailAlloc_4425_, 1, v___x_4422_);
v___x_4424_ = v_reuseFailAlloc_4425_;
goto v_reusejp_4423_;
}
v_reusejp_4423_:
{
return v___x_4424_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6___redArg(lean_object* v_n_4427_, lean_object* v_k_4428_, lean_object* v_v_4429_){
_start:
{
lean_object* v___x_4430_; lean_object* v___x_4431_; 
v___x_4430_ = lean_unsigned_to_nat(0u);
v___x_4431_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6_spec__8___redArg(v_n_4427_, v___x_4430_, v_k_4428_, v_v_4429_);
return v___x_4431_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_4432_; 
v___x_4432_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_4432_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg(lean_object* v_x_4433_, size_t v_x_4434_, size_t v_x_4435_, lean_object* v_x_4436_, lean_object* v_x_4437_){
_start:
{
if (lean_ptr_tag(v_x_4433_) == 0)
{
lean_object* v_es_4438_; size_t v___x_4439_; size_t v___x_4440_; lean_object* v_j_4441_; lean_object* v___x_4442_; uint8_t v___x_4443_; 
v_es_4438_ = lean_ctor_get(v_x_4433_, 0);
v___x_4439_ = ((size_t)31ULL);
v___x_4440_ = lean_usize_land(v_x_4434_, v___x_4439_);
v_j_4441_ = lean_usize_to_nat(v___x_4440_);
v___x_4442_ = lean_array_get_size(v_es_4438_);
v___x_4443_ = lean_nat_dec_lt(v_j_4441_, v___x_4442_);
if (v___x_4443_ == 0)
{
lean_dec(v_j_4441_);
lean_dec(v_x_4437_);
lean_dec(v_x_4436_);
return v_x_4433_;
}
else
{
lean_object* v___x_4445_; uint8_t v_isShared_4446_; uint8_t v_isSharedCheck_4483_; 
lean_inc_ref(v_es_4438_);
v_isSharedCheck_4483_ = !lean_is_exclusive(v_x_4433_);
if (v_isSharedCheck_4483_ == 0)
{
lean_object* v_unused_4484_; 
v_unused_4484_ = lean_ctor_get(v_x_4433_, 0);
lean_dec(v_unused_4484_);
v___x_4445_ = v_x_4433_;
v_isShared_4446_ = v_isSharedCheck_4483_;
goto v_resetjp_4444_;
}
else
{
lean_dec(v_x_4433_);
v___x_4445_ = lean_box(0);
v_isShared_4446_ = v_isSharedCheck_4483_;
goto v_resetjp_4444_;
}
v_resetjp_4444_:
{
lean_object* v_xs_4447_; lean_object* v_v_4448_; lean_object* v___x_4449_; lean_object* v_xs_x27_4450_; lean_object* v___y_4452_; 
v_xs_4447_ = lean_ensure_exclusive_array(v_es_4438_);
v_v_4448_ = lean_array_fget_borrowed(v_xs_4447_, v_j_4441_);
v___x_4449_ = lean_box(0);
v_xs_x27_4450_ = lean_array_fset_exclusive_no_dec(v_xs_4447_, v_j_4441_, v___x_4449_);
switch(lean_obj_tag(v_v_4448_))
{
case 0:
{
lean_object* v_key_4457_; lean_object* v_val_4458_; lean_object* v___x_4460_; uint8_t v_isShared_4461_; uint8_t v_isSharedCheck_4468_; 
v_key_4457_ = lean_ctor_get(v_v_4448_, 0);
v_val_4458_ = lean_ctor_get(v_v_4448_, 1);
v_isSharedCheck_4468_ = !lean_is_exclusive(v_v_4448_);
if (v_isSharedCheck_4468_ == 0)
{
v___x_4460_ = v_v_4448_;
v_isShared_4461_ = v_isSharedCheck_4468_;
goto v_resetjp_4459_;
}
else
{
lean_inc(v_val_4458_);
lean_inc(v_key_4457_);
lean_dec(v_v_4448_);
v___x_4460_ = lean_box(0);
v_isShared_4461_ = v_isSharedCheck_4468_;
goto v_resetjp_4459_;
}
v_resetjp_4459_:
{
uint8_t v___x_4462_; 
v___x_4462_ = l_Lean_instBEqMVarId_beq(v_x_4436_, v_key_4457_);
if (v___x_4462_ == 0)
{
lean_object* v___x_4463_; lean_object* v___x_4464_; 
lean_del_object(v___x_4460_);
v___x_4463_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_4457_, v_val_4458_, v_x_4436_, v_x_4437_);
v___x_4464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4464_, 0, v___x_4463_);
v___y_4452_ = v___x_4464_;
goto v___jp_4451_;
}
else
{
lean_object* v___x_4466_; 
lean_dec(v_val_4458_);
lean_dec(v_key_4457_);
if (v_isShared_4461_ == 0)
{
lean_ctor_set(v___x_4460_, 1, v_x_4437_);
lean_ctor_set(v___x_4460_, 0, v_x_4436_);
v___x_4466_ = v___x_4460_;
goto v_reusejp_4465_;
}
else
{
lean_object* v_reuseFailAlloc_4467_; 
v_reuseFailAlloc_4467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4467_, 0, v_x_4436_);
lean_ctor_set(v_reuseFailAlloc_4467_, 1, v_x_4437_);
v___x_4466_ = v_reuseFailAlloc_4467_;
goto v_reusejp_4465_;
}
v_reusejp_4465_:
{
v___y_4452_ = v___x_4466_;
goto v___jp_4451_;
}
}
}
}
case 1:
{
lean_object* v_node_4469_; lean_object* v___x_4471_; uint8_t v_isShared_4472_; uint8_t v_isSharedCheck_4481_; 
v_node_4469_ = lean_ctor_get(v_v_4448_, 0);
v_isSharedCheck_4481_ = !lean_is_exclusive(v_v_4448_);
if (v_isSharedCheck_4481_ == 0)
{
v___x_4471_ = v_v_4448_;
v_isShared_4472_ = v_isSharedCheck_4481_;
goto v_resetjp_4470_;
}
else
{
lean_inc(v_node_4469_);
lean_dec(v_v_4448_);
v___x_4471_ = lean_box(0);
v_isShared_4472_ = v_isSharedCheck_4481_;
goto v_resetjp_4470_;
}
v_resetjp_4470_:
{
size_t v___x_4473_; size_t v___x_4474_; size_t v___x_4475_; size_t v___x_4476_; lean_object* v___x_4477_; lean_object* v___x_4479_; 
v___x_4473_ = ((size_t)5ULL);
v___x_4474_ = lean_usize_shift_right(v_x_4434_, v___x_4473_);
v___x_4475_ = ((size_t)1ULL);
v___x_4476_ = lean_usize_add(v_x_4435_, v___x_4475_);
v___x_4477_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg(v_node_4469_, v___x_4474_, v___x_4476_, v_x_4436_, v_x_4437_);
if (v_isShared_4472_ == 0)
{
lean_ctor_set(v___x_4471_, 0, v___x_4477_);
v___x_4479_ = v___x_4471_;
goto v_reusejp_4478_;
}
else
{
lean_object* v_reuseFailAlloc_4480_; 
v_reuseFailAlloc_4480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4480_, 0, v___x_4477_);
v___x_4479_ = v_reuseFailAlloc_4480_;
goto v_reusejp_4478_;
}
v_reusejp_4478_:
{
v___y_4452_ = v___x_4479_;
goto v___jp_4451_;
}
}
}
case 2:
{
lean_object* v___x_4482_; 
v___x_4482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4482_, 0, v_x_4436_);
lean_ctor_set(v___x_4482_, 1, v_x_4437_);
v___y_4452_ = v___x_4482_;
goto v___jp_4451_;
}
default: LEAN_UNREACHABLE();
}
v___jp_4451_:
{
lean_object* v___x_4453_; lean_object* v___x_4455_; 
v___x_4453_ = lean_array_fset(v_xs_x27_4450_, v_j_4441_, v___y_4452_);
lean_dec(v_j_4441_);
if (v_isShared_4446_ == 0)
{
lean_ctor_set(v___x_4445_, 0, v___x_4453_);
v___x_4455_ = v___x_4445_;
goto v_reusejp_4454_;
}
else
{
lean_object* v_reuseFailAlloc_4456_; 
v_reuseFailAlloc_4456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4456_, 0, v___x_4453_);
v___x_4455_ = v_reuseFailAlloc_4456_;
goto v_reusejp_4454_;
}
v_reusejp_4454_:
{
return v___x_4455_;
}
}
}
}
}
else
{
lean_object* v_ks_4485_; lean_object* v_vs_4486_; lean_object* v___x_4488_; uint8_t v_isShared_4489_; uint8_t v_isSharedCheck_4504_; 
v_ks_4485_ = lean_ctor_get(v_x_4433_, 0);
v_vs_4486_ = lean_ctor_get(v_x_4433_, 1);
v_isSharedCheck_4504_ = !lean_is_exclusive(v_x_4433_);
if (v_isSharedCheck_4504_ == 0)
{
v___x_4488_ = v_x_4433_;
v_isShared_4489_ = v_isSharedCheck_4504_;
goto v_resetjp_4487_;
}
else
{
lean_inc(v_vs_4486_);
lean_inc(v_ks_4485_);
lean_dec(v_x_4433_);
v___x_4488_ = lean_box(0);
v_isShared_4489_ = v_isSharedCheck_4504_;
goto v_resetjp_4487_;
}
v_resetjp_4487_:
{
lean_object* v___x_4491_; 
if (v_isShared_4489_ == 0)
{
v___x_4491_ = v___x_4488_;
goto v_reusejp_4490_;
}
else
{
lean_object* v_reuseFailAlloc_4503_; 
v_reuseFailAlloc_4503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4503_, 0, v_ks_4485_);
lean_ctor_set(v_reuseFailAlloc_4503_, 1, v_vs_4486_);
v___x_4491_ = v_reuseFailAlloc_4503_;
goto v_reusejp_4490_;
}
v_reusejp_4490_:
{
lean_object* v_newNode_4492_; size_t v___x_4493_; uint8_t v___x_4494_; 
v_newNode_4492_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6___redArg(v___x_4491_, v_x_4436_, v_x_4437_);
v___x_4493_ = ((size_t)7ULL);
v___x_4494_ = lean_usize_dec_le(v___x_4493_, v_x_4435_);
if (v___x_4494_ == 0)
{
lean_object* v___x_4495_; lean_object* v___x_4496_; uint8_t v___x_4497_; 
v___x_4495_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_4492_);
v___x_4496_ = lean_unsigned_to_nat(4u);
v___x_4497_ = lean_nat_dec_lt(v___x_4495_, v___x_4496_);
lean_dec(v___x_4495_);
if (v___x_4497_ == 0)
{
lean_object* v_ks_4498_; lean_object* v_vs_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; 
v_ks_4498_ = lean_ctor_get(v_newNode_4492_, 0);
lean_inc_ref(v_ks_4498_);
v_vs_4499_ = lean_ctor_get(v_newNode_4492_, 1);
lean_inc_ref(v_vs_4499_);
lean_dec_ref(v_newNode_4492_);
v___x_4500_ = lean_unsigned_to_nat(0u);
v___x_4501_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg___closed__0);
v___x_4502_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7___redArg(v_x_4435_, v_ks_4498_, v_vs_4499_, v___x_4500_, v___x_4501_);
lean_dec_ref(v_vs_4499_);
lean_dec_ref(v_ks_4498_);
return v___x_4502_;
}
else
{
return v_newNode_4492_;
}
}
else
{
return v_newNode_4492_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7___redArg(size_t v_depth_4505_, lean_object* v_keys_4506_, lean_object* v_vals_4507_, lean_object* v_i_4508_, lean_object* v_entries_4509_){
_start:
{
lean_object* v___x_4510_; uint8_t v___x_4511_; 
v___x_4510_ = lean_array_get_size(v_keys_4506_);
v___x_4511_ = lean_nat_dec_lt(v_i_4508_, v___x_4510_);
if (v___x_4511_ == 0)
{
lean_dec(v_i_4508_);
return v_entries_4509_;
}
else
{
lean_object* v_k_4512_; lean_object* v_v_4513_; uint64_t v___x_4514_; size_t v_h_4515_; size_t v___x_4516_; lean_object* v___x_4517_; size_t v___x_4518_; size_t v___x_4519_; size_t v___x_4520_; size_t v_h_4521_; lean_object* v___x_4522_; lean_object* v___x_4523_; 
v_k_4512_ = lean_array_fget_borrowed(v_keys_4506_, v_i_4508_);
v_v_4513_ = lean_array_fget_borrowed(v_vals_4507_, v_i_4508_);
v___x_4514_ = l_Lean_instHashableMVarId_hash(v_k_4512_);
v_h_4515_ = lean_uint64_to_usize(v___x_4514_);
v___x_4516_ = ((size_t)5ULL);
v___x_4517_ = lean_unsigned_to_nat(1u);
v___x_4518_ = ((size_t)1ULL);
v___x_4519_ = lean_usize_sub(v_depth_4505_, v___x_4518_);
v___x_4520_ = lean_usize_mul(v___x_4516_, v___x_4519_);
v_h_4521_ = lean_usize_shift_right(v_h_4515_, v___x_4520_);
v___x_4522_ = lean_nat_add(v_i_4508_, v___x_4517_);
lean_dec(v_i_4508_);
lean_inc(v_v_4513_);
lean_inc(v_k_4512_);
v___x_4523_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg(v_entries_4509_, v_h_4521_, v_depth_4505_, v_k_4512_, v_v_4513_);
v_i_4508_ = v___x_4522_;
v_entries_4509_ = v___x_4523_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7___redArg___boxed(lean_object* v_depth_4525_, lean_object* v_keys_4526_, lean_object* v_vals_4527_, lean_object* v_i_4528_, lean_object* v_entries_4529_){
_start:
{
size_t v_depth_boxed_4530_; lean_object* v_res_4531_; 
v_depth_boxed_4530_ = lean_unbox_usize(v_depth_4525_);
lean_dec(v_depth_4525_);
v_res_4531_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7___redArg(v_depth_boxed_4530_, v_keys_4526_, v_vals_4527_, v_i_4528_, v_entries_4529_);
lean_dec_ref(v_vals_4527_);
lean_dec_ref(v_keys_4526_);
return v_res_4531_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v_x_4532_, lean_object* v_x_4533_, lean_object* v_x_4534_, lean_object* v_x_4535_, lean_object* v_x_4536_){
_start:
{
size_t v_x_21812__boxed_4537_; size_t v_x_21813__boxed_4538_; lean_object* v_res_4539_; 
v_x_21812__boxed_4537_ = lean_unbox_usize(v_x_4533_);
lean_dec(v_x_4533_);
v_x_21813__boxed_4538_ = lean_unbox_usize(v_x_4534_);
lean_dec(v_x_4534_);
v_res_4539_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg(v_x_4532_, v_x_21812__boxed_4537_, v_x_21813__boxed_4538_, v_x_4535_, v_x_4536_);
return v_res_4539_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0___redArg(lean_object* v_x_4540_, lean_object* v_x_4541_, lean_object* v_x_4542_){
_start:
{
uint64_t v___x_4543_; size_t v___x_4544_; size_t v___x_4545_; lean_object* v___x_4546_; 
v___x_4543_ = l_Lean_instHashableMVarId_hash(v_x_4541_);
v___x_4544_ = lean_uint64_to_usize(v___x_4543_);
v___x_4545_ = ((size_t)1ULL);
v___x_4546_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg(v_x_4540_, v___x_4544_, v___x_4545_, v_x_4541_, v_x_4542_);
return v___x_4546_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___redArg(lean_object* v_mvarId_4547_, lean_object* v_val_4548_, lean_object* v___y_4549_){
_start:
{
lean_object* v___x_4551_; lean_object* v_mctx_4552_; lean_object* v_cache_4553_; lean_object* v_zetaDeltaFVarIds_4554_; lean_object* v_postponed_4555_; lean_object* v_diag_4556_; lean_object* v___x_4558_; uint8_t v_isShared_4559_; uint8_t v_isSharedCheck_4585_; 
v___x_4551_ = lean_st_ref_take(v___y_4549_);
v_mctx_4552_ = lean_ctor_get(v___x_4551_, 0);
v_cache_4553_ = lean_ctor_get(v___x_4551_, 1);
v_zetaDeltaFVarIds_4554_ = lean_ctor_get(v___x_4551_, 2);
v_postponed_4555_ = lean_ctor_get(v___x_4551_, 3);
v_diag_4556_ = lean_ctor_get(v___x_4551_, 4);
v_isSharedCheck_4585_ = !lean_is_exclusive(v___x_4551_);
if (v_isSharedCheck_4585_ == 0)
{
v___x_4558_ = v___x_4551_;
v_isShared_4559_ = v_isSharedCheck_4585_;
goto v_resetjp_4557_;
}
else
{
lean_inc(v_diag_4556_);
lean_inc(v_postponed_4555_);
lean_inc(v_zetaDeltaFVarIds_4554_);
lean_inc(v_cache_4553_);
lean_inc(v_mctx_4552_);
lean_dec(v___x_4551_);
v___x_4558_ = lean_box(0);
v_isShared_4559_ = v_isSharedCheck_4585_;
goto v_resetjp_4557_;
}
v_resetjp_4557_:
{
lean_object* v_depth_4560_; lean_object* v_levelAssignDepth_4561_; lean_object* v_lmvarCounter_4562_; lean_object* v_mvarCounter_4563_; lean_object* v_lDecls_4564_; lean_object* v_decls_4565_; lean_object* v_userNames_4566_; lean_object* v_lAssignment_4567_; lean_object* v_eAssignment_4568_; lean_object* v_dAssignment_4569_; lean_object* v_instanceTypedMVars_4570_; lean_object* v___x_4572_; uint8_t v_isShared_4573_; uint8_t v_isSharedCheck_4584_; 
v_depth_4560_ = lean_ctor_get(v_mctx_4552_, 0);
v_levelAssignDepth_4561_ = lean_ctor_get(v_mctx_4552_, 1);
v_lmvarCounter_4562_ = lean_ctor_get(v_mctx_4552_, 2);
v_mvarCounter_4563_ = lean_ctor_get(v_mctx_4552_, 3);
v_lDecls_4564_ = lean_ctor_get(v_mctx_4552_, 4);
v_decls_4565_ = lean_ctor_get(v_mctx_4552_, 5);
v_userNames_4566_ = lean_ctor_get(v_mctx_4552_, 6);
v_lAssignment_4567_ = lean_ctor_get(v_mctx_4552_, 7);
v_eAssignment_4568_ = lean_ctor_get(v_mctx_4552_, 8);
v_dAssignment_4569_ = lean_ctor_get(v_mctx_4552_, 9);
v_instanceTypedMVars_4570_ = lean_ctor_get(v_mctx_4552_, 10);
v_isSharedCheck_4584_ = !lean_is_exclusive(v_mctx_4552_);
if (v_isSharedCheck_4584_ == 0)
{
v___x_4572_ = v_mctx_4552_;
v_isShared_4573_ = v_isSharedCheck_4584_;
goto v_resetjp_4571_;
}
else
{
lean_inc(v_instanceTypedMVars_4570_);
lean_inc(v_dAssignment_4569_);
lean_inc(v_eAssignment_4568_);
lean_inc(v_lAssignment_4567_);
lean_inc(v_userNames_4566_);
lean_inc(v_decls_4565_);
lean_inc(v_lDecls_4564_);
lean_inc(v_mvarCounter_4563_);
lean_inc(v_lmvarCounter_4562_);
lean_inc(v_levelAssignDepth_4561_);
lean_inc(v_depth_4560_);
lean_dec(v_mctx_4552_);
v___x_4572_ = lean_box(0);
v_isShared_4573_ = v_isSharedCheck_4584_;
goto v_resetjp_4571_;
}
v_resetjp_4571_:
{
lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4577_; 
v___x_4574_ = lean_box(0);
v___x_4575_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0___redArg(v_eAssignment_4568_, v_mvarId_4547_, v_val_4548_);
if (v_isShared_4573_ == 0)
{
lean_ctor_set(v___x_4572_, 8, v___x_4575_);
v___x_4577_ = v___x_4572_;
goto v_reusejp_4576_;
}
else
{
lean_object* v_reuseFailAlloc_4583_; 
v_reuseFailAlloc_4583_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_4583_, 0, v_depth_4560_);
lean_ctor_set(v_reuseFailAlloc_4583_, 1, v_levelAssignDepth_4561_);
lean_ctor_set(v_reuseFailAlloc_4583_, 2, v_lmvarCounter_4562_);
lean_ctor_set(v_reuseFailAlloc_4583_, 3, v_mvarCounter_4563_);
lean_ctor_set(v_reuseFailAlloc_4583_, 4, v_lDecls_4564_);
lean_ctor_set(v_reuseFailAlloc_4583_, 5, v_decls_4565_);
lean_ctor_set(v_reuseFailAlloc_4583_, 6, v_userNames_4566_);
lean_ctor_set(v_reuseFailAlloc_4583_, 7, v_lAssignment_4567_);
lean_ctor_set(v_reuseFailAlloc_4583_, 8, v___x_4575_);
lean_ctor_set(v_reuseFailAlloc_4583_, 9, v_dAssignment_4569_);
lean_ctor_set(v_reuseFailAlloc_4583_, 10, v_instanceTypedMVars_4570_);
v___x_4577_ = v_reuseFailAlloc_4583_;
goto v_reusejp_4576_;
}
v_reusejp_4576_:
{
lean_object* v___x_4579_; 
if (v_isShared_4559_ == 0)
{
lean_ctor_set(v___x_4558_, 0, v___x_4577_);
v___x_4579_ = v___x_4558_;
goto v_reusejp_4578_;
}
else
{
lean_object* v_reuseFailAlloc_4582_; 
v_reuseFailAlloc_4582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4582_, 0, v___x_4577_);
lean_ctor_set(v_reuseFailAlloc_4582_, 1, v_cache_4553_);
lean_ctor_set(v_reuseFailAlloc_4582_, 2, v_zetaDeltaFVarIds_4554_);
lean_ctor_set(v_reuseFailAlloc_4582_, 3, v_postponed_4555_);
lean_ctor_set(v_reuseFailAlloc_4582_, 4, v_diag_4556_);
v___x_4579_ = v_reuseFailAlloc_4582_;
goto v_reusejp_4578_;
}
v_reusejp_4578_:
{
lean_object* v___x_4580_; uint8_t v_tag_4581_; 
v___x_4580_ = lean_st_ref_put(v___y_4549_, v___x_4579_);
v_tag_4581_ = 0;
struct lean_results_1 _res = {v___x_4574_, v_tag_4581_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___redArg___boxed(lean_object* v_mvarId_4586_, lean_object* v_val_4587_, lean_object* v___y_4588_, lean_object* v___y_4589_){
_start:
{
lean_object* v_res_4590_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___redArg(v_mvarId_4586_, v_val_4587_, v___y_4588_);
v_res_4590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4590_, 0, _res.v0);
}
lean_dec(v___y_4588_);
return v_res_4590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__1(lean_object* v_mvarId_4591_, lean_object* v_config_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_, lean_object* v___y_4596_, lean_object* v___y_4597_, lean_object* v___y_4598_){
_start:
{
lean_object* v___y_4600_; uint8_t v___y_4601_; 
lean_inc(v_mvarId_4591_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_4591_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_);
v___y_4600_ = _res.v0;
v___y_4601_ = _res.v1;
}
if (v___y_4601_ == 0)
{
lean_object* v_toCold_4602_; lean_object* v_options_4603_; lean_object* v_inheritedTraceOptions_4604_; uint8_t v_hasTrace_4605_; uint8_t v___x_4606_; lean_object* v_mvarIdNew_4608_; lean_object* v___y_4609_; lean_object* v___y_4610_; lean_object* v___y_4611_; lean_object* v___y_4612_; lean_object* v___y_4630_; 
v_toCold_4602_ = lean_ctor_get(v___y_4597_, 0);
v_options_4603_ = lean_ctor_get(v_toCold_4602_, 2);
v_inheritedTraceOptions_4604_ = lean_ctor_get(v_toCold_4602_, 11);
v_hasTrace_4605_ = lean_ctor_get_uint8(v_options_4603_, sizeof(void*)*1);
v___x_4606_ = 1;
if (v_hasTrace_4605_ == 0)
{
lean_object* v___x_4647_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore(v___y_4600_, v_config_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_);
v___x_4647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4647_, 0, _res.v0);
}
v___y_4630_ = v___x_4647_;
goto v___jp_4629_;
}
else
{
lean_object* v___f_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; lean_object* v___x_4651_; uint8_t v___x_4652_; lean_object* v___y_4654_; lean_object* v___y_4655_; lean_object* v_a_4656_; lean_object* v___y_4669_; lean_object* v___y_4670_; lean_object* v_a_4671_; 
lean_inc(v___y_4600_);
v___f_4648_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__0___boxed), 9, 1);
lean_closure_set(v___f_4648_, 0, v___y_4600_);
v___x_4649_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0));
v___x_4650_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__0));
v___x_4651_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1);
v___x_4652_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4604_, v_options_4603_, v___x_4651_);
if (v___x_4652_ == 0)
{
lean_object* v___x_4695_; uint8_t v___x_4696_; 
v___x_4695_ = l_Lean_trace_profiler;
v___x_4696_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_options_4603_, v___x_4695_);
if (v___x_4696_ == 0)
{
lean_object* v___x_4697_; 
lean_dec_ref(v___f_4648_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore(v___y_4600_, v_config_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_);
v___x_4697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4697_, 0, _res.v0);
}
v___y_4630_ = v___x_4697_;
goto v___jp_4629_;
}
else
{
goto v___jp_4680_;
}
}
else
{
goto v___jp_4680_;
}
v___jp_4653_:
{
lean_object* v___x_4657_; double v___x_4658_; double v___x_4659_; double v___x_4660_; double v___x_4661_; double v___x_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; 
v___x_4657_ = lean_io_mono_nanos_now();
v___x_4658_ = lean_float_of_nat(v___y_4654_);
lean_dec(v___y_4654_);
v___x_4659_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4660_ = lean_float_div(v___x_4658_, v___x_4659_);
v___x_4661_ = lean_float_of_nat(v___x_4657_);
lean_dec(v___x_4657_);
v___x_4662_ = lean_float_div(v___x_4661_, v___x_4659_);
v___x_4663_ = lean_box_float(v___x_4660_);
v___x_4664_ = lean_box_float(v___x_4662_);
v___x_4665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4665_, 0, v___x_4663_);
lean_ctor_set(v___x_4665_, 1, v___x_4664_);
v___x_4666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4666_, 0, v_a_4656_);
lean_ctor_set(v___x_4666_, 1, v___x_4665_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2(v___x_4649_, v___x_4606_, v___x_4650_, v_options_4603_, v___x_4652_, v___y_4655_, v___f_4648_, v___x_4666_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_);
v___x_4667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4667_, 0, _res.v0);
}
v___y_4630_ = v___x_4667_;
goto v___jp_4629_;
}
v___jp_4668_:
{
lean_object* v___x_4672_; double v___x_4673_; double v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; lean_object* v___x_4678_; lean_object* v___x_4679_; 
v___x_4672_ = lean_io_get_num_heartbeats();
v___x_4673_ = lean_float_of_nat(v___y_4669_);
lean_dec(v___y_4669_);
v___x_4674_ = lean_float_of_nat(v___x_4672_);
lean_dec(v___x_4672_);
v___x_4675_ = lean_box_float(v___x_4673_);
v___x_4676_ = lean_box_float(v___x_4674_);
v___x_4677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4677_, 0, v___x_4675_);
lean_ctor_set(v___x_4677_, 1, v___x_4676_);
v___x_4678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4678_, 0, v_a_4671_);
lean_ctor_set(v___x_4678_, 1, v___x_4677_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2(v___x_4649_, v___x_4606_, v___x_4650_, v_options_4603_, v___x_4652_, v___y_4670_, v___f_4648_, v___x_4678_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_);
v___x_4679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4679_, 0, _res.v0);
}
v___y_4630_ = v___x_4679_;
goto v___jp_4629_;
}
v___jp_4680_:
{
lean_object* v___y_4681_; uint8_t v___y_4682_; lean_object* v___x_4683_; uint8_t v___x_4684_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__1___redArg(v___y_4598_);
v___y_4681_ = _res.v0;
v___y_4682_ = _res.v1;
}
v___x_4683_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4684_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_options_4603_, v___x_4683_);
if (v___x_4684_ == 0)
{
lean_object* v___x_4685_; lean_object* v___y_4686_; uint8_t v___y_4687_; 
v___x_4685_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore(v___y_4600_, v_config_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_);
v___y_4686_ = _res.v0;
v___y_4687_ = _res.v1;
}
if (v___y_4687_ == 0)
{
lean_object* v___x_4688_; 
v___x_4688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4688_, 0, v___y_4686_);
v___y_4654_ = v___x_4685_;
v___y_4655_ = v___y_4681_;
v_a_4656_ = v___x_4688_;
goto v___jp_4653_;
}
else
{
lean_object* v___x_4689_; 
v___x_4689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4689_, 0, v___y_4686_);
v___y_4654_ = v___x_4685_;
v___y_4655_ = v___y_4681_;
v_a_4656_ = v___x_4689_;
goto v___jp_4653_;
}
}
else
{
lean_object* v___x_4690_; lean_object* v___y_4691_; uint8_t v___y_4692_; 
v___x_4690_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore(v___y_4600_, v_config_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_);
v___y_4691_ = _res.v0;
v___y_4692_ = _res.v1;
}
if (v___y_4692_ == 0)
{
lean_object* v___x_4693_; 
v___x_4693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4693_, 0, v___y_4691_);
v___y_4669_ = v___x_4690_;
v___y_4670_ = v___y_4681_;
v_a_4671_ = v___x_4693_;
goto v___jp_4668_;
}
else
{
lean_object* v___x_4694_; 
v___x_4694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4694_, 0, v___y_4691_);
v___y_4669_ = v___x_4690_;
v___y_4670_ = v___y_4681_;
v_a_4671_ = v___x_4694_;
goto v___jp_4668_;
}
}
}
}
v___jp_4607_:
{
lean_object* v___y_4613_; uint8_t v___y_4614_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_4610_, v___y_4612_);
v___y_4613_ = _res.v0;
v___y_4614_ = _res.v1;
}
if (v___y_4614_ == 0)
{
lean_object* v___y_4615_; uint8_t v___y_4616_; 
lean_inc(v_mvarIdNew_4608_);
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v_mvarIdNew_4608_, v___x_4606_, v___y_4609_, v___y_4610_, v___y_4611_, v___y_4612_);
v___y_4615_ = _res.v0;
v___y_4616_ = _res.v1;
}
if (v___y_4616_ == 0)
{
lean_object* v___x_4617_; uint8_t v_tag_4618_; 
lean_dec(v___y_4615_);
lean_dec(v___y_4613_);
lean_dec(v_mvarIdNew_4608_);
v___x_4617_ = lean_box(0);
v_tag_4618_ = 0;
struct lean_results_1 _res = {v___x_4617_, v_tag_4618_};
return _res;
}
else
{
uint8_t v___x_4619_; 
v___x_4619_ = l_Lean_Exception_isInterrupt(v___y_4615_);
if (v___x_4619_ == 0)
{
uint8_t v___x_4620_; 
lean_inc(v___y_4615_);
v___x_4620_ = l_Lean_Exception_isRuntime(v___y_4615_);
if (v___x_4620_ == 0)
{
lean_object* v___y_4621_; uint8_t v___y_4622_; 
lean_dec(v___y_4615_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_4613_, v___y_4610_, v___y_4612_);
v___y_4621_ = _res.v0;
v___y_4622_ = _res.v1;
}
if (v___y_4622_ == 0)
{
lean_object* v___x_4623_; uint8_t v_tag_4624_; 
lean_dec(v___y_4621_);
v___x_4623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4623_, 0, v_mvarIdNew_4608_);
v_tag_4624_ = 0;
struct lean_results_1 _res = {v___x_4623_, v_tag_4624_};
return _res;
}
else
{
uint8_t v_tag_4625_; 
lean_dec(v_mvarIdNew_4608_);
v_tag_4625_ = 1;
struct lean_results_1 _res = {v___y_4621_, v_tag_4625_};
return _res;
}
}
else
{
uint8_t v_tag_4626_; 
lean_dec(v___y_4613_);
lean_dec(v_mvarIdNew_4608_);
v_tag_4626_ = 1;
struct lean_results_1 _res = {v___y_4615_, v_tag_4626_};
return _res;
}
}
else
{
uint8_t v_tag_4627_; 
lean_dec(v___y_4613_);
lean_dec(v_mvarIdNew_4608_);
v_tag_4627_ = 1;
struct lean_results_1 _res = {v___y_4615_, v_tag_4627_};
return _res;
}
}
}
else
{
uint8_t v_tag_4628_; 
lean_dec(v_mvarIdNew_4608_);
v_tag_4628_ = 1;
struct lean_results_1 _res = {v___y_4613_, v_tag_4628_};
return _res;
}
}
v___jp_4629_:
{
if (lean_ptr_tag(v___y_4630_) == 0)
{
lean_object* v_a_4631_; 
v_a_4631_ = lean_ctor_get(v___y_4630_, 0);
lean_inc(v_a_4631_);
lean_dec_ref_known(v___y_4630_, 1);
if (lean_obj_tag(v_a_4631_) == 0)
{
lean_dec_ref_known(v_a_4631_, 0);
v_mvarIdNew_4608_ = v_mvarId_4591_;
v___y_4609_ = v___y_4595_;
v___y_4610_ = v___y_4596_;
v___y_4611_ = v___y_4597_;
v___y_4612_ = v___y_4598_;
goto v___jp_4607_;
}
else
{
lean_object* v_e_x27_4632_; lean_object* v_proof_4633_; uint8_t v___x_4634_; 
v_e_x27_4632_ = lean_ctor_get(v_a_4631_, 0);
lean_inc_ref(v_e_x27_4632_);
v_proof_4633_ = lean_ctor_get(v_a_4631_, 1);
lean_inc_ref(v_proof_4633_);
lean_dec_ref_known(v_a_4631_, 2);
v___x_4634_ = l_Lean_Expr_isTrue(v_e_x27_4632_);
if (v___x_4634_ == 0)
{
lean_object* v___y_4635_; uint8_t v___y_4636_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetEq(v_mvarId_4591_, v_e_x27_4632_, v_proof_4633_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_);
v___y_4635_ = _res.v0;
v___y_4636_ = _res.v1;
}
if (v___y_4636_ == 0)
{
v_mvarIdNew_4608_ = v___y_4635_;
v___y_4609_ = v___y_4595_;
v___y_4610_ = v___y_4596_;
v___y_4611_ = v___y_4597_;
v___y_4612_ = v___y_4598_;
goto v___jp_4607_;
}
else
{
uint8_t v_tag_4637_; 
v_tag_4637_ = 1;
struct lean_results_1 _res = {v___y_4635_, v_tag_4637_};
return _res;
}
}
else
{
lean_object* v___y_4638_; uint8_t v___y_4639_; 
lean_dec_ref(v_e_x27_4632_);
{
struct lean_results_1 _res = l_Lean_Meta_mkOfEqTrue(v_proof_4633_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_);
v___y_4638_ = _res.v0;
v___y_4639_ = _res.v1;
}
if (v___y_4639_ == 0)
{
lean_object* v___y_4640_; uint8_t v___y_4641_; lean_object* v___x_4642_; uint8_t v_tag_4643_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___redArg(v_mvarId_4591_, v___y_4638_, v___y_4596_);
v___y_4640_ = _res.v0;
v___y_4641_ = _res.v1;
}
lean_dec(v___y_4640_);
v___x_4642_ = lean_box(0);
v_tag_4643_ = 0;
struct lean_results_1 _res = {v___x_4642_, v_tag_4643_};
return _res;
}
else
{
uint8_t v_tag_4644_; 
lean_dec(v_mvarId_4591_);
v_tag_4644_ = 1;
struct lean_results_1 _res = {v___y_4638_, v_tag_4644_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4645_; uint8_t v_tag_4646_; 
lean_dec(v_mvarId_4591_);
v_a_4645_ = lean_ctor_get(v___y_4630_, 0);
lean_inc(v_a_4645_);
lean_dec_ref_known(v___y_4630_, 1);
v_tag_4646_ = 1;
struct lean_results_1 _res = {v_a_4645_, v_tag_4646_};
return _res;
}
}
}
else
{
uint8_t v_tag_4698_; 
lean_dec_ref(v_config_4592_);
lean_dec(v_mvarId_4591_);
v_tag_4698_ = 1;
struct lean_results_1 _res = {v___y_4600_, v_tag_4698_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__1___boxed(lean_object* v_mvarId_4699_, lean_object* v_config_4700_, lean_object* v___y_4701_, lean_object* v___y_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_){
_start:
{
lean_object* v_res_4708_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__1(v_mvarId_4699_, v_config_4700_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_, v___y_4706_);
v_res_4708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4708_, 0, _res.v0);
}
lean_dec(v___y_4706_);
lean_dec_ref(v___y_4705_);
lean_dec(v___y_4704_);
lean_dec_ref(v___y_4703_);
lean_dec(v___y_4702_);
lean_dec_ref(v___y_4701_);
return v_res_4708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__2(lean_object* v_mvarId_4709_, lean_object* v___y_4710_, lean_object* v___y_4711_, lean_object* v___y_4712_, lean_object* v___y_4713_, lean_object* v___y_4714_, lean_object* v___y_4715_){
_start:
{
lean_object* v___x_4717_; lean_object* v___x_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; lean_object* v_config_4721_; lean_object* v___f_4722_; 
v___x_4717_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4714_);
v___x_4718_ = l_Lean_Meta_Tactic_Cbv_cbv_maxSteps;
v___x_4719_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v___x_4717_, v___x_4718_);
lean_dec_ref(v___x_4717_);
v___x_4720_ = lean_unsigned_to_nat(2u);
v_config_4721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_config_4721_, 0, v___x_4719_);
lean_ctor_set(v_config_4721_, 1, v___x_4720_);
lean_inc(v_mvarId_4709_);
v___f_4722_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__1___boxed), 9, 2);
lean_closure_set(v___f_4722_, 0, v_mvarId_4709_);
lean_closure_set(v___f_4722_, 1, v_config_4721_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__3___redArg(v_mvarId_4709_, v___f_4722_, v___y_4710_, v___y_4711_, v___y_4712_, v___y_4713_, v___y_4714_, v___y_4715_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__2___boxed(lean_object* v_mvarId_4725_, lean_object* v___y_4726_, lean_object* v___y_4727_, lean_object* v___y_4728_, lean_object* v___y_4729_, lean_object* v___y_4730_, lean_object* v___y_4731_, lean_object* v___y_4732_){
_start:
{
lean_object* v_res_4733_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__2(v_mvarId_4725_, v___y_4726_, v___y_4727_, v___y_4728_, v___y_4729_, v___y_4730_, v___y_4731_);
v_res_4733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4733_, 0, _res.v0);
}
lean_dec(v___y_4731_);
lean_dec_ref(v___y_4730_);
lean_dec(v___y_4729_);
lean_dec_ref(v___y_4728_);
lean_dec(v___y_4727_);
lean_dec_ref(v___y_4726_);
return v_res_4733_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoalCore(lean_object* v_mvarId_4734_, lean_object* v_a_4735_, lean_object* v_a_4736_, lean_object* v_a_4737_, lean_object* v_a_4738_, lean_object* v_a_4739_, lean_object* v_a_4740_){
_start:
{
lean_object* v___f_4742_; 
v___f_4742_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvGoalCore___lam__2___boxed), 8, 1);
lean_closure_set(v___f_4742_, 0, v_mvarId_4734_);
return l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___redArg(v___f_4742_, v_a_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_, v_a_4740_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoalCore___boxed(lean_object* v_mvarId_4745_, lean_object* v_a_4746_, lean_object* v_a_4747_, lean_object* v_a_4748_, lean_object* v_a_4749_, lean_object* v_a_4750_, lean_object* v_a_4751_, lean_object* v_a_4752_){
_start:
{
lean_object* v_res_4753_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvGoalCore(v_mvarId_4745_, v_a_4746_, v_a_4747_, v_a_4748_, v_a_4749_, v_a_4750_, v_a_4751_);
v_res_4753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4753_, 0, _res.v0);
}
lean_dec(v_a_4751_);
lean_dec_ref(v_a_4750_);
lean_dec(v_a_4749_);
lean_dec_ref(v_a_4748_);
lean_dec(v_a_4747_);
lean_dec_ref(v_a_4746_);
return v_res_4753_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0(lean_object* v_mvarId_4754_, lean_object* v_val_4755_, lean_object* v___y_4756_, lean_object* v___y_4757_, lean_object* v___y_4758_, lean_object* v___y_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___redArg(v_mvarId_4754_, v_val_4755_, v___y_4759_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___boxed(lean_object* v_mvarId_4765_, lean_object* v_val_4766_, lean_object* v___y_4767_, lean_object* v___y_4768_, lean_object* v___y_4769_, lean_object* v___y_4770_, lean_object* v___y_4771_, lean_object* v___y_4772_, lean_object* v___y_4773_){
_start:
{
lean_object* v_res_4774_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0(v_mvarId_4765_, v_val_4766_, v___y_4767_, v___y_4768_, v___y_4769_, v___y_4770_, v___y_4771_, v___y_4772_);
v_res_4774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4774_, 0, _res.v0);
}
lean_dec(v___y_4772_);
lean_dec_ref(v___y_4771_);
lean_dec(v___y_4770_);
lean_dec_ref(v___y_4769_);
lean_dec(v___y_4768_);
lean_dec_ref(v___y_4767_);
return v_res_4774_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4(lean_object* v_00_u03b1_4775_, lean_object* v_x_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_, lean_object* v___y_4782_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4___redArg(v_x_4776_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4___boxed(lean_object* v_00_u03b1_4786_, lean_object* v_x_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_, lean_object* v___y_4790_, lean_object* v___y_4791_, lean_object* v___y_4792_, lean_object* v___y_4793_, lean_object* v___y_4794_){
_start:
{
lean_object* v_res_4795_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__4(v_00_u03b1_4786_, v_x_4787_, v___y_4788_, v___y_4789_, v___y_4790_, v___y_4791_, v___y_4792_, v___y_4793_);
v_res_4795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4795_, 0, _res.v0);
}
lean_dec(v___y_4793_);
lean_dec_ref(v___y_4792_);
lean_dec(v___y_4791_);
lean_dec_ref(v___y_4790_);
lean_dec(v___y_4789_);
lean_dec_ref(v___y_4788_);
lean_dec_ref(v_x_4787_);
return v_res_4795_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0(lean_object* v_00_u03b2_4796_, lean_object* v_x_4797_, lean_object* v_x_4798_, lean_object* v_x_4799_){
_start:
{
lean_object* v___x_4800_; 
v___x_4800_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0___redArg(v_x_4797_, v_x_4798_, v_x_4799_);
return v___x_4800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3(lean_object* v_oldTraces_4801_, lean_object* v_data_4802_, lean_object* v_ref_4803_, lean_object* v_msg_4804_, lean_object* v___y_4805_, lean_object* v___y_4806_, lean_object* v___y_4807_, lean_object* v___y_4808_, lean_object* v___y_4809_, lean_object* v___y_4810_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3___redArg(v_oldTraces_4801_, v_data_4802_, v_ref_4803_, v_msg_4804_, v___y_4807_, v___y_4808_, v___y_4809_, v___y_4810_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3___boxed(lean_object* v_oldTraces_4814_, lean_object* v_data_4815_, lean_object* v_ref_4816_, lean_object* v_msg_4817_, lean_object* v___y_4818_, lean_object* v___y_4819_, lean_object* v___y_4820_, lean_object* v___y_4821_, lean_object* v___y_4822_, lean_object* v___y_4823_, lean_object* v___y_4824_){
_start:
{
lean_object* v_res_4825_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__2_spec__3(v_oldTraces_4814_, v_data_4815_, v_ref_4816_, v_msg_4817_, v___y_4818_, v___y_4819_, v___y_4820_, v___y_4821_, v___y_4822_, v___y_4823_);
v_res_4825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4825_, 0, _res.v0);
}
lean_dec(v___y_4823_);
lean_dec_ref(v___y_4822_);
lean_dec(v___y_4821_);
lean_dec_ref(v___y_4820_);
lean_dec(v___y_4819_);
lean_dec_ref(v___y_4818_);
return v_res_4825_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_4826_, lean_object* v_x_4827_, size_t v_x_4828_, size_t v_x_4829_, lean_object* v_x_4830_, lean_object* v_x_4831_){
_start:
{
lean_object* v___x_4832_; 
v___x_4832_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___redArg(v_x_4827_, v_x_4828_, v_x_4829_, v_x_4830_, v_x_4831_);
return v___x_4832_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3___boxed(lean_object* v_00_u03b2_4833_, lean_object* v_x_4834_, lean_object* v_x_4835_, lean_object* v_x_4836_, lean_object* v_x_4837_, lean_object* v_x_4838_){
_start:
{
size_t v_x_22428__boxed_4839_; size_t v_x_22429__boxed_4840_; lean_object* v_res_4841_; 
v_x_22428__boxed_4839_ = lean_unbox_usize(v_x_4835_);
lean_dec(v_x_4835_);
v_x_22429__boxed_4840_ = lean_unbox_usize(v_x_4836_);
lean_dec(v_x_4836_);
v_res_4841_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3(v_00_u03b2_4833_, v_x_4834_, v_x_22428__boxed_4839_, v_x_22429__boxed_4840_, v_x_4837_, v_x_4838_);
return v_res_4841_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6(lean_object* v_00_u03b2_4842_, lean_object* v_n_4843_, lean_object* v_k_4844_, lean_object* v_v_4845_){
_start:
{
lean_object* v___x_4846_; 
v___x_4846_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6___redArg(v_n_4843_, v_k_4844_, v_v_4845_);
return v___x_4846_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7(lean_object* v_00_u03b2_4847_, size_t v_depth_4848_, lean_object* v_keys_4849_, lean_object* v_vals_4850_, lean_object* v_heq_4851_, lean_object* v_i_4852_, lean_object* v_entries_4853_){
_start:
{
lean_object* v___x_4854_; 
v___x_4854_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7___redArg(v_depth_4848_, v_keys_4849_, v_vals_4850_, v_i_4852_, v_entries_4853_);
return v___x_4854_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7___boxed(lean_object* v_00_u03b2_4855_, lean_object* v_depth_4856_, lean_object* v_keys_4857_, lean_object* v_vals_4858_, lean_object* v_heq_4859_, lean_object* v_i_4860_, lean_object* v_entries_4861_){
_start:
{
size_t v_depth_boxed_4862_; lean_object* v_res_4863_; 
v_depth_boxed_4862_ = lean_unbox_usize(v_depth_4856_);
lean_dec(v_depth_4856_);
v_res_4863_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__7(v_00_u03b2_4855_, v_depth_boxed_4862_, v_keys_4857_, v_vals_4858_, v_heq_4859_, v_i_4860_, v_entries_4861_);
lean_dec_ref(v_vals_4858_);
lean_dec_ref(v_keys_4857_);
return v_res_4863_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6_spec__8(lean_object* v_00_u03b2_4864_, lean_object* v_x_4865_, lean_object* v_x_4866_, lean_object* v_x_4867_, lean_object* v_x_4868_){
_start:
{
lean_object* v___x_4869_; 
v___x_4869_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0_spec__3_spec__6_spec__8___redArg(v_x_4865_, v_x_4866_, v_x_4867_, v_x_4868_);
return v___x_4869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0___redArg(lean_object* v_mvarId_4870_, lean_object* v_x_4871_, lean_object* v___y_4872_, lean_object* v___y_4873_, lean_object* v___y_4874_, lean_object* v___y_4875_){
_start:
{
lean_object* v___y_4877_; uint8_t v___y_4878_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_4870_, v_x_4871_, v___y_4872_, v___y_4873_, v___y_4874_, v___y_4875_);
v___y_4877_ = _res.v0;
v___y_4878_ = _res.v1;
}
if (v___y_4878_ == 0)
{
uint8_t v_tag_4879_; 
v_tag_4879_ = 0;
struct lean_results_1 _res = {v___y_4877_, v_tag_4879_};
return _res;
}
else
{
uint8_t v_tag_4880_; 
v_tag_4880_ = 1;
struct lean_results_1 _res = {v___y_4877_, v_tag_4880_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0___redArg___boxed(lean_object* v_mvarId_4881_, lean_object* v_x_4882_, lean_object* v___y_4883_, lean_object* v___y_4884_, lean_object* v___y_4885_, lean_object* v___y_4886_, lean_object* v___y_4887_){
_start:
{
lean_object* v_res_4888_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0___redArg(v_mvarId_4881_, v_x_4882_, v___y_4883_, v___y_4884_, v___y_4885_, v___y_4886_);
v_res_4888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4888_, 0, _res.v0);
}
lean_dec(v___y_4886_);
lean_dec_ref(v___y_4885_);
lean_dec(v___y_4884_);
lean_dec_ref(v___y_4883_);
return v_res_4888_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0(lean_object* v_00_u03b1_4889_, lean_object* v_mvarId_4890_, lean_object* v_x_4891_, lean_object* v___y_4892_, lean_object* v___y_4893_, lean_object* v___y_4894_, lean_object* v___y_4895_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0___redArg(v_mvarId_4890_, v_x_4891_, v___y_4892_, v___y_4893_, v___y_4894_, v___y_4895_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0___boxed(lean_object* v_00_u03b1_4899_, lean_object* v_mvarId_4900_, lean_object* v_x_4901_, lean_object* v___y_4902_, lean_object* v___y_4903_, lean_object* v___y_4904_, lean_object* v___y_4905_, lean_object* v___y_4906_){
_start:
{
lean_object* v_res_4907_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0(v_00_u03b1_4899_, v_mvarId_4900_, v_x_4901_, v___y_4902_, v___y_4903_, v___y_4904_, v___y_4905_);
v_res_4907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4907_, 0, _res.v0);
}
lean_dec(v___y_4905_);
lean_dec_ref(v___y_4904_);
lean_dec(v___y_4903_);
lean_dec_ref(v___y_4902_);
return v_res_4907_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2___redArg(lean_object* v_e_4908_, lean_object* v___y_4909_){
_start:
{
uint8_t v___x_4911_; 
v___x_4911_ = l_Lean_Expr_hasMVar(v_e_4908_);
if (v___x_4911_ == 0)
{
uint8_t v_tag_4912_; 
v_tag_4912_ = 0;
struct lean_results_1 _res = {v_e_4908_, v_tag_4912_};
return _res;
}
else
{
lean_object* v___x_4913_; lean_object* v_mctx_4914_; lean_object* v___x_4915_; lean_object* v_fst_4916_; lean_object* v_snd_4917_; lean_object* v___x_4918_; lean_object* v_cache_4919_; lean_object* v_zetaDeltaFVarIds_4920_; lean_object* v_postponed_4921_; lean_object* v_diag_4922_; lean_object* v___x_4924_; uint8_t v_isShared_4925_; uint8_t v_isSharedCheck_4931_; 
v___x_4913_ = lean_st_ref_get(v___y_4909_);
v_mctx_4914_ = lean_ctor_get(v___x_4913_, 0);
lean_inc_ref(v_mctx_4914_);
lean_dec(v___x_4913_);
v___x_4915_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_4908_, v_mctx_4914_);
v_fst_4916_ = lean_ctor_get(v___x_4915_, 0);
lean_inc(v_fst_4916_);
v_snd_4917_ = lean_ctor_get(v___x_4915_, 1);
lean_inc(v_snd_4917_);
lean_dec_ref(v___x_4915_);
v___x_4918_ = lean_st_ref_take(v___y_4909_);
v_cache_4919_ = lean_ctor_get(v___x_4918_, 1);
v_zetaDeltaFVarIds_4920_ = lean_ctor_get(v___x_4918_, 2);
v_postponed_4921_ = lean_ctor_get(v___x_4918_, 3);
v_diag_4922_ = lean_ctor_get(v___x_4918_, 4);
v_isSharedCheck_4931_ = !lean_is_exclusive(v___x_4918_);
if (v_isSharedCheck_4931_ == 0)
{
lean_object* v_unused_4932_; 
v_unused_4932_ = lean_ctor_get(v___x_4918_, 0);
lean_dec(v_unused_4932_);
v___x_4924_ = v___x_4918_;
v_isShared_4925_ = v_isSharedCheck_4931_;
goto v_resetjp_4923_;
}
else
{
lean_inc(v_diag_4922_);
lean_inc(v_postponed_4921_);
lean_inc(v_zetaDeltaFVarIds_4920_);
lean_inc(v_cache_4919_);
lean_dec(v___x_4918_);
v___x_4924_ = lean_box(0);
v_isShared_4925_ = v_isSharedCheck_4931_;
goto v_resetjp_4923_;
}
v_resetjp_4923_:
{
lean_object* v___x_4927_; 
if (v_isShared_4925_ == 0)
{
lean_ctor_set(v___x_4924_, 0, v_snd_4917_);
v___x_4927_ = v___x_4924_;
goto v_reusejp_4926_;
}
else
{
lean_object* v_reuseFailAlloc_4930_; 
v_reuseFailAlloc_4930_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4930_, 0, v_snd_4917_);
lean_ctor_set(v_reuseFailAlloc_4930_, 1, v_cache_4919_);
lean_ctor_set(v_reuseFailAlloc_4930_, 2, v_zetaDeltaFVarIds_4920_);
lean_ctor_set(v_reuseFailAlloc_4930_, 3, v_postponed_4921_);
lean_ctor_set(v_reuseFailAlloc_4930_, 4, v_diag_4922_);
v___x_4927_ = v_reuseFailAlloc_4930_;
goto v_reusejp_4926_;
}
v_reusejp_4926_:
{
lean_object* v___x_4928_; uint8_t v_tag_4929_; 
v___x_4928_ = lean_st_ref_put(v___y_4909_, v___x_4927_);
v_tag_4929_ = 0;
struct lean_results_1 _res = {v_fst_4916_, v_tag_4929_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2___redArg___boxed(lean_object* v_e_4933_, lean_object* v___y_4934_, lean_object* v___y_4935_){
_start:
{
lean_object* v_res_4936_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2___redArg(v_e_4933_, v___y_4934_);
v_res_4936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4936_, 0, _res.v0);
}
lean_dec(v___y_4934_);
return v_res_4936_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2(lean_object* v_e_4937_, lean_object* v___y_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_, lean_object* v___y_4941_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2___redArg(v_e_4937_, v___y_4939_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2___boxed(lean_object* v_e_4945_, lean_object* v___y_4946_, lean_object* v___y_4947_, lean_object* v___y_4948_, lean_object* v___y_4949_, lean_object* v___y_4950_){
_start:
{
lean_object* v_res_4951_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2(v_e_4945_, v___y_4946_, v___y_4947_, v___y_4948_, v___y_4949_);
v_res_4951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4951_, 0, _res.v0);
}
lean_dec(v___y_4949_);
lean_dec_ref(v___y_4948_);
lean_dec(v___y_4947_);
lean_dec_ref(v___y_4946_);
return v_res_4951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__0(lean_object* v_proof_4952_, lean_object* v___x_4953_, lean_object* v_e_x27_4954_, lean_object* v_mvarId_4955_, lean_object* v_fvarId_4956_, lean_object* v___y_4957_, lean_object* v___y_4958_, lean_object* v___y_4959_, lean_object* v___y_4960_){
_start:
{
lean_object* v___y_4962_; uint8_t v___y_4963_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqMP(v_proof_4952_, v___x_4953_, v___y_4957_, v___y_4958_, v___y_4959_, v___y_4960_);
v___y_4962_ = _res.v0;
v___y_4963_ = _res.v1;
}
if (v___y_4963_ == 0)
{
lean_object* v___x_4964_; lean_object* v___x_4965_; 
v___x_4964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4964_, 0, v_e_x27_4954_);
v___x_4965_ = lean_box(0);
return l_Lean_MVarId_replace(v_mvarId_4955_, v_fvarId_4956_, v___y_4962_, v___x_4964_, v___x_4965_, v___y_4957_, v___y_4958_, v___y_4959_, v___y_4960_);
}
else
{
uint8_t v_tag_4968_; 
lean_dec(v_fvarId_4956_);
lean_dec(v_mvarId_4955_);
lean_dec_ref(v_e_x27_4954_);
v_tag_4968_ = 1;
struct lean_results_1 _res = {v___y_4962_, v_tag_4968_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__0___boxed(lean_object* v_proof_4969_, lean_object* v___x_4970_, lean_object* v_e_x27_4971_, lean_object* v_mvarId_4972_, lean_object* v_fvarId_4973_, lean_object* v___y_4974_, lean_object* v___y_4975_, lean_object* v___y_4976_, lean_object* v___y_4977_, lean_object* v___y_4978_){
_start:
{
lean_object* v_res_4979_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__0(v_proof_4969_, v___x_4970_, v_e_x27_4971_, v_mvarId_4972_, v_fvarId_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_);
v_res_4979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4979_, 0, _res.v0);
}
lean_dec(v___y_4977_);
lean_dec_ref(v___y_4976_);
lean_dec(v___y_4975_);
lean_dec_ref(v___y_4974_);
return v_res_4979_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__1(lean_object* v_a_4980_, lean_object* v___x_4981_, lean_object* v___y_4982_, lean_object* v___y_4983_, lean_object* v___y_4984_, lean_object* v___y_4985_, lean_object* v___y_4986_, lean_object* v___y_4987_){
_start:
{
lean_object* v___y_4989_; uint8_t v___y_4990_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_a_4980_, v___y_4982_, v___y_4983_, v___y_4984_, v___y_4985_, v___y_4986_, v___y_4987_);
v___y_4989_ = _res.v0;
v___y_4990_ = _res.v1;
}
if (v___y_4990_ == 0)
{
return l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore(v___y_4989_, v___x_4981_, v___y_4982_, v___y_4983_, v___y_4984_, v___y_4985_, v___y_4986_, v___y_4987_);
}
else
{
uint8_t v_tag_4993_; 
lean_dec_ref(v___x_4981_);
v_tag_4993_ = 1;
struct lean_results_1 _res = {v___y_4989_, v_tag_4993_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__1___boxed(lean_object* v_a_4994_, lean_object* v___x_4995_, lean_object* v___y_4996_, lean_object* v___y_4997_, lean_object* v___y_4998_, lean_object* v___y_4999_, lean_object* v___y_5000_, lean_object* v___y_5001_, lean_object* v___y_5002_){
_start:
{
lean_object* v_res_5003_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__1(v_a_4994_, v___x_4995_, v___y_4996_, v___y_4997_, v___y_4998_, v___y_4999_, v___y_5000_, v___y_5001_);
v_res_5003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5003_, 0, _res.v0);
}
lean_dec(v___y_5001_);
lean_dec_ref(v___y_5000_);
lean_dec(v___y_4999_);
lean_dec_ref(v___y_4998_);
lean_dec(v___y_4997_);
lean_dec_ref(v___y_4996_);
return v_res_5003_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1(void){
_start:
{
lean_object* v___x_5005_; lean_object* v___x_5006_; 
v___x_5005_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__0));
v___x_5006_ = l_Lean_stringToMessageData(v___x_5005_);
return v___x_5006_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__3(void){
_start:
{
lean_object* v___x_5008_; lean_object* v___x_5009_; 
v___x_5008_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__2));
v___x_5009_ = l_Lean_stringToMessageData(v___x_5008_);
return v___x_5009_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__5(void){
_start:
{
lean_object* v___x_5011_; lean_object* v___x_5012_; 
v___x_5011_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__4));
v___x_5012_ = l_Lean_stringToMessageData(v___x_5011_);
return v___x_5012_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2(lean_object* v_a_5013_, lean_object* v_a_5014_, lean_object* v_x_5015_, lean_object* v___y_5016_, lean_object* v___y_5017_, lean_object* v___y_5018_, lean_object* v___y_5019_){
_start:
{
if (lean_ptr_tag(v_x_5015_) == 0)
{
lean_object* v_a_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; lean_object* v___x_5024_; lean_object* v___x_5025_; lean_object* v___x_5026_; lean_object* v___x_5027_; lean_object* v___x_5028_; lean_object* v___x_5029_; uint8_t v_tag_5030_; 
lean_dec_ref(v_a_5014_);
v_a_5021_ = lean_ctor_get(v_x_5015_, 0);
lean_inc(v_a_5021_);
lean_dec_ref_known(v_x_5015_, 1);
v___x_5022_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1);
v___x_5023_ = l_Lean_LocalDecl_userName(v_a_5013_);
v___x_5024_ = l_Lean_MessageData_ofName(v___x_5023_);
v___x_5025_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5025_, 0, v___x_5022_);
lean_ctor_set(v___x_5025_, 1, v___x_5024_);
v___x_5026_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__3, &l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__3_once, _init_l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__3);
v___x_5027_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5027_, 0, v___x_5025_);
lean_ctor_set(v___x_5027_, 1, v___x_5026_);
v___x_5028_ = l_Lean_Exception_toMessageData(v_a_5021_);
lean_dec(v_a_5021_);
v___x_5029_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5029_, 0, v___x_5027_);
lean_ctor_set(v___x_5029_, 1, v___x_5028_);
v_tag_5030_ = 0;
struct lean_results_1 _res = {v___x_5029_, v_tag_5030_};
return _res;
}
else
{
lean_object* v_a_5031_; 
v_a_5031_ = lean_ctor_get(v_x_5015_, 0);
lean_inc(v_a_5031_);
lean_dec_ref_known(v_x_5015_, 1);
if (lean_obj_tag(v_a_5031_) == 0)
{
lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; lean_object* v___x_5036_; lean_object* v___x_5037_; uint8_t v_tag_5038_; 
lean_dec_ref_known(v_a_5031_, 0);
lean_dec_ref(v_a_5014_);
v___x_5032_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1);
v___x_5033_ = l_Lean_LocalDecl_userName(v_a_5013_);
v___x_5034_ = l_Lean_MessageData_ofName(v___x_5033_);
v___x_5035_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5035_, 0, v___x_5032_);
lean_ctor_set(v___x_5035_, 1, v___x_5034_);
v___x_5036_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__5, &l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__5_once, _init_l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__5);
v___x_5037_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5037_, 0, v___x_5035_);
lean_ctor_set(v___x_5037_, 1, v___x_5036_);
v_tag_5038_ = 0;
struct lean_results_1 _res = {v___x_5037_, v_tag_5038_};
return _res;
}
else
{
lean_object* v_e_x27_5039_; lean_object* v___x_5040_; lean_object* v___x_5041_; lean_object* v___x_5042_; lean_object* v___x_5043_; lean_object* v___x_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; uint8_t v_tag_5052_; 
v_e_x27_5039_ = lean_ctor_get(v_a_5031_, 0);
lean_inc_ref(v_e_x27_5039_);
lean_dec_ref_known(v_a_5031_, 2);
v___x_5040_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___closed__1);
v___x_5041_ = l_Lean_LocalDecl_userName(v_a_5013_);
v___x_5042_ = l_Lean_MessageData_ofName(v___x_5041_);
v___x_5043_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5043_, 0, v___x_5040_);
lean_ctor_set(v___x_5043_, 1, v___x_5042_);
v___x_5044_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__9);
v___x_5045_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5045_, 0, v___x_5043_);
lean_ctor_set(v___x_5045_, 1, v___x_5044_);
v___x_5046_ = l_Lean_indentExpr(v_a_5014_);
v___x_5047_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5047_, 0, v___x_5045_);
lean_ctor_set(v___x_5047_, 1, v___x_5046_);
v___x_5048_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_5049_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5049_, 0, v___x_5047_);
lean_ctor_set(v___x_5049_, 1, v___x_5048_);
v___x_5050_ = l_Lean_indentExpr(v_e_x27_5039_);
v___x_5051_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5051_, 0, v___x_5049_);
lean_ctor_set(v___x_5051_, 1, v___x_5050_);
v_tag_5052_ = 0;
struct lean_results_1 _res = {v___x_5051_, v_tag_5052_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___boxed(lean_object* v_a_5053_, lean_object* v_a_5054_, lean_object* v_x_5055_, lean_object* v___y_5056_, lean_object* v___y_5057_, lean_object* v___y_5058_, lean_object* v___y_5059_, lean_object* v___y_5060_){
_start:
{
lean_object* v_res_5061_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2(v_a_5053_, v_a_5054_, v_x_5055_, v___y_5056_, v___y_5057_, v___y_5058_, v___y_5059_);
v_res_5061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5061_, 0, _res.v0);
}
lean_dec(v___y_5059_);
lean_dec_ref(v___y_5058_);
lean_dec(v___y_5057_);
lean_dec_ref(v___y_5056_);
lean_dec_ref(v_a_5053_);
return v_res_5061_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1___redArg(lean_object* v_mvarId_5062_, lean_object* v_val_5063_, lean_object* v___y_5064_){
_start:
{
lean_object* v___x_5066_; lean_object* v_mctx_5067_; lean_object* v_cache_5068_; lean_object* v_zetaDeltaFVarIds_5069_; lean_object* v_postponed_5070_; lean_object* v_diag_5071_; lean_object* v___x_5073_; uint8_t v_isShared_5074_; uint8_t v_isSharedCheck_5100_; 
v___x_5066_ = lean_st_ref_take(v___y_5064_);
v_mctx_5067_ = lean_ctor_get(v___x_5066_, 0);
v_cache_5068_ = lean_ctor_get(v___x_5066_, 1);
v_zetaDeltaFVarIds_5069_ = lean_ctor_get(v___x_5066_, 2);
v_postponed_5070_ = lean_ctor_get(v___x_5066_, 3);
v_diag_5071_ = lean_ctor_get(v___x_5066_, 4);
v_isSharedCheck_5100_ = !lean_is_exclusive(v___x_5066_);
if (v_isSharedCheck_5100_ == 0)
{
v___x_5073_ = v___x_5066_;
v_isShared_5074_ = v_isSharedCheck_5100_;
goto v_resetjp_5072_;
}
else
{
lean_inc(v_diag_5071_);
lean_inc(v_postponed_5070_);
lean_inc(v_zetaDeltaFVarIds_5069_);
lean_inc(v_cache_5068_);
lean_inc(v_mctx_5067_);
lean_dec(v___x_5066_);
v___x_5073_ = lean_box(0);
v_isShared_5074_ = v_isSharedCheck_5100_;
goto v_resetjp_5072_;
}
v_resetjp_5072_:
{
lean_object* v_depth_5075_; lean_object* v_levelAssignDepth_5076_; lean_object* v_lmvarCounter_5077_; lean_object* v_mvarCounter_5078_; lean_object* v_lDecls_5079_; lean_object* v_decls_5080_; lean_object* v_userNames_5081_; lean_object* v_lAssignment_5082_; lean_object* v_eAssignment_5083_; lean_object* v_dAssignment_5084_; lean_object* v_instanceTypedMVars_5085_; lean_object* v___x_5087_; uint8_t v_isShared_5088_; uint8_t v_isSharedCheck_5099_; 
v_depth_5075_ = lean_ctor_get(v_mctx_5067_, 0);
v_levelAssignDepth_5076_ = lean_ctor_get(v_mctx_5067_, 1);
v_lmvarCounter_5077_ = lean_ctor_get(v_mctx_5067_, 2);
v_mvarCounter_5078_ = lean_ctor_get(v_mctx_5067_, 3);
v_lDecls_5079_ = lean_ctor_get(v_mctx_5067_, 4);
v_decls_5080_ = lean_ctor_get(v_mctx_5067_, 5);
v_userNames_5081_ = lean_ctor_get(v_mctx_5067_, 6);
v_lAssignment_5082_ = lean_ctor_get(v_mctx_5067_, 7);
v_eAssignment_5083_ = lean_ctor_get(v_mctx_5067_, 8);
v_dAssignment_5084_ = lean_ctor_get(v_mctx_5067_, 9);
v_instanceTypedMVars_5085_ = lean_ctor_get(v_mctx_5067_, 10);
v_isSharedCheck_5099_ = !lean_is_exclusive(v_mctx_5067_);
if (v_isSharedCheck_5099_ == 0)
{
v___x_5087_ = v_mctx_5067_;
v_isShared_5088_ = v_isSharedCheck_5099_;
goto v_resetjp_5086_;
}
else
{
lean_inc(v_instanceTypedMVars_5085_);
lean_inc(v_dAssignment_5084_);
lean_inc(v_eAssignment_5083_);
lean_inc(v_lAssignment_5082_);
lean_inc(v_userNames_5081_);
lean_inc(v_decls_5080_);
lean_inc(v_lDecls_5079_);
lean_inc(v_mvarCounter_5078_);
lean_inc(v_lmvarCounter_5077_);
lean_inc(v_levelAssignDepth_5076_);
lean_inc(v_depth_5075_);
lean_dec(v_mctx_5067_);
v___x_5087_ = lean_box(0);
v_isShared_5088_ = v_isSharedCheck_5099_;
goto v_resetjp_5086_;
}
v_resetjp_5086_:
{
lean_object* v___x_5089_; lean_object* v___x_5090_; lean_object* v___x_5092_; 
v___x_5089_ = lean_box(0);
v___x_5090_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0_spec__0___redArg(v_eAssignment_5083_, v_mvarId_5062_, v_val_5063_);
if (v_isShared_5088_ == 0)
{
lean_ctor_set(v___x_5087_, 8, v___x_5090_);
v___x_5092_ = v___x_5087_;
goto v_reusejp_5091_;
}
else
{
lean_object* v_reuseFailAlloc_5098_; 
v_reuseFailAlloc_5098_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_5098_, 0, v_depth_5075_);
lean_ctor_set(v_reuseFailAlloc_5098_, 1, v_levelAssignDepth_5076_);
lean_ctor_set(v_reuseFailAlloc_5098_, 2, v_lmvarCounter_5077_);
lean_ctor_set(v_reuseFailAlloc_5098_, 3, v_mvarCounter_5078_);
lean_ctor_set(v_reuseFailAlloc_5098_, 4, v_lDecls_5079_);
lean_ctor_set(v_reuseFailAlloc_5098_, 5, v_decls_5080_);
lean_ctor_set(v_reuseFailAlloc_5098_, 6, v_userNames_5081_);
lean_ctor_set(v_reuseFailAlloc_5098_, 7, v_lAssignment_5082_);
lean_ctor_set(v_reuseFailAlloc_5098_, 8, v___x_5090_);
lean_ctor_set(v_reuseFailAlloc_5098_, 9, v_dAssignment_5084_);
lean_ctor_set(v_reuseFailAlloc_5098_, 10, v_instanceTypedMVars_5085_);
v___x_5092_ = v_reuseFailAlloc_5098_;
goto v_reusejp_5091_;
}
v_reusejp_5091_:
{
lean_object* v___x_5094_; 
if (v_isShared_5074_ == 0)
{
lean_ctor_set(v___x_5073_, 0, v___x_5092_);
v___x_5094_ = v___x_5073_;
goto v_reusejp_5093_;
}
else
{
lean_object* v_reuseFailAlloc_5097_; 
v_reuseFailAlloc_5097_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5097_, 0, v___x_5092_);
lean_ctor_set(v_reuseFailAlloc_5097_, 1, v_cache_5068_);
lean_ctor_set(v_reuseFailAlloc_5097_, 2, v_zetaDeltaFVarIds_5069_);
lean_ctor_set(v_reuseFailAlloc_5097_, 3, v_postponed_5070_);
lean_ctor_set(v_reuseFailAlloc_5097_, 4, v_diag_5071_);
v___x_5094_ = v_reuseFailAlloc_5097_;
goto v_reusejp_5093_;
}
v_reusejp_5093_:
{
lean_object* v___x_5095_; uint8_t v_tag_5096_; 
v___x_5095_ = lean_st_ref_put(v___y_5064_, v___x_5094_);
v_tag_5096_ = 0;
struct lean_results_1 _res = {v___x_5089_, v_tag_5096_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1___redArg___boxed(lean_object* v_mvarId_5101_, lean_object* v_val_5102_, lean_object* v___y_5103_, lean_object* v___y_5104_){
_start:
{
lean_object* v_res_5105_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1___redArg(v_mvarId_5101_, v_val_5102_, v___y_5103_);
v_res_5105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5105_, 0, _res.v0);
}
lean_dec(v___y_5103_);
return v_res_5105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__6(lean_object* v_fvarId_5106_, lean_object* v_mvarId_5107_, lean_object* v___y_5108_, lean_object* v___y_5109_, lean_object* v___y_5110_, lean_object* v___y_5111_){
_start:
{
lean_object* v___y_5113_; uint8_t v___y_5114_; 
lean_inc(v_fvarId_5106_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_5106_, v___y_5108_, v___y_5110_, v___y_5111_);
v___y_5113_ = _res.v0;
v___y_5114_ = _res.v1;
}
if (v___y_5114_ == 0)
{
lean_object* v___y_5116_; lean_object* v___x_5155_; lean_object* v___y_5156_; uint8_t v___y_5157_; lean_object* v_toCold_5158_; lean_object* v_options_5159_; lean_object* v_inheritedTraceOptions_5160_; uint8_t v_hasTrace_5161_; lean_object* v___x_5162_; lean_object* v___x_5163_; lean_object* v___x_5164_; lean_object* v___x_5165_; lean_object* v___x_5166_; 
v___x_5155_ = l_Lean_LocalDecl_type(v___y_5113_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__2___redArg(v___x_5155_, v___y_5109_);
v___y_5156_ = _res.v0;
v___y_5157_ = _res.v1;
}
v_toCold_5158_ = lean_ctor_get(v___y_5110_, 0);
v_options_5159_ = lean_ctor_get(v_toCold_5158_, 2);
v_inheritedTraceOptions_5160_ = lean_ctor_get(v_toCold_5158_, 11);
v_hasTrace_5161_ = lean_ctor_get_uint8(v_options_5159_, sizeof(void*)*1);
v___x_5162_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5110_);
v___x_5163_ = l_Lean_Meta_Tactic_Cbv_cbv_maxSteps;
v___x_5164_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v___x_5162_, v___x_5163_);
lean_dec_ref(v___x_5162_);
v___x_5165_ = lean_unsigned_to_nat(2u);
v___x_5166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5166_, 0, v___x_5164_);
lean_ctor_set(v___x_5166_, 1, v___x_5165_);
if (v_hasTrace_5161_ == 0)
{
lean_object* v___y_5167_; uint8_t v___y_5168_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v___y_5156_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___y_5167_ = _res.v0;
v___y_5168_ = _res.v1;
}
if (v___y_5168_ == 0)
{
lean_object* v___f_5169_; lean_object* v___x_5170_; lean_object* v___x_5171_; 
v___f_5169_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__1___boxed), 9, 2);
lean_closure_set(v___f_5169_, 0, v___y_5167_);
lean_closure_set(v___f_5169_, 1, v___x_5166_);
v___x_5170_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___boxed), 9, 2);
lean_closure_set(v___x_5170_, 0, lean_box(0));
lean_closure_set(v___x_5170_, 1, v___f_5169_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymM_run___redArg(v___x_5170_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___x_5171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5171_, 0, _res.v0);
}
v___y_5116_ = v___x_5171_;
goto v___jp_5115_;
}
else
{
uint8_t v_tag_5172_; 
lean_dec_ref_known(v___x_5166_, 2);
lean_dec(v___y_5113_);
lean_dec(v_mvarId_5107_);
lean_dec(v_fvarId_5106_);
v_tag_5172_ = 1;
struct lean_results_1 _res = {v___y_5167_, v_tag_5172_};
return _res;
}
}
else
{
lean_object* v___f_5173_; lean_object* v___x_5174_; lean_object* v___x_5175_; lean_object* v___x_5176_; uint8_t v___x_5177_; lean_object* v___y_5179_; lean_object* v___y_5180_; lean_object* v_a_5181_; lean_object* v___y_5194_; lean_object* v___y_5195_; lean_object* v_a_5196_; lean_object* v___y_5199_; lean_object* v___y_5200_; lean_object* v_a_5201_; lean_object* v___y_5211_; lean_object* v___y_5212_; lean_object* v_a_5213_; 
lean_inc(v___y_5156_);
lean_inc(v___y_5113_);
v___f_5173_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__2___boxed), 8, 2);
lean_closure_set(v___f_5173_, 0, v___y_5113_);
lean_closure_set(v___f_5173_, 1, v___y_5156_);
v___x_5174_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0));
v___x_5175_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__0));
v___x_5176_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1);
v___x_5177_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5160_, v_options_5159_, v___x_5176_);
if (v___x_5177_ == 0)
{
lean_object* v___x_5236_; uint8_t v___x_5237_; 
v___x_5236_ = l_Lean_trace_profiler;
v___x_5237_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_options_5159_, v___x_5236_);
if (v___x_5237_ == 0)
{
lean_object* v___y_5238_; uint8_t v___y_5239_; 
lean_dec_ref(v___f_5173_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v___y_5156_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___y_5238_ = _res.v0;
v___y_5239_ = _res.v1;
}
if (v___y_5239_ == 0)
{
lean_object* v___f_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; 
v___f_5240_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__1___boxed), 9, 2);
lean_closure_set(v___f_5240_, 0, v___y_5238_);
lean_closure_set(v___f_5240_, 1, v___x_5166_);
v___x_5241_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___boxed), 9, 2);
lean_closure_set(v___x_5241_, 0, lean_box(0));
lean_closure_set(v___x_5241_, 1, v___f_5240_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymM_run___redArg(v___x_5241_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___x_5242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5242_, 0, _res.v0);
}
v___y_5116_ = v___x_5242_;
goto v___jp_5115_;
}
else
{
uint8_t v_tag_5243_; 
lean_dec_ref_known(v___x_5166_, 2);
lean_dec(v___y_5113_);
lean_dec(v_mvarId_5107_);
lean_dec(v_fvarId_5106_);
v_tag_5243_ = 1;
struct lean_results_1 _res = {v___y_5238_, v_tag_5243_};
return _res;
}
}
else
{
goto v___jp_5215_;
}
}
else
{
goto v___jp_5215_;
}
v___jp_5178_:
{
lean_object* v___x_5182_; double v___x_5183_; double v___x_5184_; double v___x_5185_; double v___x_5186_; double v___x_5187_; lean_object* v___x_5188_; lean_object* v___x_5189_; lean_object* v___x_5190_; lean_object* v___x_5191_; lean_object* v___x_5192_; 
v___x_5182_ = lean_io_mono_nanos_now();
v___x_5183_ = lean_float_of_nat(v___y_5179_);
lean_dec(v___y_5179_);
v___x_5184_ = lean_float_of_bits(4741671816366391296ULL);
v___x_5185_ = lean_float_div(v___x_5183_, v___x_5184_);
v___x_5186_ = lean_float_of_nat(v___x_5182_);
lean_dec(v___x_5182_);
v___x_5187_ = lean_float_div(v___x_5186_, v___x_5184_);
v___x_5188_ = lean_box_float(v___x_5185_);
v___x_5189_ = lean_box_float(v___x_5187_);
v___x_5190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5190_, 0, v___x_5188_);
lean_ctor_set(v___x_5190_, 1, v___x_5189_);
v___x_5191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5191_, 0, v_a_5181_);
lean_ctor_set(v___x_5191_, 1, v___x_5190_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1(v___x_5174_, v_hasTrace_5161_, v___x_5175_, v_options_5159_, v___x_5177_, v___y_5180_, v___f_5173_, v___x_5191_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___x_5192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5192_, 0, _res.v0);
}
v___y_5116_ = v___x_5192_;
goto v___jp_5115_;
}
v___jp_5193_:
{
lean_object* v___x_5197_; 
v___x_5197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5197_, 0, v_a_5196_);
v___y_5179_ = v___y_5194_;
v___y_5180_ = v___y_5195_;
v_a_5181_ = v___x_5197_;
goto v___jp_5178_;
}
v___jp_5198_:
{
lean_object* v___x_5202_; double v___x_5203_; double v___x_5204_; lean_object* v___x_5205_; lean_object* v___x_5206_; lean_object* v___x_5207_; lean_object* v___x_5208_; lean_object* v___x_5209_; 
v___x_5202_ = lean_io_get_num_heartbeats();
v___x_5203_ = lean_float_of_nat(v___y_5199_);
lean_dec(v___y_5199_);
v___x_5204_ = lean_float_of_nat(v___x_5202_);
lean_dec(v___x_5202_);
v___x_5205_ = lean_box_float(v___x_5203_);
v___x_5206_ = lean_box_float(v___x_5204_);
v___x_5207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5207_, 0, v___x_5205_);
lean_ctor_set(v___x_5207_, 1, v___x_5206_);
v___x_5208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5208_, 0, v_a_5201_);
lean_ctor_set(v___x_5208_, 1, v___x_5207_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1(v___x_5174_, v_hasTrace_5161_, v___x_5175_, v_options_5159_, v___x_5177_, v___y_5200_, v___f_5173_, v___x_5208_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___x_5209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5209_, 0, _res.v0);
}
v___y_5116_ = v___x_5209_;
goto v___jp_5115_;
}
v___jp_5210_:
{
lean_object* v___x_5214_; 
v___x_5214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5214_, 0, v_a_5213_);
v___y_5199_ = v___y_5211_;
v___y_5200_ = v___y_5212_;
v_a_5201_ = v___x_5214_;
goto v___jp_5198_;
}
v___jp_5215_:
{
lean_object* v___y_5216_; uint8_t v___y_5217_; lean_object* v___x_5218_; uint8_t v___x_5219_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0___redArg(v___y_5111_);
v___y_5216_ = _res.v0;
v___y_5217_ = _res.v1;
}
v___x_5218_ = l_Lean_trace_profiler_useHeartbeats;
v___x_5219_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_options_5159_, v___x_5218_);
if (v___x_5219_ == 0)
{
lean_object* v___x_5220_; lean_object* v___y_5221_; uint8_t v___y_5222_; 
v___x_5220_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v___y_5156_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___y_5221_ = _res.v0;
v___y_5222_ = _res.v1;
}
if (v___y_5222_ == 0)
{
lean_object* v___f_5223_; lean_object* v___x_5224_; lean_object* v___y_5225_; uint8_t v___y_5226_; 
v___f_5223_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__1___boxed), 9, 2);
lean_closure_set(v___f_5223_, 0, v___y_5221_);
lean_closure_set(v___f_5223_, 1, v___x_5166_);
v___x_5224_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___boxed), 9, 2);
lean_closure_set(v___x_5224_, 0, lean_box(0));
lean_closure_set(v___x_5224_, 1, v___f_5223_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymM_run___redArg(v___x_5224_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___y_5225_ = _res.v0;
v___y_5226_ = _res.v1;
}
if (v___y_5226_ == 0)
{
lean_object* v___x_5227_; 
v___x_5227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5227_, 0, v___y_5225_);
v___y_5179_ = v___x_5220_;
v___y_5180_ = v___y_5216_;
v_a_5181_ = v___x_5227_;
goto v___jp_5178_;
}
else
{
v___y_5194_ = v___x_5220_;
v___y_5195_ = v___y_5216_;
v_a_5196_ = v___y_5225_;
goto v___jp_5193_;
}
}
else
{
lean_dec_ref_known(v___x_5166_, 2);
v___y_5194_ = v___x_5220_;
v___y_5195_ = v___y_5216_;
v_a_5196_ = v___y_5221_;
goto v___jp_5193_;
}
}
else
{
lean_object* v___x_5228_; lean_object* v___y_5229_; uint8_t v___y_5230_; 
v___x_5228_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v___y_5156_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___y_5229_ = _res.v0;
v___y_5230_ = _res.v1;
}
if (v___y_5230_ == 0)
{
lean_object* v___f_5231_; lean_object* v___x_5232_; lean_object* v___y_5233_; uint8_t v___y_5234_; 
v___f_5231_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__1___boxed), 9, 2);
lean_closure_set(v___f_5231_, 0, v___y_5229_);
lean_closure_set(v___f_5231_, 1, v___x_5166_);
v___x_5232_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withoutShareCommonChecks___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore_spec__0___boxed), 9, 2);
lean_closure_set(v___x_5232_, 0, lean_box(0));
lean_closure_set(v___x_5232_, 1, v___f_5231_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymM_run___redArg(v___x_5232_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___y_5233_ = _res.v0;
v___y_5234_ = _res.v1;
}
if (v___y_5234_ == 0)
{
lean_object* v___x_5235_; 
v___x_5235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5235_, 0, v___y_5233_);
v___y_5199_ = v___x_5228_;
v___y_5200_ = v___y_5216_;
v_a_5201_ = v___x_5235_;
goto v___jp_5198_;
}
else
{
v___y_5211_ = v___x_5228_;
v___y_5212_ = v___y_5216_;
v_a_5213_ = v___y_5233_;
goto v___jp_5210_;
}
}
else
{
lean_dec_ref_known(v___x_5166_, 2);
v___y_5211_ = v___x_5228_;
v___y_5212_ = v___y_5216_;
v_a_5213_ = v___y_5229_;
goto v___jp_5210_;
}
}
}
}
v___jp_5115_:
{
if (lean_ptr_tag(v___y_5116_) == 0)
{
lean_object* v_a_5117_; lean_object* v___x_5119_; uint8_t v_isShared_5120_; uint8_t v_isSharedCheck_5152_; 
v_a_5117_ = lean_ctor_get(v___y_5116_, 0);
v_isSharedCheck_5152_ = !lean_is_exclusive(v___y_5116_);
if (v_isSharedCheck_5152_ == 0)
{
v___x_5119_ = v___y_5116_;
v_isShared_5120_ = v_isSharedCheck_5152_;
goto v_resetjp_5118_;
}
else
{
lean_inc(v_a_5117_);
lean_dec(v___y_5116_);
v___x_5119_ = lean_box(0);
v_isShared_5120_ = v_isSharedCheck_5152_;
goto v_resetjp_5118_;
}
v_resetjp_5118_:
{
if (lean_obj_tag(v_a_5117_) == 0)
{
lean_object* v___x_5122_; 
lean_dec_ref_known(v_a_5117_, 0);
lean_dec(v___y_5113_);
lean_dec(v_fvarId_5106_);
if (v_isShared_5120_ == 0)
{
lean_ctor_set_tag(v___x_5119_, 1);
lean_ctor_set(v___x_5119_, 0, v_mvarId_5107_);
v___x_5122_ = v___x_5119_;
goto v_reusejp_5121_;
}
else
{
lean_object* v_reuseFailAlloc_5124_; 
v_reuseFailAlloc_5124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5124_, 0, v_mvarId_5107_);
v___x_5122_ = v_reuseFailAlloc_5124_;
goto v_reusejp_5121_;
}
v_reusejp_5121_:
{
uint8_t v_tag_5123_; 
v_tag_5123_ = 0;
struct lean_results_1 _res = {v___x_5122_, v_tag_5123_};
return _res;
}
}
else
{
lean_object* v_e_x27_5125_; lean_object* v_proof_5126_; uint8_t v___x_5127_; 
v_e_x27_5125_ = lean_ctor_get(v_a_5117_, 0);
lean_inc_ref(v_e_x27_5125_);
v_proof_5126_ = lean_ctor_get(v_a_5117_, 1);
lean_inc_ref(v_proof_5126_);
lean_dec_ref_known(v_a_5117_, 2);
v___x_5127_ = l_Lean_Expr_isFalse(v_e_x27_5125_);
if (v___x_5127_ == 0)
{
lean_object* v___x_5128_; lean_object* v___f_5129_; lean_object* v___y_5130_; uint8_t v___y_5131_; 
lean_dec(v___y_5113_);
lean_inc(v_fvarId_5106_);
v___x_5128_ = l_Lean_mkFVar(v_fvarId_5106_);
lean_inc(v_mvarId_5107_);
v___f_5129_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__0___boxed), 10, 5);
lean_closure_set(v___f_5129_, 0, v_proof_5126_);
lean_closure_set(v___f_5129_, 1, v___x_5128_);
lean_closure_set(v___f_5129_, 2, v_e_x27_5125_);
lean_closure_set(v___f_5129_, 3, v_mvarId_5107_);
lean_closure_set(v___f_5129_, 4, v_fvarId_5106_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0___redArg(v_mvarId_5107_, v___f_5129_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___y_5130_ = _res.v0;
v___y_5131_ = _res.v1;
}
if (v___y_5131_ == 0)
{
lean_object* v_mvarId_5132_; lean_object* v___x_5134_; 
v_mvarId_5132_ = lean_ctor_get(v___y_5130_, 1);
lean_inc(v_mvarId_5132_);
lean_dec(v___y_5130_);
if (v_isShared_5120_ == 0)
{
lean_ctor_set_tag(v___x_5119_, 1);
lean_ctor_set(v___x_5119_, 0, v_mvarId_5132_);
v___x_5134_ = v___x_5119_;
goto v_reusejp_5133_;
}
else
{
lean_object* v_reuseFailAlloc_5136_; 
v_reuseFailAlloc_5136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5136_, 0, v_mvarId_5132_);
v___x_5134_ = v_reuseFailAlloc_5136_;
goto v_reusejp_5133_;
}
v_reusejp_5133_:
{
uint8_t v_tag_5135_; 
v_tag_5135_ = 0;
struct lean_results_1 _res = {v___x_5134_, v_tag_5135_};
return _res;
}
}
else
{
uint8_t v_tag_5137_; 
lean_del_object(v___x_5119_);
v_tag_5137_ = 1;
struct lean_results_1 _res = {v___y_5130_, v_tag_5137_};
return _res;
}
}
else
{
lean_object* v___y_5138_; uint8_t v___y_5139_; 
lean_dec_ref(v_e_x27_5125_);
lean_del_object(v___x_5119_);
lean_dec(v_fvarId_5106_);
lean_inc(v_mvarId_5107_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_5107_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___y_5138_ = _res.v0;
v___y_5139_ = _res.v1;
}
if (v___y_5139_ == 0)
{
lean_object* v___x_5140_; lean_object* v___y_5141_; uint8_t v___y_5142_; 
v___x_5140_ = l_Lean_LocalDecl_toExpr(v___y_5113_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqMP(v_proof_5126_, v___x_5140_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___y_5141_ = _res.v0;
v___y_5142_ = _res.v1;
}
if (v___y_5142_ == 0)
{
lean_object* v___y_5143_; uint8_t v___y_5144_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFalseElim(v___y_5138_, v___y_5141_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_);
v___y_5143_ = _res.v0;
v___y_5144_ = _res.v1;
}
if (v___y_5144_ == 0)
{
lean_object* v___y_5145_; uint8_t v___y_5146_; lean_object* v___x_5147_; uint8_t v_tag_5148_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1___redArg(v_mvarId_5107_, v___y_5143_, v___y_5109_);
v___y_5145_ = _res.v0;
v___y_5146_ = _res.v1;
}
lean_dec(v___y_5145_);
v___x_5147_ = lean_box(0);
v_tag_5148_ = 0;
struct lean_results_1 _res = {v___x_5147_, v_tag_5148_};
return _res;
}
else
{
uint8_t v_tag_5149_; 
lean_dec(v_mvarId_5107_);
v_tag_5149_ = 1;
struct lean_results_1 _res = {v___y_5143_, v_tag_5149_};
return _res;
}
}
else
{
uint8_t v_tag_5150_; 
lean_dec(v___y_5138_);
lean_dec(v_mvarId_5107_);
v_tag_5150_ = 1;
struct lean_results_1 _res = {v___y_5141_, v_tag_5150_};
return _res;
}
}
else
{
uint8_t v_tag_5151_; 
lean_dec_ref(v_proof_5126_);
lean_dec(v___y_5113_);
lean_dec(v_mvarId_5107_);
v_tag_5151_ = 1;
struct lean_results_1 _res = {v___y_5138_, v_tag_5151_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_5153_; uint8_t v_tag_5154_; 
lean_dec(v___y_5113_);
lean_dec(v_mvarId_5107_);
lean_dec(v_fvarId_5106_);
v_a_5153_ = lean_ctor_get(v___y_5116_, 0);
lean_inc(v_a_5153_);
lean_dec_ref_known(v___y_5116_, 1);
v_tag_5154_ = 1;
struct lean_results_1 _res = {v_a_5153_, v_tag_5154_};
return _res;
}
}
}
else
{
uint8_t v_tag_5244_; 
lean_dec(v_mvarId_5107_);
lean_dec(v_fvarId_5106_);
v_tag_5244_ = 1;
struct lean_results_1 _res = {v___y_5113_, v_tag_5244_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__6___boxed(lean_object* v_fvarId_5245_, lean_object* v_mvarId_5246_, lean_object* v___y_5247_, lean_object* v___y_5248_, lean_object* v___y_5249_, lean_object* v___y_5250_, lean_object* v___y_5251_){
_start:
{
lean_object* v_res_5252_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__6(v_fvarId_5245_, v_mvarId_5246_, v___y_5247_, v___y_5248_, v___y_5249_, v___y_5250_);
v_res_5252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5252_, 0, _res.v0);
}
lean_dec(v___y_5250_);
lean_dec_ref(v___y_5249_);
lean_dec(v___y_5248_);
lean_dec_ref(v___y_5247_);
return v_res_5252_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvHyp(lean_object* v_mvarId_5253_, lean_object* v_fvarId_5254_, lean_object* v_a_5255_, lean_object* v_a_5256_, lean_object* v_a_5257_, lean_object* v_a_5258_){
_start:
{
lean_object* v___f_5260_; 
lean_inc(v_mvarId_5253_);
v___f_5260_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvHyp___lam__6___boxed), 7, 2);
lean_closure_set(v___f_5260_, 0, v_fvarId_5254_);
lean_closure_set(v___f_5260_, 1, v_mvarId_5253_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__0___redArg(v_mvarId_5253_, v___f_5260_, v_a_5255_, v_a_5256_, v_a_5257_, v_a_5258_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvHyp___boxed(lean_object* v_mvarId_5263_, lean_object* v_fvarId_5264_, lean_object* v_a_5265_, lean_object* v_a_5266_, lean_object* v_a_5267_, lean_object* v_a_5268_, lean_object* v_a_5269_){
_start:
{
lean_object* v_res_5270_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvHyp(v_mvarId_5263_, v_fvarId_5264_, v_a_5265_, v_a_5266_, v_a_5267_, v_a_5268_);
v_res_5270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5270_, 0, _res.v0);
}
lean_dec(v_a_5268_);
lean_dec_ref(v_a_5267_);
lean_dec(v_a_5266_);
lean_dec_ref(v_a_5265_);
return v_res_5270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1(lean_object* v_mvarId_5271_, lean_object* v_val_5272_, lean_object* v___y_5273_, lean_object* v___y_5274_, lean_object* v___y_5275_, lean_object* v___y_5276_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1___redArg(v_mvarId_5271_, v_val_5272_, v___y_5274_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1___boxed(lean_object* v_mvarId_5280_, lean_object* v_val_5281_, lean_object* v___y_5282_, lean_object* v___y_5283_, lean_object* v___y_5284_, lean_object* v___y_5285_, lean_object* v___y_5286_){
_start:
{
lean_object* v_res_5287_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvHyp_spec__1(v_mvarId_5280_, v_val_5281_, v___y_5282_, v___y_5283_, v___y_5284_, v___y_5285_);
v_res_5287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5287_, 0, _res.v0);
}
lean_dec(v___y_5285_);
lean_dec_ref(v___y_5284_);
lean_dec(v___y_5283_);
lean_dec_ref(v___y_5282_);
return v_res_5287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoal___lam__0(lean_object* v_mvarId_5288_, lean_object* v___y_5289_, lean_object* v___y_5290_, lean_object* v___y_5291_, lean_object* v___y_5292_, lean_object* v___y_5293_, lean_object* v___y_5294_){
_start:
{
lean_object* v___y_5296_; uint8_t v___y_5297_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessMVar(v_mvarId_5288_, v___y_5289_, v___y_5290_, v___y_5291_, v___y_5292_, v___y_5293_, v___y_5294_);
v___y_5296_ = _res.v0;
v___y_5297_ = _res.v1;
}
if (v___y_5297_ == 0)
{
return l_Lean_Meta_Tactic_Cbv_cbvGoalCore(v___y_5296_, v___y_5289_, v___y_5290_, v___y_5291_, v___y_5292_, v___y_5293_, v___y_5294_);
}
else
{
uint8_t v_tag_5300_; 
v_tag_5300_ = 1;
struct lean_results_1 _res = {v___y_5296_, v_tag_5300_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoal___lam__0___boxed(lean_object* v_mvarId_5301_, lean_object* v___y_5302_, lean_object* v___y_5303_, lean_object* v___y_5304_, lean_object* v___y_5305_, lean_object* v___y_5306_, lean_object* v___y_5307_, lean_object* v___y_5308_){
_start:
{
lean_object* v_res_5309_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvGoal___lam__0(v_mvarId_5301_, v___y_5302_, v___y_5303_, v___y_5304_, v___y_5305_, v___y_5306_, v___y_5307_);
v_res_5309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5309_, 0, _res.v0);
}
lean_dec(v___y_5307_);
lean_dec_ref(v___y_5306_);
lean_dec(v___y_5305_);
lean_dec_ref(v___y_5304_);
lean_dec(v___y_5303_);
lean_dec_ref(v___y_5302_);
return v_res_5309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvGoal(lean_object* v_mvarId_5310_, lean_object* v_a_5311_, lean_object* v_a_5312_, lean_object* v_a_5313_, lean_object* v_a_5314_){
_start:
{
lean_object* v___f_5316_; 
v___f_5316_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvGoal___lam__0___boxed), 8, 1);
lean_closure_set(v___f_5316_, 0, v_mvarId_5310_);
return l_Lean_Meta_Sym_SymM_run___redArg(v___f_5316_, v_a_5311_, v_a_5312_, v_a_5313_, v_a_5314_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvGoal___boxed(lean_object* v_mvarId_5319_, lean_object* v_a_5320_, lean_object* v_a_5321_, lean_object* v_a_5322_, lean_object* v_a_5323_, lean_object* v_a_5324_){
_start:
{
lean_object* v_res_5325_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvGoal(v_mvarId_5319_, v_a_5320_, v_a_5321_, v_a_5322_, v_a_5323_);
v_res_5325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5325_, 0, _res.v0);
}
lean_dec(v_a_5323_);
lean_dec_ref(v_a_5322_);
lean_dec(v_a_5321_);
lean_dec_ref(v_a_5320_);
return v_res_5325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__0(lean_object* v_a_5326_, uint8_t v___x_5327_, lean_object* v___y_5328_, lean_object* v___y_5329_, lean_object* v___y_5330_, lean_object* v___y_5331_, lean_object* v___y_5332_, lean_object* v___y_5333_){
_start:
{
return l_Lean_MVarId_refl(v_a_5326_, v___x_5327_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__0___boxed(lean_object* v_a_5337_, lean_object* v___x_5338_, lean_object* v___y_5339_, lean_object* v___y_5340_, lean_object* v___y_5341_, lean_object* v___y_5342_, lean_object* v___y_5343_, lean_object* v___y_5344_, lean_object* v___y_5345_){
_start:
{
uint8_t v___x_21466__boxed_5346_; lean_object* v_res_5347_; 
v___x_21466__boxed_5346_ = lean_unbox(v___x_5338_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__0(v_a_5337_, v___x_21466__boxed_5346_, v___y_5339_, v___y_5340_, v___y_5341_, v___y_5342_, v___y_5343_, v___y_5344_);
v_res_5347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5347_, 0, _res.v0);
}
lean_dec(v___y_5344_);
lean_dec_ref(v___y_5343_);
lean_dec(v___y_5342_);
lean_dec_ref(v___y_5341_);
lean_dec(v___y_5340_);
lean_dec_ref(v___y_5339_);
return v_res_5347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1___redArg(lean_object* v_cls_5348_, lean_object* v_msg_5349_, lean_object* v___y_5350_, lean_object* v___y_5351_, lean_object* v___y_5352_, lean_object* v___y_5353_){
_start:
{
lean_object* v_ref_5355_; lean_object* v___y_5356_; uint8_t v___y_5357_; lean_object* v___x_5358_; lean_object* v_traceState_5359_; lean_object* v_env_5360_; lean_object* v_nextMacroScope_5361_; lean_object* v_ngen_5362_; lean_object* v_auxDeclNGen_5363_; lean_object* v_cache_5364_; lean_object* v_recordedDeps_5365_; lean_object* v_messages_5366_; lean_object* v_infoState_5367_; lean_object* v_snapshotTasks_5368_; lean_object* v___x_5370_; uint8_t v_isShared_5371_; uint8_t v_isSharedCheck_5396_; 
v_ref_5355_ = lean_ctor_get(v___y_5352_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0(v_msg_5349_, v___y_5350_, v___y_5351_, v___y_5352_, v___y_5353_);
v___y_5356_ = _res.v0;
v___y_5357_ = _res.v1;
}
v___x_5358_ = lean_st_ref_take(v___y_5353_);
v_traceState_5359_ = lean_ctor_get(v___x_5358_, 4);
v_env_5360_ = lean_ctor_get(v___x_5358_, 0);
v_nextMacroScope_5361_ = lean_ctor_get(v___x_5358_, 1);
v_ngen_5362_ = lean_ctor_get(v___x_5358_, 2);
v_auxDeclNGen_5363_ = lean_ctor_get(v___x_5358_, 3);
v_cache_5364_ = lean_ctor_get(v___x_5358_, 5);
v_recordedDeps_5365_ = lean_ctor_get(v___x_5358_, 6);
v_messages_5366_ = lean_ctor_get(v___x_5358_, 7);
v_infoState_5367_ = lean_ctor_get(v___x_5358_, 8);
v_snapshotTasks_5368_ = lean_ctor_get(v___x_5358_, 9);
v_isSharedCheck_5396_ = !lean_is_exclusive(v___x_5358_);
if (v_isSharedCheck_5396_ == 0)
{
v___x_5370_ = v___x_5358_;
v_isShared_5371_ = v_isSharedCheck_5396_;
goto v_resetjp_5369_;
}
else
{
lean_inc(v_snapshotTasks_5368_);
lean_inc(v_infoState_5367_);
lean_inc(v_messages_5366_);
lean_inc(v_recordedDeps_5365_);
lean_inc(v_cache_5364_);
lean_inc(v_traceState_5359_);
lean_inc(v_auxDeclNGen_5363_);
lean_inc(v_ngen_5362_);
lean_inc(v_nextMacroScope_5361_);
lean_inc(v_env_5360_);
lean_dec(v___x_5358_);
v___x_5370_ = lean_box(0);
v_isShared_5371_ = v_isSharedCheck_5396_;
goto v_resetjp_5369_;
}
v_resetjp_5369_:
{
uint64_t v_tid_5372_; lean_object* v_traces_5373_; lean_object* v___x_5375_; uint8_t v_isShared_5376_; uint8_t v_isSharedCheck_5395_; 
v_tid_5372_ = lean_ctor_get_uint64(v_traceState_5359_, sizeof(void*)*1);
v_traces_5373_ = lean_ctor_get(v_traceState_5359_, 0);
v_isSharedCheck_5395_ = !lean_is_exclusive(v_traceState_5359_);
if (v_isSharedCheck_5395_ == 0)
{
v___x_5375_ = v_traceState_5359_;
v_isShared_5376_ = v_isSharedCheck_5395_;
goto v_resetjp_5374_;
}
else
{
lean_inc(v_traces_5373_);
lean_dec(v_traceState_5359_);
v___x_5375_ = lean_box(0);
v_isShared_5376_ = v_isSharedCheck_5395_;
goto v_resetjp_5374_;
}
v_resetjp_5374_:
{
lean_object* v___x_5377_; lean_object* v___x_5378_; double v___x_5379_; uint8_t v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5388_; 
v___x_5377_ = lean_box(0);
v___x_5378_ = lean_box(0);
v___x_5379_ = lean_float_of_bits(0ULL);
v___x_5380_ = 0;
v___x_5381_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__0));
v___x_5382_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5382_, 0, v_cls_5348_);
lean_ctor_set(v___x_5382_, 1, v___x_5378_);
lean_ctor_set(v___x_5382_, 2, v___x_5381_);
lean_ctor_set_float(v___x_5382_, sizeof(void*)*3, v___x_5379_);
lean_ctor_set_float(v___x_5382_, sizeof(void*)*3 + 8, v___x_5379_);
lean_ctor_set_uint8(v___x_5382_, sizeof(void*)*3 + 16, v___x_5380_);
v___x_5383_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__1));
v___x_5384_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_5384_, 0, v___x_5382_);
lean_ctor_set(v___x_5384_, 1, v___y_5356_);
lean_ctor_set(v___x_5384_, 2, v___x_5383_);
lean_inc(v_ref_5355_);
v___x_5385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5385_, 0, v_ref_5355_);
lean_ctor_set(v___x_5385_, 1, v___x_5384_);
v___x_5386_ = l_Lean_PersistentArray_push___redArg(v_traces_5373_, v___x_5385_);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 0, v___x_5386_);
v___x_5388_ = v___x_5375_;
goto v_reusejp_5387_;
}
else
{
lean_object* v_reuseFailAlloc_5394_; 
v_reuseFailAlloc_5394_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5394_, 0, v___x_5386_);
lean_ctor_set_uint64(v_reuseFailAlloc_5394_, sizeof(void*)*1, v_tid_5372_);
v___x_5388_ = v_reuseFailAlloc_5394_;
goto v_reusejp_5387_;
}
v_reusejp_5387_:
{
lean_object* v___x_5390_; 
if (v_isShared_5371_ == 0)
{
lean_ctor_set(v___x_5370_, 4, v___x_5388_);
v___x_5390_ = v___x_5370_;
goto v_reusejp_5389_;
}
else
{
lean_object* v_reuseFailAlloc_5393_; 
v_reuseFailAlloc_5393_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5393_, 0, v_env_5360_);
lean_ctor_set(v_reuseFailAlloc_5393_, 1, v_nextMacroScope_5361_);
lean_ctor_set(v_reuseFailAlloc_5393_, 2, v_ngen_5362_);
lean_ctor_set(v_reuseFailAlloc_5393_, 3, v_auxDeclNGen_5363_);
lean_ctor_set(v_reuseFailAlloc_5393_, 4, v___x_5388_);
lean_ctor_set(v_reuseFailAlloc_5393_, 5, v_cache_5364_);
lean_ctor_set(v_reuseFailAlloc_5393_, 6, v_recordedDeps_5365_);
lean_ctor_set(v_reuseFailAlloc_5393_, 7, v_messages_5366_);
lean_ctor_set(v_reuseFailAlloc_5393_, 8, v_infoState_5367_);
lean_ctor_set(v_reuseFailAlloc_5393_, 9, v_snapshotTasks_5368_);
v___x_5390_ = v_reuseFailAlloc_5393_;
goto v_reusejp_5389_;
}
v_reusejp_5389_:
{
lean_object* v___x_5391_; uint8_t v_tag_5392_; 
v___x_5391_ = lean_st_ref_put(v___y_5353_, v___x_5390_);
v_tag_5392_ = 0;
struct lean_results_1 _res = {v___x_5377_, v_tag_5392_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1___redArg___boxed(lean_object* v_cls_5397_, lean_object* v_msg_5398_, lean_object* v___y_5399_, lean_object* v___y_5400_, lean_object* v___y_5401_, lean_object* v___y_5402_, lean_object* v___y_5403_){
_start:
{
lean_object* v_res_5404_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1___redArg(v_cls_5397_, v_msg_5398_, v___y_5399_, v___y_5400_, v___y_5401_, v___y_5402_);
v_res_5404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5404_, 0, _res.v0);
}
lean_dec(v___y_5402_);
lean_dec_ref(v___y_5401_);
lean_dec(v___y_5400_);
lean_dec_ref(v___y_5399_);
return v_res_5404_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(lean_object* v_msg_5405_, lean_object* v___y_5406_, lean_object* v___y_5407_, lean_object* v___y_5408_, lean_object* v___y_5409_){
_start:
{
lean_object* v_ref_5411_; lean_object* v___y_5412_; uint8_t v___y_5413_; lean_object* v___x_5414_; uint8_t v_tag_5415_; 
v_ref_5411_ = lean_ctor_get(v___y_5408_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0_spec__0(v_msg_5405_, v___y_5406_, v___y_5407_, v___y_5408_, v___y_5409_);
v___y_5412_ = _res.v0;
v___y_5413_ = _res.v1;
}
lean_inc(v_ref_5411_);
v___x_5414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5414_, 0, v_ref_5411_);
lean_ctor_set(v___x_5414_, 1, v___y_5412_);
v_tag_5415_ = 1;
struct lean_results_1 _res = {v___x_5414_, v_tag_5415_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg___boxed(lean_object* v_msg_5416_, lean_object* v___y_5417_, lean_object* v___y_5418_, lean_object* v___y_5419_, lean_object* v___y_5420_, lean_object* v___y_5421_){
_start:
{
lean_object* v_res_5422_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(v_msg_5416_, v___y_5417_, v___y_5418_, v___y_5419_, v___y_5420_);
v_res_5422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5422_, 0, _res.v0);
}
lean_dec(v___y_5420_);
lean_dec_ref(v___y_5419_);
lean_dec(v___y_5418_);
lean_dec_ref(v___y_5417_);
return v_res_5422_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1(void){
_start:
{
lean_object* v___x_5424_; lean_object* v___x_5425_; 
v___x_5424_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__0));
v___x_5425_ = l_Lean_stringToMessageData(v___x_5424_);
return v___x_5425_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3(void){
_start:
{
lean_object* v___x_5427_; lean_object* v___x_5428_; 
v___x_5427_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__2));
v___x_5428_ = l_Lean_stringToMessageData(v___x_5427_);
return v___x_5428_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7(void){
_start:
{
lean_object* v___x_5433_; lean_object* v___x_5434_; 
v___x_5433_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__6));
v___x_5434_ = l_Lean_stringToMessageData(v___x_5433_);
return v___x_5434_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9(void){
_start:
{
lean_object* v___x_5436_; lean_object* v___x_5437_; 
v___x_5436_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__8));
v___x_5437_ = l_Lean_stringToMessageData(v___x_5436_);
return v___x_5437_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1(lean_object* v_m_5438_, lean_object* v___x_5439_, lean_object* v_cls_5440_, lean_object* v___y_5441_, lean_object* v___y_5442_, lean_object* v___y_5443_, lean_object* v___y_5444_, lean_object* v___y_5445_, lean_object* v___y_5446_){
_start:
{
lean_object* v_e_5449_; lean_object* v_onTrue_5450_; lean_object* v___y_5451_; lean_object* v___y_5452_; lean_object* v___y_5453_; lean_object* v___y_5454_; lean_object* v___y_5455_; lean_object* v___y_5456_; lean_object* v___y_5474_; uint8_t v___y_5475_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessMVar(v_m_5438_, v___y_5441_, v___y_5442_, v___y_5443_, v___y_5444_, v___y_5445_, v___y_5446_);
v___y_5474_ = _res.v0;
v___y_5475_ = _res.v1;
}
if (v___y_5475_ == 0)
{
lean_object* v___y_5476_; uint8_t v___y_5477_; 
lean_inc(v___y_5474_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___y_5474_, v___y_5443_, v___y_5444_, v___y_5445_, v___y_5446_);
v___y_5476_ = _res.v0;
v___y_5477_ = _res.v1;
}
if (v___y_5477_ == 0)
{
lean_object* v___x_5478_; lean_object* v___x_5479_; uint8_t v___x_5480_; 
v___x_5478_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__5));
v___x_5479_ = lean_unsigned_to_nat(3u);
v___x_5480_ = l_Lean_Expr_isAppOfArity(v___y_5476_, v___x_5478_, v___x_5479_);
if (v___x_5480_ == 0)
{
lean_object* v___x_5481_; lean_object* v___x_5482_; lean_object* v___x_5483_; 
lean_dec(v___y_5474_);
lean_dec(v_cls_5440_);
lean_dec_ref(v___x_5439_);
v___x_5481_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7);
v___x_5482_ = l_Lean_indentExpr(v___y_5476_);
v___x_5483_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5483_, 0, v___x_5481_);
lean_ctor_set(v___x_5483_, 1, v___x_5482_);
return l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(v___x_5483_, v___y_5443_, v___y_5444_, v___y_5445_, v___y_5446_);
}
else
{
lean_object* v___x_5486_; lean_object* v___f_5487_; lean_object* v___x_5488_; lean_object* v___x_5489_; lean_object* v___y_5490_; uint8_t v___y_5491_; 
v___x_5486_ = lean_box(v___x_5480_);
lean_inc(v___y_5474_);
v___f_5487_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__0___boxed), 9, 2);
lean_closure_set(v___f_5487_, 0, v___y_5474_);
lean_closure_set(v___f_5487_, 1, v___x_5486_);
v___x_5488_ = l_Lean_Expr_appFn_x21(v___y_5476_);
lean_dec(v___y_5476_);
v___x_5489_ = l_Lean_Expr_appArg_x21(v___x_5488_);
lean_dec_ref(v___x_5488_);
lean_inc_ref(v___x_5489_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore(v___x_5489_, v___x_5439_, v___y_5441_, v___y_5442_, v___y_5443_, v___y_5444_, v___y_5445_, v___y_5446_);
v___y_5490_ = _res.v0;
v___y_5491_ = _res.v1;
}
if (v___y_5491_ == 0)
{
lean_object* v___y_5493_; lean_object* v___y_5494_; lean_object* v___y_5495_; lean_object* v___y_5496_; lean_object* v___y_5497_; lean_object* v___y_5498_; lean_object* v_toCold_5502_; lean_object* v_options_5503_; uint8_t v_hasTrace_5504_; 
v_toCold_5502_ = lean_ctor_get(v___y_5445_, 0);
v_options_5503_ = lean_ctor_get(v_toCold_5502_, 2);
v_hasTrace_5504_ = lean_ctor_get_uint8(v_options_5503_, sizeof(void*)*1);
if (v_hasTrace_5504_ == 0)
{
lean_dec(v_cls_5440_);
v___y_5493_ = v___y_5441_;
v___y_5494_ = v___y_5442_;
v___y_5495_ = v___y_5443_;
v___y_5496_ = v___y_5444_;
v___y_5497_ = v___y_5445_;
v___y_5498_ = v___y_5446_;
goto v___jp_5492_;
}
else
{
lean_object* v_inheritedTraceOptions_5505_; lean_object* v___x_5506_; lean_object* v___x_5507_; uint8_t v___x_5508_; 
v_inheritedTraceOptions_5505_ = lean_ctor_get(v_toCold_5502_, 11);
v___x_5506_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__4));
lean_inc(v_cls_5440_);
v___x_5507_ = l_Lean_Name_append(v___x_5506_, v_cls_5440_);
v___x_5508_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5505_, v_options_5503_, v___x_5507_);
lean_dec(v___x_5507_);
if (v___x_5508_ == 0)
{
lean_dec(v_cls_5440_);
v___y_5493_ = v___y_5441_;
v___y_5494_ = v___y_5442_;
v___y_5495_ = v___y_5443_;
v___y_5496_ = v___y_5444_;
v___y_5497_ = v___y_5445_;
v___y_5498_ = v___y_5446_;
goto v___jp_5492_;
}
else
{
lean_object* v___x_5509_; lean_object* v___x_5510_; lean_object* v___x_5511_; lean_object* v___x_5512_; lean_object* v___x_5513_; lean_object* v___x_5514_; lean_object* v___x_5515_; lean_object* v___x_5516_; lean_object* v___y_5517_; uint8_t v___y_5518_; 
v___x_5509_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9);
lean_inc_ref(v___x_5489_);
v___x_5510_ = l_Lean_indentExpr(v___x_5489_);
v___x_5511_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5511_, 0, v___x_5509_);
lean_ctor_set(v___x_5511_, 1, v___x_5510_);
v___x_5512_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_5513_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5513_, 0, v___x_5511_);
lean_ctor_set(v___x_5513_, 1, v___x_5512_);
v___x_5514_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v___x_5489_, v___y_5490_);
v___x_5515_ = l_Lean_indentExpr(v___x_5514_);
v___x_5516_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5516_, 0, v___x_5513_);
lean_ctor_set(v___x_5516_, 1, v___x_5515_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1___redArg(v_cls_5440_, v___x_5516_, v___y_5443_, v___y_5444_, v___y_5445_, v___y_5446_);
v___y_5517_ = _res.v0;
v___y_5518_ = _res.v1;
}
if (v___y_5518_ == 0)
{
lean_dec(v___y_5517_);
v___y_5493_ = v___y_5441_;
v___y_5494_ = v___y_5442_;
v___y_5495_ = v___y_5443_;
v___y_5496_ = v___y_5444_;
v___y_5497_ = v___y_5445_;
v___y_5498_ = v___y_5446_;
goto v___jp_5492_;
}
else
{
lean_dec(v___y_5490_);
lean_dec_ref(v___x_5489_);
lean_dec_ref(v___f_5487_);
lean_dec(v___y_5474_);
struct lean_results_1 _res = {v___y_5517_, v___y_5518_};
return _res;
}
}
}
v___jp_5492_:
{
if (lean_obj_tag(v___y_5490_) == 0)
{
lean_dec_ref_known(v___y_5490_, 0);
lean_dec(v___y_5474_);
v_e_5449_ = v___x_5489_;
v_onTrue_5450_ = v___f_5487_;
v___y_5451_ = v___y_5493_;
v___y_5452_ = v___y_5494_;
v___y_5453_ = v___y_5495_;
v___y_5454_ = v___y_5496_;
v___y_5455_ = v___y_5497_;
v___y_5456_ = v___y_5498_;
goto v___jp_5448_;
}
else
{
lean_object* v_e_x27_5499_; lean_object* v_proof_5500_; lean_object* v___x_5501_; 
lean_dec_ref(v___x_5489_);
lean_dec_ref(v___f_5487_);
v_e_x27_5499_ = lean_ctor_get(v___y_5490_, 0);
lean_inc_ref(v_e_x27_5499_);
v_proof_5500_ = lean_ctor_get(v___y_5490_, 1);
lean_inc_ref(v_proof_5500_);
lean_dec_ref_known(v___y_5490_, 2);
v___x_5501_ = lean_alloc_closure((void*)(l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___boxed), 9, 2);
lean_closure_set(v___x_5501_, 0, v___y_5474_);
lean_closure_set(v___x_5501_, 1, v_proof_5500_);
v_e_5449_ = v_e_x27_5499_;
v_onTrue_5450_ = v___x_5501_;
v___y_5451_ = v___y_5493_;
v___y_5452_ = v___y_5494_;
v___y_5453_ = v___y_5495_;
v___y_5454_ = v___y_5496_;
v___y_5455_ = v___y_5497_;
v___y_5456_ = v___y_5498_;
goto v___jp_5448_;
}
}
}
else
{
uint8_t v_tag_5519_; 
lean_dec_ref(v___x_5489_);
lean_dec_ref(v___f_5487_);
lean_dec(v___y_5474_);
lean_dec(v_cls_5440_);
v_tag_5519_ = 1;
struct lean_results_1 _res = {v___y_5490_, v_tag_5519_};
return _res;
}
}
}
else
{
uint8_t v_tag_5520_; 
lean_dec(v___y_5474_);
lean_dec(v_cls_5440_);
lean_dec_ref(v___x_5439_);
v_tag_5520_ = 1;
struct lean_results_1 _res = {v___y_5476_, v_tag_5520_};
return _res;
}
}
else
{
uint8_t v_tag_5521_; 
lean_dec(v_cls_5440_);
lean_dec_ref(v___x_5439_);
v_tag_5521_ = 1;
struct lean_results_1 _res = {v___y_5474_, v_tag_5521_};
return _res;
}
v___jp_5448_:
{
lean_object* v___y_5457_; uint8_t v___y_5458_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isBoolTrueExpr___redArg(v_e_5449_, v___y_5451_);
v___y_5457_ = _res.v0;
v___y_5458_ = _res.v1;
}
if (v___y_5458_ == 0)
{
uint8_t v___x_5459_; 
v___x_5459_ = lean_unbox(v___y_5457_);
lean_dec(v___y_5457_);
if (v___x_5459_ == 0)
{
lean_object* v___y_5460_; uint8_t v___y_5461_; 
lean_dec_ref(v_onTrue_5450_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isBoolFalseExpr___redArg(v_e_5449_, v___y_5451_);
v___y_5460_ = _res.v0;
v___y_5461_ = _res.v1;
}
if (v___y_5461_ == 0)
{
uint8_t v___x_5462_; 
v___x_5462_ = lean_unbox(v___y_5460_);
lean_dec(v___y_5460_);
if (v___x_5462_ == 0)
{
lean_object* v___x_5463_; lean_object* v___x_5464_; lean_object* v___x_5465_; 
v___x_5463_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1);
v___x_5464_ = l_Lean_indentExpr(v_e_5449_);
v___x_5465_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5465_, 0, v___x_5463_);
lean_ctor_set(v___x_5465_, 1, v___x_5464_);
return l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(v___x_5465_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_);
}
else
{
lean_object* v___x_5468_; 
lean_dec_ref(v_e_5449_);
v___x_5468_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3);
return l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(v___x_5468_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_);
}
}
else
{
uint8_t v_tag_5471_; 
lean_dec_ref(v_e_5449_);
v_tag_5471_ = 1;
struct lean_results_1 _res = {v___y_5460_, v_tag_5471_};
return _res;
}
}
else
{
lean_object* v___x_5472_; 
lean_dec_ref(v_e_5449_);
lean_inc(v___y_5456_);
lean_inc_ref(v___y_5455_);
lean_inc(v___y_5454_);
lean_inc_ref(v___y_5453_);
lean_inc(v___y_5452_);
lean_inc_ref(v___y_5451_);
v___x_5472_ = lean_apply_7(v_onTrue_5450_, v___y_5451_, v___y_5452_, v___y_5453_, v___y_5454_, v___y_5455_, v___y_5456_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5472_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5472_);
lean_dec_ref(v___x_5472_);
return _res;
}
}
else
{
uint8_t v_tag_5473_; 
lean_dec_ref(v_onTrue_5450_);
lean_dec_ref(v_e_5449_);
v_tag_5473_ = 1;
struct lean_results_1 _res = {v___y_5457_, v_tag_5473_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___boxed(lean_object* v_m_5522_, lean_object* v___x_5523_, lean_object* v_cls_5524_, lean_object* v___y_5525_, lean_object* v___y_5526_, lean_object* v___y_5527_, lean_object* v___y_5528_, lean_object* v___y_5529_, lean_object* v___y_5530_, lean_object* v___y_5531_){
_start:
{
lean_object* v_res_5532_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1(v_m_5522_, v___x_5523_, v_cls_5524_, v___y_5525_, v___y_5526_, v___y_5527_, v___y_5528_, v___y_5529_, v___y_5530_);
v_res_5532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5532_, 0, _res.v0);
}
lean_dec(v___y_5530_);
lean_dec_ref(v___y_5529_);
lean_dec(v___y_5528_);
lean_dec_ref(v___y_5527_);
lean_dec(v___y_5526_);
lean_dec_ref(v___y_5525_);
return v_res_5532_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__1(void){
_start:
{
lean_object* v___x_5534_; lean_object* v___x_5535_; 
v___x_5534_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__0));
v___x_5535_ = l_Lean_stringToMessageData(v___x_5534_);
return v___x_5535_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__3(void){
_start:
{
lean_object* v___x_5537_; lean_object* v___x_5538_; 
v___x_5537_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__2));
v___x_5538_ = l_Lean_stringToMessageData(v___x_5537_);
return v___x_5538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2(lean_object* v_x_5539_, lean_object* v___y_5540_, lean_object* v___y_5541_, lean_object* v___y_5542_, lean_object* v___y_5543_){
_start:
{
if (lean_ptr_tag(v_x_5539_) == 0)
{
lean_object* v_a_5545_; lean_object* v___x_5546_; lean_object* v___x_5547_; lean_object* v___x_5548_; uint8_t v_tag_5549_; 
v_a_5545_ = lean_ctor_get(v_x_5539_, 0);
v___x_5546_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__1);
v___x_5547_ = l_Lean_Exception_toMessageData(v_a_5545_);
v___x_5548_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5548_, 0, v___x_5546_);
lean_ctor_set(v___x_5548_, 1, v___x_5547_);
v_tag_5549_ = 0;
struct lean_results_1 _res = {v___x_5548_, v_tag_5549_};
return _res;
}
else
{
lean_object* v___x_5550_; uint8_t v_tag_5551_; 
v___x_5550_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__3, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__3_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___closed__3);
v_tag_5551_ = 0;
struct lean_results_1 _res = {v___x_5550_, v_tag_5551_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2___boxed(lean_object* v_x_5552_, lean_object* v___y_5553_, lean_object* v___y_5554_, lean_object* v___y_5555_, lean_object* v___y_5556_, lean_object* v___y_5557_){
_start:
{
lean_object* v_res_5558_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__2(v_x_5552_, v___y_5553_, v___y_5554_, v___y_5555_, v___y_5556_);
v_res_5558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5558_, 0, _res.v0);
}
lean_dec(v___y_5556_);
lean_dec_ref(v___y_5555_);
lean_dec(v___y_5554_);
lean_dec_ref(v___y_5553_);
lean_dec_ref(v_x_5552_);
return v_res_5558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__3(lean_object* v_a_5559_, uint8_t v_hasTrace_5560_, lean_object* v___y_5561_, lean_object* v___y_5562_, lean_object* v___y_5563_, lean_object* v___y_5564_, lean_object* v___y_5565_, lean_object* v___y_5566_){
_start:
{
return l_Lean_MVarId_refl(v_a_5559_, v_hasTrace_5560_, v___y_5563_, v___y_5564_, v___y_5565_, v___y_5566_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__3___boxed(lean_object* v_a_5570_, lean_object* v_hasTrace_5571_, lean_object* v___y_5572_, lean_object* v___y_5573_, lean_object* v___y_5574_, lean_object* v___y_5575_, lean_object* v___y_5576_, lean_object* v___y_5577_, lean_object* v___y_5578_){
_start:
{
uint8_t v_hasTrace_boxed_5579_; lean_object* v_res_5580_; 
v_hasTrace_boxed_5579_ = lean_unbox(v_hasTrace_5571_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__3(v_a_5570_, v_hasTrace_boxed_5579_, v___y_5572_, v___y_5573_, v___y_5574_, v___y_5575_, v___y_5576_, v___y_5577_);
v_res_5580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5580_, 0, _res.v0);
}
lean_dec(v___y_5577_);
lean_dec_ref(v___y_5576_);
lean_dec(v___y_5575_);
lean_dec_ref(v___y_5574_);
lean_dec(v___y_5573_);
lean_dec_ref(v___y_5572_);
return v_res_5580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__4(lean_object* v_m_5581_, uint8_t v_hasTrace_5582_, lean_object* v___x_5583_, lean_object* v_cls_5584_, lean_object* v___y_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_, lean_object* v___y_5588_, lean_object* v___y_5589_, lean_object* v___y_5590_){
_start:
{
lean_object* v_e_5593_; lean_object* v_onTrue_5594_; lean_object* v___y_5595_; lean_object* v___y_5596_; lean_object* v___y_5597_; lean_object* v___y_5598_; lean_object* v___y_5599_; lean_object* v___y_5600_; lean_object* v___y_5618_; uint8_t v___y_5619_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessMVar(v_m_5581_, v___y_5585_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_, v___y_5590_);
v___y_5618_ = _res.v0;
v___y_5619_ = _res.v1;
}
if (v___y_5619_ == 0)
{
lean_object* v___x_5620_; lean_object* v___f_5621_; lean_object* v___y_5622_; uint8_t v___y_5623_; 
v___x_5620_ = lean_box(v_hasTrace_5582_);
lean_inc_n(v___y_5618_, 2);
v___f_5621_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__3___boxed), 9, 2);
lean_closure_set(v___f_5621_, 0, v___y_5618_);
lean_closure_set(v___f_5621_, 1, v___x_5620_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___y_5618_, v___y_5587_, v___y_5588_, v___y_5589_, v___y_5590_);
v___y_5622_ = _res.v0;
v___y_5623_ = _res.v1;
}
if (v___y_5623_ == 0)
{
lean_object* v___x_5624_; lean_object* v___x_5625_; uint8_t v___x_5626_; 
v___x_5624_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__5));
v___x_5625_ = lean_unsigned_to_nat(3u);
v___x_5626_ = l_Lean_Expr_isAppOfArity(v___y_5622_, v___x_5624_, v___x_5625_);
if (v___x_5626_ == 0)
{
lean_object* v___x_5627_; lean_object* v___x_5628_; lean_object* v___x_5629_; 
lean_dec_ref(v___f_5621_);
lean_dec(v___y_5618_);
lean_dec(v_cls_5584_);
lean_dec_ref(v___x_5583_);
v___x_5627_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7);
v___x_5628_ = l_Lean_indentExpr(v___y_5622_);
v___x_5629_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5629_, 0, v___x_5627_);
lean_ctor_set(v___x_5629_, 1, v___x_5628_);
return l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(v___x_5629_, v___y_5587_, v___y_5588_, v___y_5589_, v___y_5590_);
}
else
{
lean_object* v___x_5632_; lean_object* v___x_5633_; lean_object* v___y_5634_; uint8_t v___y_5635_; 
v___x_5632_ = l_Lean_Expr_appFn_x21(v___y_5622_);
lean_dec(v___y_5622_);
v___x_5633_ = l_Lean_Expr_appArg_x21(v___x_5632_);
lean_dec_ref(v___x_5632_);
lean_inc_ref(v___x_5633_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore(v___x_5633_, v___x_5583_, v___y_5585_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_, v___y_5590_);
v___y_5634_ = _res.v0;
v___y_5635_ = _res.v1;
}
if (v___y_5635_ == 0)
{
lean_object* v___y_5637_; lean_object* v___y_5638_; lean_object* v___y_5639_; lean_object* v___y_5640_; lean_object* v___y_5641_; lean_object* v___y_5642_; lean_object* v_toCold_5646_; lean_object* v_options_5647_; uint8_t v_hasTrace_5648_; 
v_toCold_5646_ = lean_ctor_get(v___y_5589_, 0);
v_options_5647_ = lean_ctor_get(v_toCold_5646_, 2);
v_hasTrace_5648_ = lean_ctor_get_uint8(v_options_5647_, sizeof(void*)*1);
if (v_hasTrace_5648_ == 0)
{
lean_dec(v_cls_5584_);
v___y_5637_ = v___y_5585_;
v___y_5638_ = v___y_5586_;
v___y_5639_ = v___y_5587_;
v___y_5640_ = v___y_5588_;
v___y_5641_ = v___y_5589_;
v___y_5642_ = v___y_5590_;
goto v___jp_5636_;
}
else
{
lean_object* v_inheritedTraceOptions_5649_; lean_object* v___x_5650_; lean_object* v___x_5651_; uint8_t v___x_5652_; 
v_inheritedTraceOptions_5649_ = lean_ctor_get(v_toCold_5646_, 11);
v___x_5650_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__4));
lean_inc(v_cls_5584_);
v___x_5651_ = l_Lean_Name_append(v___x_5650_, v_cls_5584_);
v___x_5652_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5649_, v_options_5647_, v___x_5651_);
lean_dec(v___x_5651_);
if (v___x_5652_ == 0)
{
lean_dec(v_cls_5584_);
v___y_5637_ = v___y_5585_;
v___y_5638_ = v___y_5586_;
v___y_5639_ = v___y_5587_;
v___y_5640_ = v___y_5588_;
v___y_5641_ = v___y_5589_;
v___y_5642_ = v___y_5590_;
goto v___jp_5636_;
}
else
{
lean_object* v___x_5653_; lean_object* v___x_5654_; lean_object* v___x_5655_; lean_object* v___x_5656_; lean_object* v___x_5657_; lean_object* v___x_5658_; lean_object* v___x_5659_; lean_object* v___x_5660_; lean_object* v___y_5661_; uint8_t v___y_5662_; 
v___x_5653_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9);
lean_inc_ref(v___x_5633_);
v___x_5654_ = l_Lean_indentExpr(v___x_5633_);
v___x_5655_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5655_, 0, v___x_5653_);
lean_ctor_set(v___x_5655_, 1, v___x_5654_);
v___x_5656_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_5657_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5657_, 0, v___x_5655_);
lean_ctor_set(v___x_5657_, 1, v___x_5656_);
v___x_5658_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v___x_5633_, v___y_5634_);
v___x_5659_ = l_Lean_indentExpr(v___x_5658_);
v___x_5660_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5660_, 0, v___x_5657_);
lean_ctor_set(v___x_5660_, 1, v___x_5659_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1___redArg(v_cls_5584_, v___x_5660_, v___y_5587_, v___y_5588_, v___y_5589_, v___y_5590_);
v___y_5661_ = _res.v0;
v___y_5662_ = _res.v1;
}
if (v___y_5662_ == 0)
{
lean_dec(v___y_5661_);
v___y_5637_ = v___y_5585_;
v___y_5638_ = v___y_5586_;
v___y_5639_ = v___y_5587_;
v___y_5640_ = v___y_5588_;
v___y_5641_ = v___y_5589_;
v___y_5642_ = v___y_5590_;
goto v___jp_5636_;
}
else
{
lean_dec(v___y_5634_);
lean_dec_ref(v___x_5633_);
lean_dec_ref(v___f_5621_);
lean_dec(v___y_5618_);
struct lean_results_1 _res = {v___y_5661_, v___y_5662_};
return _res;
}
}
}
v___jp_5636_:
{
if (lean_obj_tag(v___y_5634_) == 0)
{
lean_dec_ref_known(v___y_5634_, 0);
lean_dec(v___y_5618_);
v_e_5593_ = v___x_5633_;
v_onTrue_5594_ = v___f_5621_;
v___y_5595_ = v___y_5637_;
v___y_5596_ = v___y_5638_;
v___y_5597_ = v___y_5639_;
v___y_5598_ = v___y_5640_;
v___y_5599_ = v___y_5641_;
v___y_5600_ = v___y_5642_;
goto v___jp_5592_;
}
else
{
lean_object* v_e_x27_5643_; lean_object* v_proof_5644_; lean_object* v___x_5645_; 
lean_dec_ref(v___x_5633_);
lean_dec_ref(v___f_5621_);
v_e_x27_5643_ = lean_ctor_get(v___y_5634_, 0);
lean_inc_ref(v_e_x27_5643_);
v_proof_5644_ = lean_ctor_get(v___y_5634_, 1);
lean_inc_ref(v_proof_5644_);
lean_dec_ref_known(v___y_5634_, 2);
v___x_5645_ = lean_alloc_closure((void*)(l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___boxed), 9, 2);
lean_closure_set(v___x_5645_, 0, v___y_5618_);
lean_closure_set(v___x_5645_, 1, v_proof_5644_);
v_e_5593_ = v_e_x27_5643_;
v_onTrue_5594_ = v___x_5645_;
v___y_5595_ = v___y_5637_;
v___y_5596_ = v___y_5638_;
v___y_5597_ = v___y_5639_;
v___y_5598_ = v___y_5640_;
v___y_5599_ = v___y_5641_;
v___y_5600_ = v___y_5642_;
goto v___jp_5592_;
}
}
}
else
{
uint8_t v_tag_5663_; 
lean_dec_ref(v___x_5633_);
lean_dec_ref(v___f_5621_);
lean_dec(v___y_5618_);
lean_dec(v_cls_5584_);
v_tag_5663_ = 1;
struct lean_results_1 _res = {v___y_5634_, v_tag_5663_};
return _res;
}
}
}
else
{
uint8_t v_tag_5664_; 
lean_dec_ref(v___f_5621_);
lean_dec(v___y_5618_);
lean_dec(v_cls_5584_);
lean_dec_ref(v___x_5583_);
v_tag_5664_ = 1;
struct lean_results_1 _res = {v___y_5622_, v_tag_5664_};
return _res;
}
}
else
{
uint8_t v_tag_5665_; 
lean_dec(v_cls_5584_);
lean_dec_ref(v___x_5583_);
v_tag_5665_ = 1;
struct lean_results_1 _res = {v___y_5618_, v_tag_5665_};
return _res;
}
v___jp_5592_:
{
lean_object* v___y_5601_; uint8_t v___y_5602_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isBoolTrueExpr___redArg(v_e_5593_, v___y_5595_);
v___y_5601_ = _res.v0;
v___y_5602_ = _res.v1;
}
if (v___y_5602_ == 0)
{
uint8_t v___x_5603_; 
v___x_5603_ = lean_unbox(v___y_5601_);
lean_dec(v___y_5601_);
if (v___x_5603_ == 0)
{
lean_object* v___y_5604_; uint8_t v___y_5605_; 
lean_dec_ref(v_onTrue_5594_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isBoolFalseExpr___redArg(v_e_5593_, v___y_5595_);
v___y_5604_ = _res.v0;
v___y_5605_ = _res.v1;
}
if (v___y_5605_ == 0)
{
uint8_t v___x_5606_; 
v___x_5606_ = lean_unbox(v___y_5604_);
lean_dec(v___y_5604_);
if (v___x_5606_ == 0)
{
lean_object* v___x_5607_; lean_object* v___x_5608_; lean_object* v___x_5609_; 
v___x_5607_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1);
v___x_5608_ = l_Lean_indentExpr(v_e_5593_);
v___x_5609_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5609_, 0, v___x_5607_);
lean_ctor_set(v___x_5609_, 1, v___x_5608_);
return l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(v___x_5609_, v___y_5597_, v___y_5598_, v___y_5599_, v___y_5600_);
}
else
{
lean_object* v___x_5612_; 
lean_dec_ref(v_e_5593_);
v___x_5612_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3);
return l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(v___x_5612_, v___y_5597_, v___y_5598_, v___y_5599_, v___y_5600_);
}
}
else
{
uint8_t v_tag_5615_; 
lean_dec_ref(v_e_5593_);
v_tag_5615_ = 1;
struct lean_results_1 _res = {v___y_5604_, v_tag_5615_};
return _res;
}
}
else
{
lean_object* v___x_5616_; 
lean_dec_ref(v_e_5593_);
lean_inc(v___y_5600_);
lean_inc_ref(v___y_5599_);
lean_inc(v___y_5598_);
lean_inc_ref(v___y_5597_);
lean_inc(v___y_5596_);
lean_inc_ref(v___y_5595_);
v___x_5616_ = lean_apply_7(v_onTrue_5594_, v___y_5595_, v___y_5596_, v___y_5597_, v___y_5598_, v___y_5599_, v___y_5600_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5616_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5616_);
lean_dec_ref(v___x_5616_);
return _res;
}
}
else
{
uint8_t v_tag_5617_; 
lean_dec_ref(v_onTrue_5594_);
lean_dec_ref(v_e_5593_);
v_tag_5617_ = 1;
struct lean_results_1 _res = {v___y_5601_, v_tag_5617_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__4___boxed(lean_object* v_m_5666_, lean_object* v_hasTrace_5667_, lean_object* v___x_5668_, lean_object* v_cls_5669_, lean_object* v___y_5670_, lean_object* v___y_5671_, lean_object* v___y_5672_, lean_object* v___y_5673_, lean_object* v___y_5674_, lean_object* v___y_5675_, lean_object* v___y_5676_){
_start:
{
uint8_t v_hasTrace_boxed_5677_; lean_object* v_res_5678_; 
v_hasTrace_boxed_5677_ = lean_unbox(v_hasTrace_5667_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__4(v_m_5666_, v_hasTrace_boxed_5677_, v___x_5668_, v_cls_5669_, v___y_5670_, v___y_5671_, v___y_5672_, v___y_5673_, v___y_5674_, v___y_5675_);
v_res_5678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5678_, 0, _res.v0);
}
lean_dec(v___y_5675_);
lean_dec_ref(v___y_5674_);
lean_dec(v___y_5673_);
lean_dec_ref(v___y_5672_);
lean_dec(v___y_5671_);
lean_dec_ref(v___y_5670_);
return v_res_5678_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__6(lean_object* v_m_5679_, uint8_t v___x_5680_, lean_object* v___x_5681_, lean_object* v_cls_5682_, lean_object* v___y_5683_, lean_object* v___y_5684_, lean_object* v___y_5685_, lean_object* v___y_5686_, lean_object* v___y_5687_, lean_object* v___y_5688_){
_start:
{
lean_object* v_e_5691_; lean_object* v_onTrue_5692_; lean_object* v___y_5693_; lean_object* v___y_5694_; lean_object* v___y_5695_; lean_object* v___y_5696_; lean_object* v___y_5697_; lean_object* v___y_5698_; lean_object* v___y_5716_; uint8_t v___y_5717_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessMVar(v_m_5679_, v___y_5683_, v___y_5684_, v___y_5685_, v___y_5686_, v___y_5687_, v___y_5688_);
v___y_5716_ = _res.v0;
v___y_5717_ = _res.v1;
}
if (v___y_5717_ == 0)
{
lean_object* v___x_5718_; lean_object* v___f_5719_; lean_object* v___y_5720_; uint8_t v___y_5721_; 
v___x_5718_ = lean_box(v___x_5680_);
lean_inc_n(v___y_5716_, 2);
v___f_5719_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__0___boxed), 9, 2);
lean_closure_set(v___f_5719_, 0, v___y_5716_);
lean_closure_set(v___f_5719_, 1, v___x_5718_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v___y_5716_, v___y_5685_, v___y_5686_, v___y_5687_, v___y_5688_);
v___y_5720_ = _res.v0;
v___y_5721_ = _res.v1;
}
if (v___y_5721_ == 0)
{
lean_object* v___x_5722_; lean_object* v___x_5723_; uint8_t v___x_5724_; 
v___x_5722_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__5));
v___x_5723_ = lean_unsigned_to_nat(3u);
v___x_5724_ = l_Lean_Expr_isAppOfArity(v___y_5720_, v___x_5722_, v___x_5723_);
if (v___x_5724_ == 0)
{
lean_object* v___x_5725_; lean_object* v___x_5726_; lean_object* v___x_5727_; 
lean_dec_ref(v___f_5719_);
lean_dec(v___y_5716_);
lean_dec(v_cls_5682_);
lean_dec_ref(v___x_5681_);
v___x_5725_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__7);
v___x_5726_ = l_Lean_indentExpr(v___y_5720_);
v___x_5727_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5727_, 0, v___x_5725_);
lean_ctor_set(v___x_5727_, 1, v___x_5726_);
return l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(v___x_5727_, v___y_5685_, v___y_5686_, v___y_5687_, v___y_5688_);
}
else
{
lean_object* v___x_5730_; lean_object* v___x_5731_; lean_object* v___y_5732_; uint8_t v___y_5733_; 
v___x_5730_ = l_Lean_Expr_appFn_x21(v___y_5720_);
lean_dec(v___y_5720_);
v___x_5731_ = l_Lean_Expr_appArg_x21(v___x_5730_);
lean_dec_ref(v___x_5730_);
lean_inc_ref(v___x_5731_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_cbvCore(v___x_5731_, v___x_5681_, v___y_5683_, v___y_5684_, v___y_5685_, v___y_5686_, v___y_5687_, v___y_5688_);
v___y_5732_ = _res.v0;
v___y_5733_ = _res.v1;
}
if (v___y_5733_ == 0)
{
lean_object* v___y_5735_; lean_object* v___y_5736_; lean_object* v___y_5737_; lean_object* v___y_5738_; lean_object* v___y_5739_; lean_object* v___y_5740_; lean_object* v_toCold_5744_; lean_object* v_options_5745_; uint8_t v_hasTrace_5746_; 
v_toCold_5744_ = lean_ctor_get(v___y_5687_, 0);
v_options_5745_ = lean_ctor_get(v_toCold_5744_, 2);
v_hasTrace_5746_ = lean_ctor_get_uint8(v_options_5745_, sizeof(void*)*1);
if (v_hasTrace_5746_ == 0)
{
lean_dec(v_cls_5682_);
v___y_5735_ = v___y_5683_;
v___y_5736_ = v___y_5684_;
v___y_5737_ = v___y_5685_;
v___y_5738_ = v___y_5686_;
v___y_5739_ = v___y_5687_;
v___y_5740_ = v___y_5688_;
goto v___jp_5734_;
}
else
{
lean_object* v_inheritedTraceOptions_5747_; lean_object* v___x_5748_; lean_object* v___x_5749_; uint8_t v___x_5750_; 
v_inheritedTraceOptions_5747_ = lean_ctor_get(v_toCold_5744_, 11);
v___x_5748_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__4));
lean_inc(v_cls_5682_);
v___x_5749_ = l_Lean_Name_append(v___x_5748_, v_cls_5682_);
v___x_5750_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5747_, v_options_5745_, v___x_5749_);
lean_dec(v___x_5749_);
if (v___x_5750_ == 0)
{
lean_dec(v_cls_5682_);
v___y_5735_ = v___y_5683_;
v___y_5736_ = v___y_5684_;
v___y_5737_ = v___y_5685_;
v___y_5738_ = v___y_5686_;
v___y_5739_ = v___y_5687_;
v___y_5740_ = v___y_5688_;
goto v___jp_5734_;
}
else
{
lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; lean_object* v___x_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; lean_object* v___y_5759_; uint8_t v___y_5760_; 
v___x_5751_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__9);
lean_inc_ref(v___x_5731_);
v___x_5752_ = l_Lean_indentExpr(v___x_5731_);
v___x_5753_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5753_, 0, v___x_5751_);
lean_ctor_set(v___x_5753_, 1, v___x_5752_);
v___x_5754_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11, &l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11_once, _init_l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations___closed__11);
v___x_5755_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5755_, 0, v___x_5753_);
lean_ctor_set(v___x_5755_, 1, v___x_5754_);
v___x_5756_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v___x_5731_, v___y_5732_);
v___x_5757_ = l_Lean_indentExpr(v___x_5756_);
v___x_5758_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5758_, 0, v___x_5755_);
lean_ctor_set(v___x_5758_, 1, v___x_5757_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1___redArg(v_cls_5682_, v___x_5758_, v___y_5685_, v___y_5686_, v___y_5687_, v___y_5688_);
v___y_5759_ = _res.v0;
v___y_5760_ = _res.v1;
}
if (v___y_5760_ == 0)
{
lean_dec(v___y_5759_);
v___y_5735_ = v___y_5683_;
v___y_5736_ = v___y_5684_;
v___y_5737_ = v___y_5685_;
v___y_5738_ = v___y_5686_;
v___y_5739_ = v___y_5687_;
v___y_5740_ = v___y_5688_;
goto v___jp_5734_;
}
else
{
lean_dec(v___y_5732_);
lean_dec_ref(v___x_5731_);
lean_dec_ref(v___f_5719_);
lean_dec(v___y_5716_);
struct lean_results_1 _res = {v___y_5759_, v___y_5760_};
return _res;
}
}
}
v___jp_5734_:
{
if (lean_obj_tag(v___y_5732_) == 0)
{
lean_dec_ref_known(v___y_5732_, 0);
lean_dec(v___y_5716_);
v_e_5691_ = v___x_5731_;
v_onTrue_5692_ = v___f_5719_;
v___y_5693_ = v___y_5735_;
v___y_5694_ = v___y_5736_;
v___y_5695_ = v___y_5737_;
v___y_5696_ = v___y_5738_;
v___y_5697_ = v___y_5739_;
v___y_5698_ = v___y_5740_;
goto v___jp_5690_;
}
else
{
lean_object* v_e_x27_5741_; lean_object* v_proof_5742_; lean_object* v___x_5743_; 
lean_dec_ref(v___x_5731_);
lean_dec_ref(v___f_5719_);
v_e_x27_5741_ = lean_ctor_get(v___y_5732_, 0);
lean_inc_ref(v_e_x27_5741_);
v_proof_5742_ = lean_ctor_get(v___y_5732_, 1);
lean_inc_ref(v_proof_5742_);
lean_dec_ref_known(v___y_5732_, 2);
v___x_5743_ = lean_alloc_closure((void*)(l_Lean_MVarId_assign___at___00Lean_Meta_Tactic_Cbv_cbvGoalCore_spec__0___boxed), 9, 2);
lean_closure_set(v___x_5743_, 0, v___y_5716_);
lean_closure_set(v___x_5743_, 1, v_proof_5742_);
v_e_5691_ = v_e_x27_5741_;
v_onTrue_5692_ = v___x_5743_;
v___y_5693_ = v___y_5735_;
v___y_5694_ = v___y_5736_;
v___y_5695_ = v___y_5737_;
v___y_5696_ = v___y_5738_;
v___y_5697_ = v___y_5739_;
v___y_5698_ = v___y_5740_;
goto v___jp_5690_;
}
}
}
else
{
uint8_t v_tag_5761_; 
lean_dec_ref(v___x_5731_);
lean_dec_ref(v___f_5719_);
lean_dec(v___y_5716_);
lean_dec(v_cls_5682_);
v_tag_5761_ = 1;
struct lean_results_1 _res = {v___y_5732_, v_tag_5761_};
return _res;
}
}
}
else
{
uint8_t v_tag_5762_; 
lean_dec_ref(v___f_5719_);
lean_dec(v___y_5716_);
lean_dec(v_cls_5682_);
lean_dec_ref(v___x_5681_);
v_tag_5762_ = 1;
struct lean_results_1 _res = {v___y_5720_, v_tag_5762_};
return _res;
}
}
else
{
uint8_t v_tag_5763_; 
lean_dec(v_cls_5682_);
lean_dec_ref(v___x_5681_);
v_tag_5763_ = 1;
struct lean_results_1 _res = {v___y_5716_, v_tag_5763_};
return _res;
}
v___jp_5690_:
{
lean_object* v___y_5699_; uint8_t v___y_5700_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isBoolTrueExpr___redArg(v_e_5691_, v___y_5693_);
v___y_5699_ = _res.v0;
v___y_5700_ = _res.v1;
}
if (v___y_5700_ == 0)
{
uint8_t v___x_5701_; 
v___x_5701_ = lean_unbox(v___y_5699_);
lean_dec(v___y_5699_);
if (v___x_5701_ == 0)
{
lean_object* v___y_5702_; uint8_t v___y_5703_; 
lean_dec_ref(v_onTrue_5692_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isBoolFalseExpr___redArg(v_e_5691_, v___y_5693_);
v___y_5702_ = _res.v0;
v___y_5703_ = _res.v1;
}
if (v___y_5703_ == 0)
{
uint8_t v___x_5704_; 
v___x_5704_ = lean_unbox(v___y_5702_);
lean_dec(v___y_5702_);
if (v___x_5704_ == 0)
{
lean_object* v___x_5705_; lean_object* v___x_5706_; lean_object* v___x_5707_; 
v___x_5705_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__1);
v___x_5706_ = l_Lean_indentExpr(v_e_5691_);
v___x_5707_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5707_, 0, v___x_5705_);
lean_ctor_set(v___x_5707_, 1, v___x_5706_);
return l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(v___x_5707_, v___y_5695_, v___y_5696_, v___y_5697_, v___y_5698_);
}
else
{
lean_object* v___x_5710_; 
lean_dec_ref(v_e_5691_);
v___x_5710_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3, &l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3_once, _init_l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___closed__3);
return l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(v___x_5710_, v___y_5695_, v___y_5696_, v___y_5697_, v___y_5698_);
}
}
else
{
uint8_t v_tag_5713_; 
lean_dec_ref(v_e_5691_);
v_tag_5713_ = 1;
struct lean_results_1 _res = {v___y_5702_, v_tag_5713_};
return _res;
}
}
else
{
lean_object* v___x_5714_; 
lean_dec_ref(v_e_5691_);
lean_inc(v___y_5698_);
lean_inc_ref(v___y_5697_);
lean_inc(v___y_5696_);
lean_inc_ref(v___y_5695_);
lean_inc(v___y_5694_);
lean_inc_ref(v___y_5693_);
v___x_5714_ = lean_apply_7(v_onTrue_5692_, v___y_5693_, v___y_5694_, v___y_5695_, v___y_5696_, v___y_5697_, v___y_5698_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5714_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5714_);
lean_dec_ref(v___x_5714_);
return _res;
}
}
else
{
uint8_t v_tag_5715_; 
lean_dec_ref(v_onTrue_5692_);
lean_dec_ref(v_e_5691_);
v_tag_5715_ = 1;
struct lean_results_1 _res = {v___y_5699_, v_tag_5715_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__6___boxed(lean_object* v_m_5764_, lean_object* v___x_5765_, lean_object* v___x_5766_, lean_object* v_cls_5767_, lean_object* v___y_5768_, lean_object* v___y_5769_, lean_object* v___y_5770_, lean_object* v___y_5771_, lean_object* v___y_5772_, lean_object* v___y_5773_, lean_object* v___y_5774_){
_start:
{
uint8_t v___x_22188__boxed_5775_; lean_object* v_res_5776_; 
v___x_22188__boxed_5775_ = lean_unbox(v___x_5765_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__6(v_m_5764_, v___x_22188__boxed_5775_, v___x_5766_, v_cls_5767_, v___y_5768_, v___y_5769_, v___y_5770_, v___y_5771_, v___y_5772_, v___y_5773_);
v_res_5776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5776_, 0, _res.v0);
}
lean_dec(v___y_5773_);
lean_dec_ref(v___y_5772_);
lean_dec(v___y_5771_);
lean_dec_ref(v___y_5770_);
lean_dec(v___y_5769_);
lean_dec_ref(v___y_5768_);
return v_res_5776_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2_spec__2(lean_object* v_e_5777_){
_start:
{
if (lean_ptr_tag(v_e_5777_) == 0)
{
uint8_t v___x_5778_; 
v___x_5778_ = 2;
return v___x_5778_;
}
else
{
uint8_t v___x_5779_; 
v___x_5779_ = 0;
return v___x_5779_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2_spec__2___boxed(lean_object* v_e_5780_){
_start:
{
uint8_t v_res_5781_; lean_object* v_r_5782_; 
v_res_5781_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2_spec__2(v_e_5780_);
lean_dec_ref(v_e_5780_);
v_r_5782_ = lean_box(v_res_5781_);
return v_r_5782_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2(lean_object* v_cls_5783_, uint8_t v_collapsed_5784_, lean_object* v_tag_5785_, lean_object* v_opts_5786_, uint8_t v_clsEnabled_5787_, lean_object* v_oldTraces_5788_, lean_object* v_msg_5789_, lean_object* v_resStartStop_5790_, lean_object* v___y_5791_, lean_object* v___y_5792_, lean_object* v___y_5793_, lean_object* v___y_5794_){
_start:
{
lean_object* v_fst_5796_; lean_object* v_snd_5797_; lean_object* v___y_5799_; lean_object* v___y_5800_; lean_object* v_data_5801_; lean_object* v_fst_5806_; lean_object* v_snd_5807_; lean_object* v___x_5808_; uint8_t v___x_5809_; lean_object* v___y_5811_; lean_object* v_a_5812_; uint8_t v___y_5827_; double v___y_5860_; 
v_fst_5796_ = lean_ctor_get(v_resStartStop_5790_, 0);
lean_inc(v_fst_5796_);
v_snd_5797_ = lean_ctor_get(v_resStartStop_5790_, 1);
lean_inc(v_snd_5797_);
lean_dec_ref(v_resStartStop_5790_);
v_fst_5806_ = lean_ctor_get(v_snd_5797_, 0);
lean_inc(v_fst_5806_);
v_snd_5807_ = lean_ctor_get(v_snd_5797_, 1);
lean_inc(v_snd_5807_);
lean_dec(v_snd_5797_);
v___x_5808_ = l_Lean_trace_profiler;
v___x_5809_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_opts_5786_, v___x_5808_);
if (v___x_5809_ == 0)
{
v___y_5827_ = v___x_5809_;
goto v___jp_5826_;
}
else
{
lean_object* v___x_5865_; uint8_t v___x_5866_; 
v___x_5865_ = l_Lean_trace_profiler_useHeartbeats;
v___x_5866_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_opts_5786_, v___x_5865_);
if (v___x_5866_ == 0)
{
lean_object* v___x_5867_; lean_object* v___x_5868_; double v___x_5869_; double v___x_5870_; double v___x_5871_; 
v___x_5867_ = l_Lean_trace_profiler_threshold;
v___x_5868_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v_opts_5786_, v___x_5867_);
v___x_5869_ = lean_float_of_nat(v___x_5868_);
lean_dec(v___x_5868_);
v___x_5870_ = lean_float_of_bits(4652007308841189376ULL);
v___x_5871_ = lean_float_div(v___x_5869_, v___x_5870_);
v___y_5860_ = v___x_5871_;
goto v___jp_5859_;
}
else
{
lean_object* v___x_5872_; lean_object* v___x_5873_; double v___x_5874_; 
v___x_5872_ = l_Lean_trace_profiler_threshold;
v___x_5873_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v_opts_5786_, v___x_5872_);
v___x_5874_ = lean_float_of_nat(v___x_5873_);
lean_dec(v___x_5873_);
v___y_5860_ = v___x_5874_;
goto v___jp_5859_;
}
}
v___jp_5798_:
{
lean_object* v___y_5802_; uint8_t v___y_5803_; 
lean_inc(v___y_5799_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__1(v_oldTraces_5788_, v_data_5801_, v___y_5799_, v___y_5800_, v___y_5791_, v___y_5792_, v___y_5793_, v___y_5794_);
v___y_5802_ = _res.v0;
v___y_5803_ = _res.v1;
}
if (v___y_5803_ == 0)
{
lean_object* v___y_5804_; uint8_t v___y_5805_; 
lean_dec(v___y_5802_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___redArg(v_fst_5796_);
v___y_5804_ = _res.v0;
v___y_5805_ = _res.v1;
}
lean_dec(v_fst_5796_);
struct lean_results_1 _res = {v___y_5804_, v___y_5805_};
return _res;
}
else
{
lean_dec(v_fst_5796_);
struct lean_results_1 _res = {v___y_5802_, v___y_5803_};
return _res;
}
}
v___jp_5810_:
{
uint8_t v_result_5813_; lean_object* v___x_5814_; lean_object* v___x_5815_; double v___x_5816_; lean_object* v_data_5817_; 
v_result_5813_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2_spec__2(v_fst_5796_);
v___x_5814_ = lean_box(v_result_5813_);
v___x_5815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5815_, 0, v___x_5814_);
v___x_5816_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_5785_);
lean_inc_ref(v___x_5815_);
lean_inc(v_cls_5783_);
v_data_5817_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_5817_, 0, v_cls_5783_);
lean_ctor_set(v_data_5817_, 1, v___x_5815_);
lean_ctor_set(v_data_5817_, 2, v_tag_5785_);
lean_ctor_set_float(v_data_5817_, sizeof(void*)*3, v___x_5816_);
lean_ctor_set_float(v_data_5817_, sizeof(void*)*3 + 8, v___x_5816_);
lean_ctor_set_uint8(v_data_5817_, sizeof(void*)*3 + 16, v_collapsed_5784_);
if (v___x_5809_ == 0)
{
lean_dec_ref_known(v___x_5815_, 1);
lean_dec(v_snd_5807_);
lean_dec(v_fst_5806_);
lean_dec_ref(v_tag_5785_);
lean_dec(v_cls_5783_);
v___y_5799_ = v___y_5811_;
v___y_5800_ = v_a_5812_;
v_data_5801_ = v_data_5817_;
goto v___jp_5798_;
}
else
{
lean_object* v_data_5818_; double v___x_5819_; double v___x_5820_; 
lean_dec_ref_known(v_data_5817_, 3);
v_data_5818_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_5818_, 0, v_cls_5783_);
lean_ctor_set(v_data_5818_, 1, v___x_5815_);
lean_ctor_set(v_data_5818_, 2, v_tag_5785_);
v___x_5819_ = lean_unbox_float(v_fst_5806_);
lean_dec(v_fst_5806_);
lean_ctor_set_float(v_data_5818_, sizeof(void*)*3, v___x_5819_);
v___x_5820_ = lean_unbox_float(v_snd_5807_);
lean_dec(v_snd_5807_);
lean_ctor_set_float(v_data_5818_, sizeof(void*)*3 + 8, v___x_5820_);
lean_ctor_set_uint8(v_data_5818_, sizeof(void*)*3 + 16, v_collapsed_5784_);
v___y_5799_ = v___y_5811_;
v___y_5800_ = v_a_5812_;
v_data_5801_ = v_data_5818_;
goto v___jp_5798_;
}
}
v___jp_5821_:
{
lean_object* v_ref_5822_; lean_object* v___x_5823_; 
v_ref_5822_ = lean_ctor_get(v___y_5793_, 2);
lean_inc(v___y_5794_);
lean_inc_ref(v___y_5793_);
lean_inc(v___y_5792_);
lean_inc_ref(v___y_5791_);
lean_inc(v_fst_5796_);
v___x_5823_ = lean_apply_6(v_msg_5789_, v_fst_5796_, v___y_5791_, v___y_5792_, v___y_5793_, v___y_5794_, lean_box(0));
if (lean_ptr_tag(v___x_5823_) == 0)
{
lean_object* v_a_5824_; 
v_a_5824_ = lean_ctor_get(v___x_5823_, 0);
lean_inc(v_a_5824_);
lean_dec_ref_known(v___x_5823_, 1);
v___y_5811_ = v_ref_5822_;
v_a_5812_ = v_a_5824_;
goto v___jp_5810_;
}
else
{
lean_object* v___x_5825_; 
lean_dec_ref_known(v___x_5823_, 1);
v___x_5825_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2___closed__1);
v___y_5811_ = v_ref_5822_;
v_a_5812_ = v___x_5825_;
goto v___jp_5810_;
}
}
v___jp_5826_:
{
if (v_clsEnabled_5787_ == 0)
{
if (v___y_5827_ == 0)
{
lean_object* v___x_5828_; lean_object* v_traceState_5829_; lean_object* v_env_5830_; lean_object* v_nextMacroScope_5831_; lean_object* v_ngen_5832_; lean_object* v_auxDeclNGen_5833_; lean_object* v_cache_5834_; lean_object* v_recordedDeps_5835_; lean_object* v_messages_5836_; lean_object* v_infoState_5837_; lean_object* v_snapshotTasks_5838_; lean_object* v___x_5840_; uint8_t v_isShared_5841_; uint8_t v_isSharedCheck_5858_; 
lean_dec(v_snd_5807_);
lean_dec(v_fst_5806_);
lean_dec_ref(v_msg_5789_);
lean_dec_ref(v_tag_5785_);
lean_dec(v_cls_5783_);
v___x_5828_ = lean_st_ref_take(v___y_5794_);
v_traceState_5829_ = lean_ctor_get(v___x_5828_, 4);
v_env_5830_ = lean_ctor_get(v___x_5828_, 0);
v_nextMacroScope_5831_ = lean_ctor_get(v___x_5828_, 1);
v_ngen_5832_ = lean_ctor_get(v___x_5828_, 2);
v_auxDeclNGen_5833_ = lean_ctor_get(v___x_5828_, 3);
v_cache_5834_ = lean_ctor_get(v___x_5828_, 5);
v_recordedDeps_5835_ = lean_ctor_get(v___x_5828_, 6);
v_messages_5836_ = lean_ctor_get(v___x_5828_, 7);
v_infoState_5837_ = lean_ctor_get(v___x_5828_, 8);
v_snapshotTasks_5838_ = lean_ctor_get(v___x_5828_, 9);
v_isSharedCheck_5858_ = !lean_is_exclusive(v___x_5828_);
if (v_isSharedCheck_5858_ == 0)
{
v___x_5840_ = v___x_5828_;
v_isShared_5841_ = v_isSharedCheck_5858_;
goto v_resetjp_5839_;
}
else
{
lean_inc(v_snapshotTasks_5838_);
lean_inc(v_infoState_5837_);
lean_inc(v_messages_5836_);
lean_inc(v_recordedDeps_5835_);
lean_inc(v_cache_5834_);
lean_inc(v_traceState_5829_);
lean_inc(v_auxDeclNGen_5833_);
lean_inc(v_ngen_5832_);
lean_inc(v_nextMacroScope_5831_);
lean_inc(v_env_5830_);
lean_dec(v___x_5828_);
v___x_5840_ = lean_box(0);
v_isShared_5841_ = v_isSharedCheck_5858_;
goto v_resetjp_5839_;
}
v_resetjp_5839_:
{
uint64_t v_tid_5842_; lean_object* v_traces_5843_; lean_object* v___x_5845_; uint8_t v_isShared_5846_; uint8_t v_isSharedCheck_5857_; 
v_tid_5842_ = lean_ctor_get_uint64(v_traceState_5829_, sizeof(void*)*1);
v_traces_5843_ = lean_ctor_get(v_traceState_5829_, 0);
v_isSharedCheck_5857_ = !lean_is_exclusive(v_traceState_5829_);
if (v_isSharedCheck_5857_ == 0)
{
v___x_5845_ = v_traceState_5829_;
v_isShared_5846_ = v_isSharedCheck_5857_;
goto v_resetjp_5844_;
}
else
{
lean_inc(v_traces_5843_);
lean_dec(v_traceState_5829_);
v___x_5845_ = lean_box(0);
v_isShared_5846_ = v_isSharedCheck_5857_;
goto v_resetjp_5844_;
}
v_resetjp_5844_:
{
lean_object* v___x_5847_; lean_object* v___x_5849_; 
v___x_5847_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_5788_, v_traces_5843_);
lean_dec_ref(v_traces_5843_);
if (v_isShared_5846_ == 0)
{
lean_ctor_set(v___x_5845_, 0, v___x_5847_);
v___x_5849_ = v___x_5845_;
goto v_reusejp_5848_;
}
else
{
lean_object* v_reuseFailAlloc_5856_; 
v_reuseFailAlloc_5856_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5856_, 0, v___x_5847_);
lean_ctor_set_uint64(v_reuseFailAlloc_5856_, sizeof(void*)*1, v_tid_5842_);
v___x_5849_ = v_reuseFailAlloc_5856_;
goto v_reusejp_5848_;
}
v_reusejp_5848_:
{
lean_object* v___x_5851_; 
if (v_isShared_5841_ == 0)
{
lean_ctor_set(v___x_5840_, 4, v___x_5849_);
v___x_5851_ = v___x_5840_;
goto v_reusejp_5850_;
}
else
{
lean_object* v_reuseFailAlloc_5855_; 
v_reuseFailAlloc_5855_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5855_, 0, v_env_5830_);
lean_ctor_set(v_reuseFailAlloc_5855_, 1, v_nextMacroScope_5831_);
lean_ctor_set(v_reuseFailAlloc_5855_, 2, v_ngen_5832_);
lean_ctor_set(v_reuseFailAlloc_5855_, 3, v_auxDeclNGen_5833_);
lean_ctor_set(v_reuseFailAlloc_5855_, 4, v___x_5849_);
lean_ctor_set(v_reuseFailAlloc_5855_, 5, v_cache_5834_);
lean_ctor_set(v_reuseFailAlloc_5855_, 6, v_recordedDeps_5835_);
lean_ctor_set(v_reuseFailAlloc_5855_, 7, v_messages_5836_);
lean_ctor_set(v_reuseFailAlloc_5855_, 8, v_infoState_5837_);
lean_ctor_set(v_reuseFailAlloc_5855_, 9, v_snapshotTasks_5838_);
v___x_5851_ = v_reuseFailAlloc_5855_;
goto v_reusejp_5850_;
}
v_reusejp_5850_:
{
lean_object* v___x_5852_; lean_object* v___y_5853_; uint8_t v___y_5854_; 
v___x_5852_ = lean_st_ref_put(v___y_5794_, v___x_5851_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__1_spec__2___redArg(v_fst_5796_);
v___y_5853_ = _res.v0;
v___y_5854_ = _res.v1;
}
lean_dec(v_fst_5796_);
struct lean_results_1 _res = {v___y_5853_, v___y_5854_};
return _res;
}
}
}
}
}
else
{
goto v___jp_5821_;
}
}
else
{
goto v___jp_5821_;
}
}
v___jp_5859_:
{
double v___x_5861_; double v___x_5862_; double v___x_5863_; uint8_t v___x_5864_; 
v___x_5861_ = lean_unbox_float(v_snd_5807_);
v___x_5862_ = lean_unbox_float(v_fst_5806_);
v___x_5863_ = lean_float_sub(v___x_5861_, v___x_5862_);
v___x_5864_ = lean_float_decLt(v___y_5860_, v___x_5863_);
v___y_5827_ = v___x_5864_;
goto v___jp_5826_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2___boxed(lean_object* v_cls_5875_, lean_object* v_collapsed_5876_, lean_object* v_tag_5877_, lean_object* v_opts_5878_, lean_object* v_clsEnabled_5879_, lean_object* v_oldTraces_5880_, lean_object* v_msg_5881_, lean_object* v_resStartStop_5882_, lean_object* v___y_5883_, lean_object* v___y_5884_, lean_object* v___y_5885_, lean_object* v___y_5886_, lean_object* v___y_5887_){
_start:
{
uint8_t v_collapsed_boxed_5888_; uint8_t v_clsEnabled_boxed_5889_; lean_object* v_res_5890_; 
v_collapsed_boxed_5888_ = lean_unbox(v_collapsed_5876_);
v_clsEnabled_boxed_5889_ = lean_unbox(v_clsEnabled_5879_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2(v_cls_5875_, v_collapsed_boxed_5888_, v_tag_5877_, v_opts_5878_, v_clsEnabled_boxed_5889_, v_oldTraces_5880_, v_msg_5881_, v_resStartStop_5882_, v___y_5883_, v___y_5884_, v___y_5885_, v___y_5886_);
v_res_5890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5890_, 0, _res.v0);
}
lean_dec(v___y_5886_);
lean_dec_ref(v___y_5885_);
lean_dec(v___y_5884_);
lean_dec_ref(v___y_5883_);
lean_dec_ref(v_opts_5878_);
return v_res_5890_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Cbv_cbvDecideGoal(lean_object* v_m_5892_, lean_object* v_a_5893_, lean_object* v_a_5894_, lean_object* v_a_5895_, lean_object* v_a_5896_){
_start:
{
lean_object* v_toCold_5898_; lean_object* v_options_5899_; lean_object* v_inheritedTraceOptions_5900_; uint8_t v_hasTrace_5901_; lean_object* v_cls_5902_; 
v_toCold_5898_ = lean_ctor_get(v_a_5895_, 0);
v_options_5899_ = lean_ctor_get(v_toCold_5898_, 2);
v_inheritedTraceOptions_5900_ = lean_ctor_get(v_toCold_5898_, 11);
v_hasTrace_5901_ = lean_ctor_get_uint8(v_options_5899_, sizeof(void*)*1);
v_cls_5902_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__0));
if (v_hasTrace_5901_ == 0)
{
lean_object* v___x_5903_; lean_object* v___x_5904_; lean_object* v___x_5905_; lean_object* v___x_5906_; lean_object* v___x_5907_; lean_object* v___f_5908_; 
v___x_5903_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_5895_);
v___x_5904_ = l_Lean_Meta_Tactic_Cbv_cbv_maxSteps;
v___x_5905_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v___x_5903_, v___x_5904_);
lean_dec_ref(v___x_5903_);
v___x_5906_ = lean_unsigned_to_nat(2u);
v___x_5907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5907_, 0, v___x_5905_);
lean_ctor_set(v___x_5907_, 1, v___x_5906_);
v___f_5908_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__1___boxed), 10, 3);
lean_closure_set(v___f_5908_, 0, v_m_5892_);
lean_closure_set(v___f_5908_, 1, v___x_5907_);
lean_closure_set(v___f_5908_, 2, v_cls_5902_);
return l_Lean_Meta_Sym_SymM_run___redArg(v___f_5908_, v_a_5893_, v_a_5894_, v_a_5895_, v_a_5896_);
}
else
{
lean_object* v___f_5911_; lean_object* v___x_5912_; lean_object* v___x_5913_; uint8_t v___x_5914_; lean_object* v___y_5916_; lean_object* v___y_5917_; lean_object* v_a_5918_; lean_object* v___y_5932_; lean_object* v___y_5933_; lean_object* v_a_5934_; 
v___f_5911_ = ((lean_object*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___closed__0));
v___x_5912_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_tryEquations_spec__0___redArg___closed__0));
v___x_5913_ = lean_obj_once(&l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1, &l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1_once, _init_l_Lean_Meta_Tactic_Cbv_cbvEntry___closed__1);
v___x_5914_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5900_, v_options_5899_, v___x_5913_);
if (v___x_5914_ == 0)
{
lean_object* v___x_5973_; uint8_t v___x_5974_; 
v___x_5973_ = l_Lean_trace_profiler;
v___x_5974_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_options_5899_, v___x_5973_);
if (v___x_5974_ == 0)
{
lean_object* v___x_5975_; lean_object* v___x_5976_; lean_object* v___x_5977_; lean_object* v___x_5978_; lean_object* v___x_5979_; lean_object* v___x_5980_; lean_object* v___f_5981_; 
v___x_5975_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_5895_);
v___x_5976_ = l_Lean_Meta_Tactic_Cbv_cbv_maxSteps;
v___x_5977_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v___x_5975_, v___x_5976_);
lean_dec_ref(v___x_5975_);
v___x_5978_ = lean_unsigned_to_nat(2u);
v___x_5979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5979_, 0, v___x_5977_);
lean_ctor_set(v___x_5979_, 1, v___x_5978_);
v___x_5980_ = lean_box(v_hasTrace_5901_);
v___f_5981_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__4___boxed), 11, 4);
lean_closure_set(v___f_5981_, 0, v_m_5892_);
lean_closure_set(v___f_5981_, 1, v___x_5980_);
lean_closure_set(v___f_5981_, 2, v___x_5979_);
lean_closure_set(v___f_5981_, 3, v_cls_5902_);
return l_Lean_Meta_Sym_SymM_run___redArg(v___f_5981_, v_a_5893_, v_a_5894_, v_a_5895_, v_a_5896_);
}
else
{
goto v___jp_5944_;
}
}
else
{
goto v___jp_5944_;
}
v___jp_5915_:
{
lean_object* v___x_5919_; double v___x_5920_; double v___x_5921_; double v___x_5922_; double v___x_5923_; double v___x_5924_; lean_object* v___x_5925_; lean_object* v___x_5926_; lean_object* v___x_5927_; lean_object* v___x_5928_; 
v___x_5919_ = lean_io_mono_nanos_now();
v___x_5920_ = lean_float_of_nat(v___y_5917_);
lean_dec(v___y_5917_);
v___x_5921_ = lean_float_of_bits(4741671816366391296ULL);
v___x_5922_ = lean_float_div(v___x_5920_, v___x_5921_);
v___x_5923_ = lean_float_of_nat(v___x_5919_);
lean_dec(v___x_5919_);
v___x_5924_ = lean_float_div(v___x_5923_, v___x_5921_);
v___x_5925_ = lean_box_float(v___x_5922_);
v___x_5926_ = lean_box_float(v___x_5924_);
v___x_5927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5927_, 0, v___x_5925_);
lean_ctor_set(v___x_5927_, 1, v___x_5926_);
v___x_5928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5928_, 0, v_a_5918_);
lean_ctor_set(v___x_5928_, 1, v___x_5927_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2(v_cls_5902_, v_hasTrace_5901_, v___x_5912_, v_options_5899_, v___x_5914_, v___y_5916_, v___f_5911_, v___x_5928_, v_a_5893_, v_a_5894_, v_a_5895_, v_a_5896_);
}
v___jp_5931_:
{
lean_object* v___x_5935_; double v___x_5936_; double v___x_5937_; lean_object* v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; 
v___x_5935_ = lean_io_get_num_heartbeats();
v___x_5936_ = lean_float_of_nat(v___y_5933_);
lean_dec(v___y_5933_);
v___x_5937_ = lean_float_of_nat(v___x_5935_);
lean_dec(v___x_5935_);
v___x_5938_ = lean_box_float(v___x_5936_);
v___x_5939_ = lean_box_float(v___x_5937_);
v___x_5940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5940_, 0, v___x_5938_);
lean_ctor_set(v___x_5940_, 1, v___x_5939_);
v___x_5941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5941_, 0, v_a_5934_);
lean_ctor_set(v___x_5941_, 1, v___x_5940_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__2(v_cls_5902_, v_hasTrace_5901_, v___x_5912_, v_options_5899_, v___x_5914_, v___y_5932_, v___f_5911_, v___x_5941_, v_a_5893_, v_a_5894_, v_a_5895_, v_a_5896_);
}
v___jp_5944_:
{
lean_object* v___y_5945_; uint8_t v___y_5946_; lean_object* v___x_5947_; uint8_t v___x_5948_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_Cbv_cbvEntry_spec__0___redArg(v_a_5896_);
v___y_5945_ = _res.v0;
v___y_5946_ = _res.v1;
}
v___x_5947_ = l_Lean_trace_profiler_useHeartbeats;
v___x_5948_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__1(v_options_5899_, v___x_5947_);
if (v___x_5948_ == 0)
{
lean_object* v___x_5949_; lean_object* v___x_5950_; lean_object* v___x_5951_; lean_object* v___x_5952_; lean_object* v___x_5953_; lean_object* v___x_5954_; lean_object* v___x_5955_; lean_object* v___f_5956_; lean_object* v___y_5957_; uint8_t v___y_5958_; 
v___x_5949_ = lean_io_mono_nanos_now();
v___x_5950_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_5895_);
v___x_5951_ = l_Lean_Meta_Tactic_Cbv_cbv_maxSteps;
v___x_5952_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v___x_5950_, v___x_5951_);
lean_dec_ref(v___x_5950_);
v___x_5953_ = lean_unsigned_to_nat(2u);
v___x_5954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5954_, 0, v___x_5952_);
lean_ctor_set(v___x_5954_, 1, v___x_5953_);
v___x_5955_ = lean_box(v_hasTrace_5901_);
v___f_5956_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__4___boxed), 11, 4);
lean_closure_set(v___f_5956_, 0, v_m_5892_);
lean_closure_set(v___f_5956_, 1, v___x_5955_);
lean_closure_set(v___f_5956_, 2, v___x_5954_);
lean_closure_set(v___f_5956_, 3, v_cls_5902_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymM_run___redArg(v___f_5956_, v_a_5893_, v_a_5894_, v_a_5895_, v_a_5896_);
v___y_5957_ = _res.v0;
v___y_5958_ = _res.v1;
}
if (v___y_5958_ == 0)
{
lean_object* v___x_5959_; 
v___x_5959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5959_, 0, v___y_5957_);
v___y_5916_ = v___y_5945_;
v___y_5917_ = v___x_5949_;
v_a_5918_ = v___x_5959_;
goto v___jp_5915_;
}
else
{
lean_object* v___x_5960_; 
v___x_5960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5960_, 0, v___y_5957_);
v___y_5916_ = v___y_5945_;
v___y_5917_ = v___x_5949_;
v_a_5918_ = v___x_5960_;
goto v___jp_5915_;
}
}
else
{
lean_object* v___x_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; lean_object* v___x_5966_; lean_object* v___x_5967_; lean_object* v___f_5968_; lean_object* v___y_5969_; uint8_t v___y_5970_; 
v___x_5961_ = lean_io_get_num_heartbeats();
v___x_5962_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_5895_);
v___x_5963_ = l_Lean_Meta_Tactic_Cbv_cbv_maxSteps;
v___x_5964_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_handleProj_spec__2_spec__5(v___x_5962_, v___x_5963_);
lean_dec_ref(v___x_5962_);
v___x_5965_ = lean_unsigned_to_nat(2u);
v___x_5966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5966_, 0, v___x_5964_);
lean_ctor_set(v___x_5966_, 1, v___x_5965_);
v___x_5967_ = lean_box(v___x_5948_);
v___f_5968_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___lam__6___boxed), 11, 4);
lean_closure_set(v___f_5968_, 0, v_m_5892_);
lean_closure_set(v___f_5968_, 1, v___x_5967_);
lean_closure_set(v___f_5968_, 2, v___x_5966_);
lean_closure_set(v___f_5968_, 3, v_cls_5902_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymM_run___redArg(v___f_5968_, v_a_5893_, v_a_5894_, v_a_5895_, v_a_5896_);
v___y_5969_ = _res.v0;
v___y_5970_ = _res.v1;
}
if (v___y_5970_ == 0)
{
lean_object* v___x_5971_; 
v___x_5971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5971_, 0, v___y_5969_);
v___y_5932_ = v___y_5945_;
v___y_5933_ = v___x_5961_;
v_a_5934_ = v___x_5971_;
goto v___jp_5931_;
}
else
{
lean_object* v___x_5972_; 
v___x_5972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5972_, 0, v___y_5969_);
v___y_5932_ = v___y_5945_;
v___y_5933_ = v___x_5961_;
v_a_5934_ = v___x_5972_;
goto v___jp_5931_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Cbv_cbvDecideGoal___boxed(lean_object* v_m_5984_, lean_object* v_a_5985_, lean_object* v_a_5986_, lean_object* v_a_5987_, lean_object* v_a_5988_, lean_object* v_a_5989_){
_start:
{
lean_object* v_res_5990_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Cbv_cbvDecideGoal(v_m_5984_, v_a_5985_, v_a_5986_, v_a_5987_, v_a_5988_);
v_res_5990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5990_, 0, _res.v0);
}
lean_dec(v_a_5988_);
lean_dec_ref(v_a_5987_);
lean_dec(v_a_5986_);
lean_dec_ref(v_a_5985_);
return v_res_5990_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0(lean_object* v_00_u03b1_5991_, lean_object* v_msg_5992_, lean_object* v___y_5993_, lean_object* v___y_5994_, lean_object* v___y_5995_, lean_object* v___y_5996_, lean_object* v___y_5997_, lean_object* v___y_5998_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___redArg(v_msg_5992_, v___y_5995_, v___y_5996_, v___y_5997_, v___y_5998_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0___boxed(lean_object* v_00_u03b1_6002_, lean_object* v_msg_6003_, lean_object* v___y_6004_, lean_object* v___y_6005_, lean_object* v___y_6006_, lean_object* v___y_6007_, lean_object* v___y_6008_, lean_object* v___y_6009_, lean_object* v___y_6010_){
_start:
{
lean_object* v_res_6011_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__0(v_00_u03b1_6002_, v_msg_6003_, v___y_6004_, v___y_6005_, v___y_6006_, v___y_6007_, v___y_6008_, v___y_6009_);
v_res_6011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6011_, 0, _res.v0);
}
lean_dec(v___y_6009_);
lean_dec_ref(v___y_6008_);
lean_dec(v___y_6007_);
lean_dec_ref(v___y_6006_);
lean_dec(v___y_6005_);
lean_dec_ref(v___y_6004_);
return v_res_6011_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1(lean_object* v_cls_6012_, lean_object* v_msg_6013_, lean_object* v___y_6014_, lean_object* v___y_6015_, lean_object* v___y_6016_, lean_object* v___y_6017_, lean_object* v___y_6018_, lean_object* v___y_6019_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1___redArg(v_cls_6012_, v_msg_6013_, v___y_6016_, v___y_6017_, v___y_6018_, v___y_6019_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1___boxed(lean_object* v_cls_6023_, lean_object* v_msg_6024_, lean_object* v___y_6025_, lean_object* v___y_6026_, lean_object* v___y_6027_, lean_object* v___y_6028_, lean_object* v___y_6029_, lean_object* v___y_6030_, lean_object* v___y_6031_){
_start:
{
lean_object* v_res_6032_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_Cbv_cbvDecideGoal_spec__1(v_cls_6023_, v_msg_6024_, v___y_6025_, v___y_6026_, v___y_6027_, v___y_6028_, v___y_6029_, v___y_6030_);
v_res_6032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6032_, 0, _res.v0);
}
lean_dec(v___y_6030_);
lean_dec_ref(v___y_6029_);
lean_dec(v___y_6028_);
lean_dec_ref(v___y_6027_);
lean_dec(v___y_6026_);
lean_dec_ref(v___y_6025_);
return v_res_6032_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_Opaque(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_ControlFlow(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_Core(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_Array(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_String(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_TheoremsLookup(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_CbvEvalExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_CbvSimproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Assert(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Cbv_Main(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_Opaque(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_TheoremsLookup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_CbvEvalExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_CbvSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_1624789814____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Tactic_Cbv_cbv_warning = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Tactic_Cbv_cbv_warning);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Cbv_Main_0__Lean_Meta_Tactic_Cbv_initFn_00___x40_Lean_Meta_Tactic_Cbv_Main_2158550632____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Tactic_Cbv_cbv_maxSteps = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Tactic_Cbv_cbv_maxSteps);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Cbv_Main(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_Opaque(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_ControlFlow(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_Core(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_Array(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_String(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_TheoremsLookup(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_CbvEvalExt(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cbv_CbvSimproc(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Assert(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Cbv_Main(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_Opaque(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_BuiltinCbvSimprocs_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_TheoremsLookup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_CbvEvalExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cbv_CbvSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Assert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cbv_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Cbv_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Cbv_Main(builtin);
}
#ifdef __cplusplus
}
#endif
