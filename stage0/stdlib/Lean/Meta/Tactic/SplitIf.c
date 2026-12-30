// Lean compiler output
// Module: Lean.Meta.Tactic.SplitIf
// Imports: public import Lean.Meta.Tactic.Cases public import Lean.Meta.Tactic.Simp.Rewrite import Lean.Meta.Tactic.Simp.Main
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_local_ctx_num_indices(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_mkPtrSet___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isExplicit(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_arity(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getBoundedAppFn(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isMatcherAppCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isIte(lean_object*);
uint8_t l_Lean_Expr_isDIte(lean_object*);
struct lean_results_1 l_Lean_MVarId_byCasesDec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getSimpCongrTheorems___redArg(lean_object*);
extern lean_object* l_Lean_Meta_Simp_neutralConfig;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
struct lean_results_1 l_Lean_Meta_Simp_mkContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Meta_DiscrTree_empty___redArg();
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_index(lean_object*);
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_mkDecide(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* lean_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_trySynthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Result_getProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_Simprocs_addCore(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_simpLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_ImportedConsts_empty___redArg();
struct lean_results_1 l_Lean_Meta_SimpTheorems_addConst(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_simpTarget(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instBEqPtr___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_instHashablePtr___redArg___lam__0___boxed(lean_object*);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ite_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ite_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ite_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ite_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_match_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_match_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_match_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_match_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_both_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_both_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_both_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_both_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_SplitKind_considerIte(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_considerIte___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_SplitKind_considerMatch(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_considerMatch___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqPtr___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashablePtr___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FindSplitImpl_checkVisited___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FindSplitImpl_checkVisited___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FindSplitImpl_checkVisited(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FindSplitImpl_checkVisited___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f___closed__0_value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FindSplitImpl_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FindSplitImpl_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "split"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 90, 54, 167, 41, 130, 106, 252)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(146, 27, 182, 221, 54, 36, 194, 80)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "candidate:"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_findSplit_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_findSplit_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "backward"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 7, 10, 91, 49, 15, 80, 52)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 103, .m_capacity = 103, .m_length = 102, .m_data = "use the old semantics for the `split` tactic where nested `if-then-else` terms could be simplified too"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(32, 38, 242, 87, 165, 12, 140, 145)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(102, 141, 87, 76, 47, 100, 236, 116)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_backward_split;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1(lean_object*);
static lean_once_cell_t l_Lean_Meta_SplitIf_getSimpContext___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__0;
static lean_once_cell_t l_Lean_Meta_SplitIf_getSimpContext___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__1;
static const lean_array_object l_Lean_Meta_SplitIf_getSimpContext___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__2 = (const lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__2_value;
static lean_once_cell_t l_Lean_Meta_SplitIf_getSimpContext___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__3;
static lean_once_cell_t l_Lean_Meta_SplitIf_getSimpContext___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__4;
static lean_once_cell_t l_Lean_Meta_SplitIf_getSimpContext___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__5;
static lean_once_cell_t l_Lean_Meta_SplitIf_getSimpContext___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__6;
static const lean_string_object l_Lean_Meta_SplitIf_getSimpContext___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ite_eq_left"};
static const lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__7 = (const lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__7_value;
static const lean_ctor_object l_Lean_Meta_SplitIf_getSimpContext___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__7_value),LEAN_SCALAR_PTR_LITERAL(224, 237, 116, 5, 155, 59, 56, 160)}};
static const lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__8 = (const lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__8_value;
static const lean_string_object l_Lean_Meta_SplitIf_getSimpContext___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ite_eq_right"};
static const lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__9 = (const lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__9_value;
static const lean_ctor_object l_Lean_Meta_SplitIf_getSimpContext___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__9_value),LEAN_SCALAR_PTR_LITERAL(61, 39, 8, 237, 213, 91, 107, 69)}};
static const lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__10 = (const lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__10_value;
static const lean_string_object l_Lean_Meta_SplitIf_getSimpContext___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "dite_eq_left"};
static const lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__11 = (const lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__11_value;
static const lean_ctor_object l_Lean_Meta_SplitIf_getSimpContext___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__11_value),LEAN_SCALAR_PTR_LITERAL(239, 169, 41, 13, 119, 67, 249, 86)}};
static const lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__12 = (const lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__12_value;
static const lean_string_object l_Lean_Meta_SplitIf_getSimpContext___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "dite_eq_right"};
static const lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__13 = (const lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__13_value;
static const lean_ctor_object l_Lean_Meta_SplitIf_getSimpContext___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__13_value),LEAN_SCALAR_PTR_LITERAL(138, 158, 15, 234, 166, 144, 231, 97)}};
static const lean_object* l_Lean_Meta_SplitIf_getSimpContext___closed__14 = (const lean_object*)&l_Lean_Meta_SplitIf_getSimpContext___closed__14_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SplitIf_getSimpContext(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitIf_getSimpContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "not_not_intro"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(141, 174, 41, 152, 198, 172, 7, 80)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "of_decide_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(199, 143, 142, 104, 169, 34, 63, 25)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__6;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "splitIf"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(181, 95, 169, 53, 171, 116, 20, 182)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "discharge\? "};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__12;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__13_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__14;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "<not-available>"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__15_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__16_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__17_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__1_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "ite_cond_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__4_value),LEAN_SCALAR_PTR_LITERAL(9, 208, 77, 228, 243, 158, 228, 162)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "mpr_prop"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__1_value),LEAN_SCALAR_PTR_LITERAL(169, 177, 76, 157, 211, 15, 217, 219)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__4;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "mpr_not"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__5_value),LEAN_SCALAR_PTR_LITERAL(121, 56, 250, 51, 9, 123, 141, 181)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "dite_cond_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__8_value),LEAN_SCALAR_PTR_LITERAL(124, 27, 93, 224, 42, 131, 56, 201)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__0;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__2_value),((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__1_value;
static const lean_array_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__4_value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__5_value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__6_value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "SplitIf"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__7_value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(76, 221, 255, 40, 254, 93, 36, 145)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(77, 67, 39, 96, 166, 188, 81, 166)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__10_value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(56, 202, 4, 90, 23, 96, 207, 136)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__11_value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(148, 235, 194, 225, 124, 161, 64, 247)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__12_value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(167, 120, 249, 182, 103, 12, 98, 131)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "reduceIte'"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__13_value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__14_value),LEAN_SCALAR_PTR_LITERAL(244, 195, 180, 159, 75, 12, 135, 86)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__4_value),((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__16_value;
static const lean_array_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__16_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "reduceDIte'"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__13_value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__18_value),LEAN_SCALAR_PTR_LITERAL(167, 195, 231, 206, 69, 191, 167, 198)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__19_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SplitIf_mkDischarge_x3f___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitIf_mkDischarge_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SplitIf_mkDischarge_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitIf_mkDischarge_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "splitting on "};
static const lean_object* l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "could not find if to split:"};
static const lean_object* l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SplitIf_splitIfAt_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitIf_splitIfAt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Meta_simpIfTarget_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_simpIfTarget_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_Meta_simpIfTarget_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_simpIfTarget_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_simpIfTarget_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_simpIfTarget_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_simpIfTarget_spec__1___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_simpIfTarget___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpIfTarget___closed__0;
static lean_once_cell_t l_Lean_Meta_simpIfTarget___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpIfTarget___closed__1;
static lean_once_cell_t l_Lean_Meta_simpIfTarget___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpIfTarget___closed__2;
static lean_once_cell_t l_Lean_Meta_simpIfTarget___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpIfTarget___closed__3;
static lean_once_cell_t l_Lean_Meta_simpIfTarget___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpIfTarget___closed__4;
static lean_once_cell_t l_Lean_Meta_simpIfTarget___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpIfTarget___closed__5;
static const lean_string_object l_Lean_Meta_simpIfTarget___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Meta.Tactic.SplitIf"};
static const lean_object* l_Lean_Meta_simpIfTarget___closed__6 = (const lean_object*)&l_Lean_Meta_simpIfTarget___closed__6_value;
static const lean_string_object l_Lean_Meta_simpIfTarget___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.simpIfTarget"};
static const lean_object* l_Lean_Meta_simpIfTarget___closed__7 = (const lean_object*)&l_Lean_Meta_simpIfTarget___closed__7_value;
static const lean_string_object l_Lean_Meta_simpIfTarget___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Meta_simpIfTarget___closed__8 = (const lean_object*)&l_Lean_Meta_simpIfTarget___closed__8_value;
static lean_once_cell_t l_Lean_Meta_simpIfTarget___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpIfTarget___closed__9;
static const lean_array_object l_Lean_Meta_simpIfTarget___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_simpIfTarget___closed__10 = (const lean_object*)&l_Lean_Meta_simpIfTarget___closed__10_value;
static lean_once_cell_t l_Lean_Meta_simpIfTarget___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpIfTarget___closed__11;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_simpIfTarget(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpIfTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_simpIfLocalDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Meta.simpIfLocalDecl"};
static const lean_object* l_Lean_Meta_simpIfLocalDecl___closed__0 = (const lean_object*)&l_Lean_Meta_simpIfLocalDecl___closed__0_value;
static lean_once_cell_t l_Lean_Meta_simpIfLocalDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpIfLocalDecl___closed__1;
static lean_once_cell_t l_Lean_Meta_simpIfLocalDecl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpIfLocalDecl___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_simpIfLocalDecl(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpIfLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "failure"};
static const lean_object* l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 90, 54, 167, 41, 130, 106, 252)}};
static const lean_ctor_object l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 82, 27, 41, 121, 237, 120, 228)}};
static const lean_object* l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__2;
static const lean_string_object l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "`split` tactic failed to simplify target using new hypotheses Goals:\n"};
static const lean_object* l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__4;
static const lean_string_object l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitIfTarget_x3f___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitIfTarget_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitIfTarget_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitIfTarget_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitIfLocalDecl_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitIfLocalDecl_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitIfLocalDecl_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitIfLocalDecl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__12_value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(81, 137, 76, 163, 76, 115, 6, 53)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(60, 24, 105, 171, 156, 89, 145, 146)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(221, 224, 164, 228, 171, 225, 60, 201)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(181, 248, 17, 89, 207, 85, 0, 88)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(140, 203, 248, 13, 200, 236, 3, 225)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(79, 37, 36, 7, 71, 199, 210, 30)}};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Lean_Meta_SplitKind_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lean_Meta_SplitKind_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Lean_Meta_SplitKind_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ite_elim___redArg(lean_object* v_ite_22_){
_start:
{
lean_inc(v_ite_22_);
return v_ite_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ite_elim___redArg___boxed(lean_object* v_ite_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_Meta_SplitKind_ite_elim___redArg(v_ite_23_);
lean_dec(v_ite_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ite_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_ite_28_){
_start:
{
lean_inc(v_ite_28_);
return v_ite_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_ite_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_ite_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Lean_Meta_SplitKind_ite_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_ite_32_);
lean_dec(v_ite_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_match_elim___redArg(lean_object* v_match_35_){
_start:
{
lean_inc(v_match_35_);
return v_match_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_match_elim___redArg___boxed(lean_object* v_match_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_Meta_SplitKind_match_elim___redArg(v_match_36_);
lean_dec(v_match_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_match_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_match_41_){
_start:
{
lean_inc(v_match_41_);
return v_match_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_match_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_match_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Lean_Meta_SplitKind_match_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_match_45_);
lean_dec(v_match_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_both_elim___redArg(lean_object* v_both_48_){
_start:
{
lean_inc(v_both_48_);
return v_both_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_both_elim___redArg___boxed(lean_object* v_both_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_Meta_SplitKind_both_elim___redArg(v_both_49_);
lean_dec(v_both_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_both_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_both_54_){
_start:
{
lean_inc(v_both_54_);
return v_both_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_both_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_both_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Lean_Meta_SplitKind_both_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_both_58_);
lean_dec(v_both_58_);
return v_res_60_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_SplitKind_considerIte(uint8_t v_x_61_){
_start:
{
switch(v_x_61_)
{
case 0:
{
uint8_t v___x_62_; 
v___x_62_ = 1;
return v___x_62_;
}
case 2:
{
uint8_t v___x_63_; 
v___x_63_ = 1;
return v___x_63_;
}
default: 
{
uint8_t v___x_64_; 
v___x_64_ = 0;
return v___x_64_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_considerIte___boxed(lean_object* v_x_65_){
_start:
{
uint8_t v_x_22__boxed_66_; uint8_t v_res_67_; lean_object* v_r_68_; 
v_x_22__boxed_66_ = lean_unbox(v_x_65_);
v_res_67_ = l_Lean_Meta_SplitKind_considerIte(v_x_22__boxed_66_);
v_r_68_ = lean_box(v_res_67_);
return v_r_68_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_SplitKind_considerMatch(uint8_t v_x_69_){
_start:
{
switch(v_x_69_)
{
case 1:
{
uint8_t v___x_70_; 
v___x_70_ = 1;
return v___x_70_;
}
case 2:
{
uint8_t v___x_71_; 
v___x_71_ = 1;
return v___x_71_;
}
default: 
{
uint8_t v___x_72_; 
v___x_72_ = 0;
return v___x_72_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitKind_considerMatch___boxed(lean_object* v_x_73_){
_start:
{
uint8_t v_x_22__boxed_74_; uint8_t v_res_75_; lean_object* v_r_76_; 
v_x_22__boxed_74_ = lean_unbox(v_x_73_);
v_res_75_ = l_Lean_Meta_SplitKind_considerMatch(v_x_22__boxed_74_);
v_r_76_ = lean_box(v_res_75_);
return v_r_76_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0___redArg(lean_object* v_a_77_, lean_object* v_x_78_){
_start:
{
if (!lean_is_scalar(v_x_78_))
{
lean_object* v_key_80_; lean_object* v_tail_81_; uint8_t v___x_82_; 
v_key_80_ = lean_ctor_get(v_x_78_, 0);
v_tail_81_ = lean_ctor_get(v_x_78_, 2);
v___x_82_ = lean_expr_eqv(v_key_80_, v_a_77_);
if (v___x_82_ == 0)
{
v_x_78_ = v_tail_81_;
goto _start;
}
else
{
return v___x_82_;
}
}
else
{
uint8_t v___x_79_; 
v___x_79_ = 0;
return v___x_79_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_a_84_, lean_object* v_x_85_){
_start:
{
uint8_t v_res_86_; lean_object* v_r_87_; 
v_res_86_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0___redArg(v_a_84_, v_x_85_);
lean_dec(v_x_85_);
lean_dec_ref(v_a_84_);
v_r_87_ = lean_box(v_res_86_);
return v_r_87_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0___redArg(lean_object* v_m_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_buckets_90_; lean_object* v___x_91_; uint64_t v___x_92_; uint64_t v___x_93_; uint64_t v___x_94_; uint64_t v_fold_95_; uint64_t v___x_96_; uint64_t v___x_97_; uint64_t v___x_98_; size_t v___x_99_; size_t v___x_100_; size_t v___x_101_; size_t v___x_102_; size_t v___x_103_; lean_object* v___x_104_; uint8_t v___x_105_; 
v_buckets_90_ = lean_ctor_get(v_m_88_, 1);
v___x_91_ = lean_array_get_size(v_buckets_90_);
v___x_92_ = l_Lean_Expr_hash(v_a_89_);
v___x_93_ = 32ULL;
v___x_94_ = lean_uint64_shift_right(v___x_92_, v___x_93_);
v_fold_95_ = lean_uint64_xor(v___x_92_, v___x_94_);
v___x_96_ = 16ULL;
v___x_97_ = lean_uint64_shift_right(v_fold_95_, v___x_96_);
v___x_98_ = lean_uint64_xor(v_fold_95_, v___x_97_);
v___x_99_ = lean_uint64_to_usize(v___x_98_);
v___x_100_ = lean_usize_of_nat(v___x_91_);
v___x_101_ = ((size_t)1ULL);
v___x_102_ = lean_usize_sub(v___x_100_, v___x_101_);
v___x_103_ = lean_usize_land(v___x_99_, v___x_102_);
v___x_104_ = lean_array_uget_borrowed(v_buckets_90_, v___x_103_);
v___x_105_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0___redArg(v_a_89_, v___x_104_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0___redArg___boxed(lean_object* v_m_106_, lean_object* v_a_107_){
_start:
{
uint8_t v_res_108_; lean_object* v_r_109_; 
v_res_108_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0___redArg(v_m_106_, v_a_107_);
lean_dec_ref(v_a_107_);
lean_dec_ref(v_m_106_);
v_r_109_ = lean_box(v_res_108_);
return v_r_109_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg(lean_object* v_upperBound_118_, lean_object* v___y_119_, lean_object* v_a_120_, lean_object* v_b_121_){
_start:
{
uint8_t v___x_122_; 
v___x_122_ = lean_nat_dec_lt(v_a_120_, v_upperBound_118_);
if (v___x_122_ == 0)
{
lean_dec(v_a_120_);
lean_inc_ref(v_b_121_);
return v_b_121_;
}
else
{
lean_object* v___x_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_123_ = l_Lean_instInhabitedExpr;
v___x_124_ = lean_array_get_borrowed(v___x_123_, v___y_119_, v_a_120_);
v___x_125_ = l_Lean_Expr_hasLooseBVars(v___x_124_);
if (v___x_125_ == 0)
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_126_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__0));
v___x_127_ = lean_unsigned_to_nat(1u);
v___x_128_ = lean_nat_add(v_a_120_, v___x_127_);
lean_dec(v_a_120_);
v_a_120_ = v___x_128_;
v_b_121_ = v___x_126_;
goto _start;
}
else
{
lean_object* v___x_130_; 
lean_dec(v_a_120_);
v___x_130_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__2));
return v___x_130_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___boxed(lean_object* v_upperBound_131_, lean_object* v___y_132_, lean_object* v_a_133_, lean_object* v_b_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg(v_upperBound_131_, v___y_132_, v_a_133_, v_b_134_);
lean_dec_ref(v_b_134_);
lean_dec_ref(v___y_132_);
lean_dec(v_upperBound_131_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f(lean_object* v_env_144_, lean_object* v_ctx_145_, lean_object* v_e_146_){
_start:
{
lean_object* v_exceptionSet_147_; uint8_t v_kind_148_; lean_object* v_e_150_; lean_object* v___y_155_; lean_object* v___y_156_; uint8_t v___y_179_; uint8_t v___x_188_; 
v_exceptionSet_147_ = lean_ctor_get(v_ctx_145_, 0);
v_kind_148_ = lean_ctor_get_uint8(v_ctx_145_, sizeof(void*)*1);
v___x_188_ = l_Lean_Meta_SplitKind_considerIte(v_kind_148_);
if (v___x_188_ == 0)
{
goto v___jp_168_;
}
else
{
lean_object* v___x_189_; uint8_t v___x_190_; 
v___x_189_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__2));
v___x_190_ = l_Lean_Expr_isAppOf(v_e_146_, v___x_189_);
if (v___x_190_ == 0)
{
lean_object* v___x_191_; uint8_t v___x_192_; 
v___x_191_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__4));
v___x_192_ = l_Lean_Expr_isAppOf(v_e_146_, v___x_191_);
if (v___x_192_ == 0)
{
goto v___jp_168_;
}
else
{
v___y_179_ = v___x_192_;
goto v___jp_178_;
}
}
else
{
v___y_179_ = v___x_190_;
goto v___jp_178_;
}
}
v___jp_149_:
{
uint8_t v___x_151_; 
v___x_151_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0___redArg(v_exceptionSet_147_, v_e_150_);
if (v___x_151_ == 0)
{
lean_object* v___x_152_; 
v___x_152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_152_, 0, v_e_150_);
return v___x_152_;
}
else
{
lean_object* v___x_153_; 
lean_dec_ref(v_e_150_);
v___x_153_ = lean_box(0);
return v___x_153_;
}
}
v___jp_154_:
{
lean_object* v_numDiscrs_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v_fst_162_; 
v_numDiscrs_157_ = lean_ctor_get(v___y_155_, 1);
v___x_158_ = l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(v___y_155_);
v___x_159_ = lean_nat_add(v___x_158_, v_numDiscrs_157_);
v___x_160_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__0));
v___x_161_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg(v___x_159_, v___y_156_, v___x_158_, v___x_160_);
lean_dec(v___x_159_);
v_fst_162_ = lean_ctor_get(v___x_161_, 0);
lean_inc(v_fst_162_);
lean_dec_ref(v___x_161_);
if (!lean_is_scalar(v_fst_162_))
{
lean_object* v_val_167_; 
lean_dec_ref(v___y_156_);
lean_dec_ref(v___y_155_);
v_val_167_ = lean_ctor_get(v_fst_162_, 0);
lean_inc(v_val_167_);
lean_dec_ref_known(v_fst_162_, 1);
return v_val_167_;
}
else
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_163_ = lean_array_get_size(v___y_156_);
lean_dec_ref(v___y_156_);
v___x_164_ = l_Lean_Meta_Match_MatcherInfo_arity(v___y_155_);
lean_dec_ref(v___y_155_);
v___x_165_ = lean_nat_sub(v___x_163_, v___x_164_);
lean_dec(v___x_164_);
v___x_166_ = l_Lean_Expr_getBoundedAppFn(v___x_165_, v_e_146_);
v_e_150_ = v___x_166_;
goto v___jp_149_;
}
}
v___jp_168_:
{
uint8_t v___x_169_; 
v___x_169_ = l_Lean_Meta_SplitKind_considerMatch(v_kind_148_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; 
v___x_170_ = lean_box(0);
return v___x_170_;
}
else
{
lean_object* v___x_171_; 
v___x_171_ = l_Lean_Meta_isMatcherAppCore_x3f(v_env_144_, v_e_146_);
if (lean_obj_tag(v___x_171_) == 1)
{
lean_object* v_val_172_; uint8_t v___x_173_; 
v_val_172_ = lean_ctor_get(v___x_171_, 0);
lean_inc(v_val_172_);
lean_dec_ref_known(v___x_171_, 1);
v___x_173_ = l_Lean_Expr_isApp(v_e_146_);
if (v___x_173_ == 0)
{
lean_object* v___x_174_; 
v___x_174_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__0));
v___y_155_ = v_val_172_;
v___y_156_ = v___x_174_;
goto v___jp_154_;
}
else
{
lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_175_ = l_Lean_Expr_getAppNumArgs(v_e_146_);
v___x_176_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_175_, v_e_146_);
lean_dec(v___x_175_);
v___y_155_ = v_val_172_;
v___y_156_ = v___x_176_;
goto v___jp_154_;
}
}
else
{
lean_object* v___x_177_; 
lean_dec(v___x_171_);
v___x_177_ = lean_box(0);
return v___x_177_;
}
}
}
v___jp_178_:
{
lean_object* v_numArgs_180_; lean_object* v___x_181_; uint8_t v___x_182_; 
v_numArgs_180_ = l_Lean_Expr_getAppNumArgs(v_e_146_);
v___x_181_ = lean_unsigned_to_nat(5u);
v___x_182_ = lean_nat_dec_le(v___x_181_, v_numArgs_180_);
if (v___x_182_ == 0)
{
lean_dec(v_numArgs_180_);
goto v___jp_168_;
}
else
{
lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_183_ = lean_unsigned_to_nat(3u);
v___x_184_ = l_Lean_Expr_getRevArg_x21(v_e_146_, v___x_183_);
v___x_185_ = l_Lean_Expr_hasLooseBVars(v___x_184_);
lean_dec_ref(v___x_184_);
if (v___x_185_ == 0)
{
if (v___y_179_ == 0)
{
lean_dec(v_numArgs_180_);
goto v___jp_168_;
}
else
{
lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_186_ = lean_nat_sub(v_numArgs_180_, v___x_181_);
lean_dec(v_numArgs_180_);
v___x_187_ = l_Lean_Expr_getBoundedAppFn(v___x_186_, v_e_146_);
v_e_150_ = v___x_187_;
goto v___jp_149_;
}
}
else
{
lean_dec(v_numArgs_180_);
goto v___jp_168_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___boxed(lean_object* v_env_193_, lean_object* v_ctx_194_, lean_object* v_e_195_){
_start:
{
lean_object* v_res_196_; 
v_res_196_ = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f(v_env_193_, v_ctx_194_, v_e_195_);
lean_dec_ref(v_e_195_);
lean_dec_ref(v_ctx_194_);
lean_dec_ref(v_env_193_);
return v_res_196_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0(lean_object* v_00_u03b2_197_, lean_object* v_m_198_, lean_object* v_a_199_){
_start:
{
uint8_t v___x_200_; 
v___x_200_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0___redArg(v_m_198_, v_a_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0___boxed(lean_object* v_00_u03b2_201_, lean_object* v_m_202_, lean_object* v_a_203_){
_start:
{
uint8_t v_res_204_; lean_object* v_r_205_; 
v_res_204_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0(v_00_u03b2_201_, v_m_202_, v_a_203_);
lean_dec_ref(v_a_203_);
lean_dec_ref(v_m_202_);
v_r_205_ = lean_box(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1(lean_object* v_upperBound_206_, lean_object* v___y_207_, lean_object* v_inst_208_, lean_object* v_R_209_, lean_object* v_a_210_, lean_object* v_b_211_, lean_object* v_c_212_){
_start:
{
lean_object* v___x_213_; 
v___x_213_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg(v_upperBound_206_, v___y_207_, v_a_210_, v_b_211_);
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___boxed(lean_object* v_upperBound_214_, lean_object* v___y_215_, lean_object* v_inst_216_, lean_object* v_R_217_, lean_object* v_a_218_, lean_object* v_b_219_, lean_object* v_c_220_){
_start:
{
lean_object* v_res_221_; 
v_res_221_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1(v_upperBound_214_, v___y_215_, v_inst_216_, v_R_217_, v_a_218_, v_b_219_, v_c_220_);
lean_dec_ref(v_b_219_);
lean_dec_ref(v___y_215_);
lean_dec(v_upperBound_214_);
return v_res_221_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0(lean_object* v_00_u03b2_222_, lean_object* v_a_223_, lean_object* v_x_224_){
_start:
{
uint8_t v___x_225_; 
v___x_225_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0___redArg(v_a_223_, v_x_224_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_226_, lean_object* v_a_227_, lean_object* v_x_228_){
_start:
{
uint8_t v_res_229_; lean_object* v_r_230_; 
v_res_229_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__0_spec__0(v_00_u03b2_226_, v_a_227_, v_x_228_);
lean_dec(v_x_228_);
lean_dec_ref(v_a_227_);
v_r_230_ = lean_box(v_res_229_);
return v_r_230_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FindSplitImpl_checkVisited___redArg(lean_object* v_e_235_, lean_object* v_a_236_){
_start:
{
lean_object* v___f_238_; lean_object* v___f_239_; uint8_t v___x_240_; 
v___f_238_ = ((lean_object*)(l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__0));
v___f_239_ = ((lean_object*)(l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__1));
lean_inc_ref(v_e_235_);
v___x_240_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_238_, v___f_239_, v_a_236_, v_e_235_);
if (v___x_240_ == 0)
{
lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; uint8_t v_tag_245_; 
v___x_241_ = lean_box(0);
v___x_242_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___f_238_, v___f_239_, v_a_236_, v_e_235_, v___x_241_);
v___x_243_ = ((lean_object*)(l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__2));
v___x_244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_244_, 0, v___x_243_);
lean_ctor_set(v___x_244_, 1, v___x_242_);
v_tag_245_ = 0;
struct lean_results_1 _res = {v___x_244_, v_tag_245_};
return _res;
}
else
{
lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v_tag_248_; 
lean_dec_ref(v_e_235_);
v___x_246_ = lean_box(0);
v___x_247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_247_, 0, v___x_246_);
lean_ctor_set(v___x_247_, 1, v_a_236_);
v_tag_248_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_248_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FindSplitImpl_checkVisited___redArg___boxed(lean_object* v_e_249_, lean_object* v_a_250_, lean_object* v_a_251_){
_start:
{
lean_object* v_res_252_; 
{
struct lean_results_1 _res = l_Lean_Meta_FindSplitImpl_checkVisited___redArg(v_e_249_, v_a_250_);
v_res_252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_252_, 0, _res.v0);
}
return v_res_252_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FindSplitImpl_checkVisited(lean_object* v_e_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_){
_start:
{
lean_object* v___f_261_; lean_object* v___f_262_; uint8_t v___x_263_; 
v___f_261_ = ((lean_object*)(l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__0));
v___f_262_ = ((lean_object*)(l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__1));
lean_inc_ref(v_e_253_);
v___x_263_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_261_, v___f_262_, v_a_255_, v_e_253_);
if (v___x_263_ == 0)
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; uint8_t v_tag_268_; 
v___x_264_ = lean_box(0);
v___x_265_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___f_261_, v___f_262_, v_a_255_, v_e_253_, v___x_264_);
v___x_266_ = ((lean_object*)(l_Lean_Meta_FindSplitImpl_checkVisited___redArg___closed__2));
v___x_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_267_, 0, v___x_266_);
lean_ctor_set(v___x_267_, 1, v___x_265_);
v_tag_268_ = 0;
struct lean_results_1 _res = {v___x_267_, v_tag_268_};
return _res;
}
else
{
lean_object* v___x_269_; lean_object* v___x_270_; uint8_t v_tag_271_; 
lean_dec_ref(v_e_253_);
v___x_269_ = lean_box(0);
v___x_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
lean_ctor_set(v___x_270_, 1, v_a_255_);
v_tag_271_ = 0;
struct lean_results_1 _res = {v___x_270_, v_tag_271_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FindSplitImpl_checkVisited___boxed(lean_object* v_e_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_){
_start:
{
lean_object* v_res_280_; 
{
struct lean_results_1 _res = l_Lean_Meta_FindSplitImpl_checkVisited(v_e_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_);
v_res_280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_280_, 0, _res.v0);
}
lean_dec(v_a_278_);
lean_dec_ref(v_a_277_);
lean_dec(v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec_ref(v_a_273_);
return v_res_280_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2___redArg(lean_object* v_a_281_, lean_object* v_x_282_){
_start:
{
if (!lean_is_scalar(v_x_282_))
{
lean_object* v_key_284_; lean_object* v_tail_285_; size_t v___x_286_; size_t v___x_287_; uint8_t v___x_288_; 
v_key_284_ = lean_ctor_get(v_x_282_, 0);
v_tail_285_ = lean_ctor_get(v_x_282_, 2);
v___x_286_ = lean_ptr_addr(v_key_284_);
v___x_287_ = lean_ptr_addr(v_a_281_);
v___x_288_ = lean_usize_dec_eq(v___x_286_, v___x_287_);
if (v___x_288_ == 0)
{
v_x_282_ = v_tail_285_;
goto _start;
}
else
{
return v___x_288_;
}
}
else
{
uint8_t v___x_283_; 
v___x_283_ = 0;
return v___x_283_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2___redArg___boxed(lean_object* v_a_290_, lean_object* v_x_291_){
_start:
{
uint8_t v_res_292_; lean_object* v_r_293_; 
v_res_292_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2___redArg(v_a_290_, v_x_291_);
lean_dec(v_x_291_);
lean_dec_ref(v_a_290_);
v_r_293_ = lean_box(v_res_292_);
return v_r_293_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5_spec__6___redArg(lean_object* v_x_294_, lean_object* v_x_295_){
_start:
{
if (!lean_is_scalar(v_x_295_))
{
lean_object* v_key_296_; lean_object* v_value_297_; lean_object* v_tail_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_324_; 
v_key_296_ = lean_ctor_get(v_x_295_, 0);
v_value_297_ = lean_ctor_get(v_x_295_, 1);
v_tail_298_ = lean_ctor_get(v_x_295_, 2);
v_isSharedCheck_324_ = !lean_is_exclusive(v_x_295_);
if (v_isSharedCheck_324_ == 0)
{
v___x_300_ = v_x_295_;
v_isShared_301_ = v_isSharedCheck_324_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_tail_298_);
lean_inc(v_value_297_);
lean_inc(v_key_296_);
lean_dec(v_x_295_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_324_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_302_; size_t v___x_303_; uint64_t v___x_304_; uint64_t v___x_305_; uint64_t v___x_306_; uint64_t v___x_307_; uint64_t v___x_308_; uint64_t v_fold_309_; uint64_t v___x_310_; uint64_t v___x_311_; uint64_t v___x_312_; size_t v___x_313_; size_t v___x_314_; size_t v___x_315_; size_t v___x_316_; size_t v___x_317_; lean_object* v___x_318_; lean_object* v___x_320_; 
v___x_302_ = lean_array_get_size(v_x_294_);
v___x_303_ = lean_ptr_addr(v_key_296_);
v___x_304_ = lean_usize_to_uint64(v___x_303_);
v___x_305_ = 11ULL;
v___x_306_ = lean_uint64_mix_hash(v___x_304_, v___x_305_);
v___x_307_ = 32ULL;
v___x_308_ = lean_uint64_shift_right(v___x_306_, v___x_307_);
v_fold_309_ = lean_uint64_xor(v___x_306_, v___x_308_);
v___x_310_ = 16ULL;
v___x_311_ = lean_uint64_shift_right(v_fold_309_, v___x_310_);
v___x_312_ = lean_uint64_xor(v_fold_309_, v___x_311_);
v___x_313_ = lean_uint64_to_usize(v___x_312_);
v___x_314_ = lean_usize_of_nat(v___x_302_);
v___x_315_ = ((size_t)1ULL);
v___x_316_ = lean_usize_sub(v___x_314_, v___x_315_);
v___x_317_ = lean_usize_land(v___x_313_, v___x_316_);
v___x_318_ = lean_array_uget_borrowed(v_x_294_, v___x_317_);
lean_inc(v___x_318_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 2, v___x_318_);
v___x_320_ = v___x_300_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_key_296_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_value_297_);
lean_ctor_set(v_reuseFailAlloc_323_, 2, v___x_318_);
v___x_320_ = v_reuseFailAlloc_323_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
lean_object* v___x_321_; 
v___x_321_ = lean_array_uset(v_x_294_, v___x_317_, v___x_320_);
v_x_294_ = v___x_321_;
v_x_295_ = v_tail_298_;
goto _start;
}
}
}
else
{
return v_x_294_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5___redArg(lean_object* v_i_325_, lean_object* v_source_326_, lean_object* v_target_327_){
_start:
{
lean_object* v___x_328_; uint8_t v___x_329_; 
v___x_328_ = lean_array_get_size(v_source_326_);
v___x_329_ = lean_nat_dec_lt(v_i_325_, v___x_328_);
if (v___x_329_ == 0)
{
lean_dec_ref(v_source_326_);
lean_dec(v_i_325_);
return v_target_327_;
}
else
{
lean_object* v_xs_330_; lean_object* v_es_331_; lean_object* v___x_332_; lean_object* v_source_333_; lean_object* v_target_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
v_xs_330_ = lean_ensure_exclusive_array(v_source_326_);
v_es_331_ = lean_array_fget_borrowed(v_xs_330_, v_i_325_);
v___x_332_ = lean_box(0);
v_source_333_ = lean_array_fset_exclusive_no_dec(v_xs_330_, v_i_325_, v___x_332_);
v_target_334_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5_spec__6___redArg(v_target_327_, v_es_331_);
v___x_335_ = lean_unsigned_to_nat(1u);
v___x_336_ = lean_nat_add(v_i_325_, v___x_335_);
lean_dec(v_i_325_);
v_i_325_ = v___x_336_;
v_source_326_ = v_source_333_;
v_target_327_ = v_target_334_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4___redArg(lean_object* v_data_338_){
_start:
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v_nbuckets_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_339_ = lean_array_get_size(v_data_338_);
v___x_340_ = lean_unsigned_to_nat(2u);
v_nbuckets_341_ = lean_nat_mul(v___x_339_, v___x_340_);
v___x_342_ = lean_unsigned_to_nat(0u);
v___x_343_ = lean_box(0);
v___x_344_ = lean_mk_array(v_nbuckets_341_, v___x_343_);
v___x_345_ = lean_array_propagate_mark(v_data_338_, v___x_344_);
v___x_346_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5___redArg(v___x_342_, v_data_338_, v___x_345_);
return v___x_346_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3___redArg(lean_object* v_m_347_, lean_object* v_a_348_, lean_object* v_b_349_){
_start:
{
lean_object* v_size_350_; lean_object* v_buckets_351_; lean_object* v___x_352_; size_t v___x_353_; uint64_t v___x_354_; uint64_t v___x_355_; uint64_t v___x_356_; uint64_t v___x_357_; uint64_t v___x_358_; uint64_t v_fold_359_; uint64_t v___x_360_; uint64_t v___x_361_; uint64_t v___x_362_; size_t v___x_363_; size_t v___x_364_; size_t v___x_365_; size_t v___x_366_; size_t v___x_367_; lean_object* v_bkt_368_; uint8_t v___x_369_; 
v_size_350_ = lean_ctor_get(v_m_347_, 0);
v_buckets_351_ = lean_ctor_get(v_m_347_, 1);
v___x_352_ = lean_array_get_size(v_buckets_351_);
v___x_353_ = lean_ptr_addr(v_a_348_);
v___x_354_ = lean_usize_to_uint64(v___x_353_);
v___x_355_ = 11ULL;
v___x_356_ = lean_uint64_mix_hash(v___x_354_, v___x_355_);
v___x_357_ = 32ULL;
v___x_358_ = lean_uint64_shift_right(v___x_356_, v___x_357_);
v_fold_359_ = lean_uint64_xor(v___x_356_, v___x_358_);
v___x_360_ = 16ULL;
v___x_361_ = lean_uint64_shift_right(v_fold_359_, v___x_360_);
v___x_362_ = lean_uint64_xor(v_fold_359_, v___x_361_);
v___x_363_ = lean_uint64_to_usize(v___x_362_);
v___x_364_ = lean_usize_of_nat(v___x_352_);
v___x_365_ = ((size_t)1ULL);
v___x_366_ = lean_usize_sub(v___x_364_, v___x_365_);
v___x_367_ = lean_usize_land(v___x_363_, v___x_366_);
v_bkt_368_ = lean_array_uget_borrowed(v_buckets_351_, v___x_367_);
v___x_369_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2___redArg(v_a_348_, v_bkt_368_);
if (v___x_369_ == 0)
{
lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_390_; 
lean_inc_ref(v_buckets_351_);
lean_inc(v_size_350_);
v_isSharedCheck_390_ = !lean_is_exclusive(v_m_347_);
if (v_isSharedCheck_390_ == 0)
{
lean_object* v_unused_391_; lean_object* v_unused_392_; 
v_unused_391_ = lean_ctor_get(v_m_347_, 1);
lean_dec(v_unused_391_);
v_unused_392_ = lean_ctor_get(v_m_347_, 0);
lean_dec(v_unused_392_);
v___x_371_ = v_m_347_;
v_isShared_372_ = v_isSharedCheck_390_;
goto v_resetjp_370_;
}
else
{
lean_dec(v_m_347_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_390_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_373_; lean_object* v_size_x27_374_; lean_object* v___x_375_; lean_object* v_buckets_x27_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; uint8_t v___x_382_; 
v___x_373_ = lean_unsigned_to_nat(1u);
v_size_x27_374_ = lean_nat_add(v_size_350_, v___x_373_);
lean_dec(v_size_350_);
lean_inc(v_bkt_368_);
v___x_375_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_375_, 0, v_a_348_);
lean_ctor_set(v___x_375_, 1, v_b_349_);
lean_ctor_set(v___x_375_, 2, v_bkt_368_);
v_buckets_x27_376_ = lean_array_uset(v_buckets_351_, v___x_367_, v___x_375_);
v___x_377_ = lean_unsigned_to_nat(4u);
v___x_378_ = lean_nat_mul(v_size_x27_374_, v___x_377_);
v___x_379_ = lean_unsigned_to_nat(3u);
v___x_380_ = lean_nat_div(v___x_378_, v___x_379_);
lean_dec(v___x_378_);
v___x_381_ = lean_array_get_size(v_buckets_x27_376_);
v___x_382_ = lean_nat_dec_le(v___x_380_, v___x_381_);
lean_dec(v___x_380_);
if (v___x_382_ == 0)
{
lean_object* v_val_383_; lean_object* v___x_385_; 
v_val_383_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4___redArg(v_buckets_x27_376_);
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 1, v_val_383_);
lean_ctor_set(v___x_371_, 0, v_size_x27_374_);
v___x_385_ = v___x_371_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_386_; 
v_reuseFailAlloc_386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_386_, 0, v_size_x27_374_);
lean_ctor_set(v_reuseFailAlloc_386_, 1, v_val_383_);
v___x_385_ = v_reuseFailAlloc_386_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
return v___x_385_;
}
}
else
{
lean_object* v___x_388_; 
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 1, v_buckets_x27_376_);
lean_ctor_set(v___x_371_, 0, v_size_x27_374_);
v___x_388_ = v___x_371_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v_size_x27_374_);
lean_ctor_set(v_reuseFailAlloc_389_, 1, v_buckets_x27_376_);
v___x_388_ = v_reuseFailAlloc_389_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
return v___x_388_;
}
}
}
}
else
{
lean_dec(v_b_349_);
lean_dec_ref(v_a_348_);
return v_m_347_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2___redArg(lean_object* v_m_393_, lean_object* v_a_394_){
_start:
{
lean_object* v_buckets_395_; lean_object* v___x_396_; size_t v___x_397_; uint64_t v___x_398_; uint64_t v___x_399_; uint64_t v___x_400_; uint64_t v___x_401_; uint64_t v___x_402_; uint64_t v_fold_403_; uint64_t v___x_404_; uint64_t v___x_405_; uint64_t v___x_406_; size_t v___x_407_; size_t v___x_408_; size_t v___x_409_; size_t v___x_410_; size_t v___x_411_; lean_object* v___x_412_; uint8_t v___x_413_; 
v_buckets_395_ = lean_ctor_get(v_m_393_, 1);
v___x_396_ = lean_array_get_size(v_buckets_395_);
v___x_397_ = lean_ptr_addr(v_a_394_);
v___x_398_ = lean_usize_to_uint64(v___x_397_);
v___x_399_ = 11ULL;
v___x_400_ = lean_uint64_mix_hash(v___x_398_, v___x_399_);
v___x_401_ = 32ULL;
v___x_402_ = lean_uint64_shift_right(v___x_400_, v___x_401_);
v_fold_403_ = lean_uint64_xor(v___x_400_, v___x_402_);
v___x_404_ = 16ULL;
v___x_405_ = lean_uint64_shift_right(v_fold_403_, v___x_404_);
v___x_406_ = lean_uint64_xor(v_fold_403_, v___x_405_);
v___x_407_ = lean_uint64_to_usize(v___x_406_);
v___x_408_ = lean_usize_of_nat(v___x_396_);
v___x_409_ = ((size_t)1ULL);
v___x_410_ = lean_usize_sub(v___x_408_, v___x_409_);
v___x_411_ = lean_usize_land(v___x_407_, v___x_410_);
v___x_412_ = lean_array_uget_borrowed(v_buckets_395_, v___x_411_);
v___x_413_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2___redArg(v_a_394_, v___x_412_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2___redArg___boxed(lean_object* v_m_414_, lean_object* v_a_415_){
_start:
{
uint8_t v_res_416_; lean_object* v_r_417_; 
v_res_416_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2___redArg(v_m_414_, v_a_415_);
lean_dec_ref(v_a_415_);
lean_dec_ref(v_m_414_);
v_r_417_ = lean_box(v_res_416_);
return v_r_417_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FindSplitImpl_visit(lean_object* v_e_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_){
_start:
{
lean_object* v___y_431_; lean_object* v___y_432_; lean_object* v___y_433_; lean_object* v___y_434_; lean_object* v___y_435_; lean_object* v___y_436_; uint8_t v___x_467_; 
v___x_467_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2___redArg(v_a_424_, v_e_422_);
if (v___x_467_ == 0)
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v_env_471_; lean_object* v___x_472_; 
v___x_468_ = lean_box(0);
lean_inc_ref(v_e_422_);
v___x_469_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3___redArg(v_a_424_, v_e_422_, v___x_468_);
v___x_470_ = lean_st_ref_get(v_a_428_);
v_env_471_ = lean_ctor_get(v___x_470_, 0);
lean_inc_ref(v_env_471_);
lean_dec(v___x_470_);
v___x_472_ = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f(v_env_471_, v_a_423_, v_e_422_);
lean_dec_ref(v_env_471_);
if (lean_obj_tag(v___x_472_) == 1)
{
lean_object* v___x_473_; uint8_t v_tag_474_; 
lean_dec_ref(v_e_422_);
v___x_473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_473_, 0, v___x_472_);
lean_ctor_set(v___x_473_, 1, v___x_469_);
v_tag_474_ = 0;
struct lean_results_1 _res = {v___x_473_, v_tag_474_};
return _res;
}
else
{
uint8_t v___x_475_; 
lean_dec(v___x_472_);
v___x_475_ = l_Lean_Expr_hasLooseBVars(v_e_422_);
if (v___x_475_ == 0)
{
lean_object* v___y_476_; uint8_t v___y_477_; 
lean_inc_ref(v_e_422_);
{
struct lean_results_1 _res = l_Lean_Meta_isProof(v_e_422_, v_a_425_, v_a_426_, v_a_427_, v_a_428_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
uint8_t v___x_478_; 
v___x_478_ = lean_unbox(v___y_476_);
lean_dec(v___y_476_);
if (v___x_478_ == 0)
{
v___y_431_ = v_a_423_;
v___y_432_ = v___x_469_;
v___y_433_ = v_a_425_;
v___y_434_ = v_a_426_;
v___y_435_ = v_a_427_;
v___y_436_ = v_a_428_;
goto v___jp_430_;
}
else
{
lean_object* v___x_479_; lean_object* v___x_480_; uint8_t v_tag_481_; 
lean_dec_ref(v_e_422_);
v___x_479_ = lean_box(0);
v___x_480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
lean_ctor_set(v___x_480_, 1, v___x_469_);
v_tag_481_ = 0;
struct lean_results_1 _res = {v___x_480_, v_tag_481_};
return _res;
}
}
else
{
uint8_t v_tag_482_; 
lean_dec_ref(v___x_469_);
lean_dec_ref(v_e_422_);
v_tag_482_ = 1;
struct lean_results_1 _res = {v___y_476_, v_tag_482_};
return _res;
}
}
else
{
v___y_431_ = v_a_423_;
v___y_432_ = v___x_469_;
v___y_433_ = v_a_425_;
v___y_434_ = v_a_426_;
v___y_435_ = v_a_427_;
v___y_436_ = v_a_428_;
goto v___jp_430_;
}
}
}
else
{
lean_object* v___x_483_; lean_object* v___x_484_; uint8_t v_tag_485_; 
lean_dec_ref(v_e_422_);
v___x_483_ = lean_box(0);
v___x_484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_484_, 0, v___x_483_);
lean_ctor_set(v___x_484_, 1, v_a_424_);
v_tag_485_ = 0;
struct lean_results_1 _res = {v___x_484_, v_tag_485_};
return _res;
}
v___jp_430_:
{
switch(lean_ptr_tag(v_e_422_))
{
case 6:
{
lean_object* v_body_437_; 
v_body_437_ = lean_ctor_get(v_e_422_, 2);
lean_inc_ref(v_body_437_);
lean_dec_ref_known(v_e_422_, 3);
v_e_422_ = v_body_437_;
v_a_423_ = v___y_431_;
v_a_424_ = v___y_432_;
v_a_425_ = v___y_433_;
v_a_426_ = v___y_434_;
v_a_427_ = v___y_435_;
v_a_428_ = v___y_436_;
goto _start;
}
case 11:
{
lean_object* v_struct_440_; 
v_struct_440_ = lean_ctor_get(v_e_422_, 2);
lean_inc_ref(v_struct_440_);
lean_dec_ref_known(v_e_422_, 3);
v_e_422_ = v_struct_440_;
v_a_423_ = v___y_431_;
v_a_424_ = v___y_432_;
v_a_425_ = v___y_433_;
v_a_426_ = v___y_434_;
v_a_427_ = v___y_435_;
v_a_428_ = v___y_436_;
goto _start;
}
case 10:
{
lean_object* v_expr_443_; 
v_expr_443_ = lean_ctor_get(v_e_422_, 1);
lean_inc_ref(v_expr_443_);
lean_dec_ref_known(v_e_422_, 2);
v_e_422_ = v_expr_443_;
v_a_423_ = v___y_431_;
v_a_424_ = v___y_432_;
v_a_425_ = v___y_433_;
v_a_426_ = v___y_434_;
v_a_427_ = v___y_435_;
v_a_428_ = v___y_436_;
goto _start;
}
case 7:
{
lean_object* v_binderType_446_; lean_object* v_body_447_; lean_object* v___y_448_; uint8_t v___y_449_; 
v_binderType_446_ = lean_ctor_get(v_e_422_, 1);
lean_inc_ref(v_binderType_446_);
v_body_447_ = lean_ctor_get(v_e_422_, 2);
lean_inc_ref(v_body_447_);
lean_dec_ref_known(v_e_422_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_FindSplitImpl_visit(v_binderType_446_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
v___y_448_ = _res.v0;
v___y_449_ = _res.v1;
}
if (v___y_449_ == 0)
{
lean_object* v_fst_450_; 
v_fst_450_ = lean_ctor_get(v___y_448_, 0);
if (!lean_is_scalar(v_fst_450_))
{
lean_dec_ref(v_body_447_);
struct lean_results_1 _res = {v___y_448_, v___y_449_};
return _res;
}
else
{
lean_object* v_snd_451_; 
v_snd_451_ = lean_ctor_get(v___y_448_, 1);
lean_inc(v_snd_451_);
lean_dec(v___y_448_);
v_e_422_ = v_body_447_;
v_a_423_ = v___y_431_;
v_a_424_ = v_snd_451_;
v_a_425_ = v___y_433_;
v_a_426_ = v___y_434_;
v_a_427_ = v___y_435_;
v_a_428_ = v___y_436_;
goto _start;
}
}
else
{
lean_dec_ref(v_body_447_);
struct lean_results_1 _res = {v___y_448_, v___y_449_};
return _res;
}
}
case 8:
{
lean_object* v_value_454_; lean_object* v_body_455_; lean_object* v___y_456_; uint8_t v___y_457_; 
v_value_454_ = lean_ctor_get(v_e_422_, 2);
lean_inc_ref(v_value_454_);
v_body_455_ = lean_ctor_get(v_e_422_, 3);
lean_inc_ref(v_body_455_);
lean_dec_ref_known(v_e_422_, 4);
{
struct lean_results_1 _res = l_Lean_Meta_FindSplitImpl_visit(v_value_454_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
if (v___y_457_ == 0)
{
lean_object* v_fst_458_; 
v_fst_458_ = lean_ctor_get(v___y_456_, 0);
if (!lean_is_scalar(v_fst_458_))
{
lean_dec_ref(v_body_455_);
struct lean_results_1 _res = {v___y_456_, v___y_457_};
return _res;
}
else
{
lean_object* v_snd_459_; 
v_snd_459_ = lean_ctor_get(v___y_456_, 1);
lean_inc(v_snd_459_);
lean_dec(v___y_456_);
v_e_422_ = v_body_455_;
v_a_423_ = v___y_431_;
v_a_424_ = v_snd_459_;
v_a_425_ = v___y_433_;
v_a_426_ = v___y_434_;
v_a_427_ = v___y_435_;
v_a_428_ = v___y_436_;
goto _start;
}
}
else
{
lean_dec_ref(v_body_455_);
struct lean_results_1 _res = {v___y_456_, v___y_457_};
return _res;
}
}
case 5:
{
lean_object* v___y_462_; uint8_t v___y_463_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f(v_e_422_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
v___y_462_ = _res.v0;
v___y_463_ = _res.v1;
}
lean_dec_ref_known(v_e_422_, 2);
struct lean_results_1 _res = {v___y_462_, v___y_463_};
return _res;
}
default: 
{
lean_object* v___x_464_; lean_object* v___x_465_; uint8_t v_tag_466_; 
lean_dec_ref(v_e_422_);
v___x_464_ = lean_box(0);
v___x_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_465_, 0, v___x_464_);
lean_ctor_set(v___x_465_, 1, v___y_432_);
v_tag_466_ = 0;
struct lean_results_1 _res = {v___x_465_, v_tag_466_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0___redArg(lean_object* v_upperBound_486_, lean_object* v_args_487_, lean_object* v_info_488_, lean_object* v_a_489_, lean_object* v_b_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_){
_start:
{
lean_object* v_a_499_; lean_object* v_snd_500_; lean_object* v_a_504_; lean_object* v_snd_505_; uint8_t v___x_510_; 
v___x_510_ = lean_nat_dec_lt(v_a_489_, v_upperBound_486_);
if (v___x_510_ == 0)
{
lean_object* v___x_511_; uint8_t v_tag_512_; 
lean_dec(v_a_489_);
v___x_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_511_, 0, v_b_490_);
lean_ctor_set(v___x_511_, 1, v___y_492_);
v_tag_512_ = 0;
struct lean_results_1 _res = {v___x_511_, v_tag_512_};
return _res;
}
else
{
lean_object* v_paramInfo_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; uint8_t v___x_518_; 
lean_dec_ref(v_b_490_);
v_paramInfo_513_ = lean_ctor_get(v_info_488_, 0);
v___x_514_ = lean_box(0);
v___x_515_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__0));
v___x_516_ = lean_array_fget_borrowed(v_args_487_, v_a_489_);
v___x_517_ = lean_array_get_size(v_paramInfo_513_);
v___x_518_ = lean_nat_dec_lt(v_a_489_, v___x_517_);
if (v___x_518_ == 0)
{
lean_object* v___y_519_; uint8_t v___y_520_; 
lean_inc(v___x_516_);
{
struct lean_results_1 _res = l_Lean_Meta_FindSplitImpl_visit(v___x_516_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
if (v___y_520_ == 0)
{
lean_object* v_fst_521_; 
v_fst_521_ = lean_ctor_get(v___y_519_, 0);
if (lean_obj_tag(v_fst_521_) == 1)
{
lean_object* v_snd_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_530_; 
lean_inc_ref(v_fst_521_);
lean_dec(v_a_489_);
v_snd_522_ = lean_ctor_get(v___y_519_, 1);
v_isSharedCheck_530_ = !lean_is_exclusive(v___y_519_);
if (v_isSharedCheck_530_ == 0)
{
lean_object* v_unused_531_; 
v_unused_531_ = lean_ctor_get(v___y_519_, 0);
lean_dec(v_unused_531_);
v___x_524_ = v___y_519_;
v_isShared_525_ = v_isSharedCheck_530_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_snd_522_);
lean_dec(v___y_519_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_530_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_526_; lean_object* v___x_528_; 
v___x_526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_526_, 0, v_fst_521_);
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 1, v___x_514_);
lean_ctor_set(v___x_524_, 0, v___x_526_);
v___x_528_ = v___x_524_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v___x_526_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v___x_514_);
v___x_528_ = v_reuseFailAlloc_529_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
v_a_499_ = v___x_528_;
v_snd_500_ = v_snd_522_;
goto v___jp_498_;
}
}
}
else
{
lean_object* v_snd_532_; 
v_snd_532_ = lean_ctor_get(v___y_519_, 1);
lean_inc(v_snd_532_);
lean_dec(v___y_519_);
v_a_504_ = v___x_515_;
v_snd_505_ = v_snd_532_;
goto v___jp_503_;
}
}
else
{
uint8_t v_tag_533_; 
lean_dec(v_a_489_);
v_tag_533_ = 1;
struct lean_results_1 _res = {v___y_519_, v_tag_533_};
return _res;
}
}
else
{
lean_object* v___x_534_; uint8_t v_isProp_535_; 
v___x_534_ = lean_array_fget_borrowed(v_paramInfo_513_, v_a_489_);
v_isProp_535_ = lean_ctor_get_uint8(v___x_534_, sizeof(void*)*1 + 2);
if (v_isProp_535_ == 0)
{
uint8_t v___x_536_; 
v___x_536_ = l_Lean_Meta_ParamInfo_isExplicit(v___x_534_);
if (v___x_536_ == 0)
{
v_a_504_ = v___x_515_;
v_snd_505_ = v___y_492_;
goto v___jp_503_;
}
else
{
lean_object* v___y_537_; uint8_t v___y_538_; 
lean_inc(v___x_516_);
{
struct lean_results_1 _res = l_Lean_Meta_FindSplitImpl_visit(v___x_516_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
if (v___y_538_ == 0)
{
lean_object* v_fst_539_; 
v_fst_539_ = lean_ctor_get(v___y_537_, 0);
if (lean_obj_tag(v_fst_539_) == 1)
{
lean_object* v_snd_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_548_; 
lean_inc_ref(v_fst_539_);
lean_dec(v_a_489_);
v_snd_540_ = lean_ctor_get(v___y_537_, 1);
v_isSharedCheck_548_ = !lean_is_exclusive(v___y_537_);
if (v_isSharedCheck_548_ == 0)
{
lean_object* v_unused_549_; 
v_unused_549_ = lean_ctor_get(v___y_537_, 0);
lean_dec(v_unused_549_);
v___x_542_ = v___y_537_;
v_isShared_543_ = v_isSharedCheck_548_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_snd_540_);
lean_dec(v___y_537_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_548_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v___x_544_; lean_object* v___x_546_; 
v___x_544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_544_, 0, v_fst_539_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 1, v___x_514_);
lean_ctor_set(v___x_542_, 0, v___x_544_);
v___x_546_ = v___x_542_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v___x_544_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v___x_514_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
v_a_499_ = v___x_546_;
v_snd_500_ = v_snd_540_;
goto v___jp_498_;
}
}
}
else
{
lean_object* v_snd_550_; 
v_snd_550_ = lean_ctor_get(v___y_537_, 1);
lean_inc(v_snd_550_);
lean_dec(v___y_537_);
v_a_504_ = v___x_515_;
v_snd_505_ = v_snd_550_;
goto v___jp_503_;
}
}
else
{
uint8_t v_tag_551_; 
lean_dec(v_a_489_);
v_tag_551_ = 1;
struct lean_results_1 _res = {v___y_537_, v_tag_551_};
return _res;
}
}
}
else
{
v_a_504_ = v___x_515_;
v_snd_505_ = v___y_492_;
goto v___jp_503_;
}
}
}
v___jp_498_:
{
lean_object* v___x_501_; uint8_t v_tag_502_; 
v___x_501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_501_, 0, v_a_499_);
lean_ctor_set(v___x_501_, 1, v_snd_500_);
v_tag_502_ = 0;
struct lean_results_1 _res = {v___x_501_, v_tag_502_};
return _res;
}
v___jp_503_:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = lean_unsigned_to_nat(1u);
v___x_507_ = lean_nat_add(v_a_489_, v___x_506_);
lean_dec(v_a_489_);
lean_inc_ref(v_a_504_);
v_a_489_ = v___x_507_;
v_b_490_ = v_a_504_;
v___y_492_ = v_snd_505_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f(lean_object* v_e_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_){
_start:
{
lean_object* v___y_561_; lean_object* v___y_562_; lean_object* v_info_563_; lean_object* v___y_564_; lean_object* v___y_565_; lean_object* v___y_566_; lean_object* v___y_567_; lean_object* v___y_568_; lean_object* v___y_569_; lean_object* v_f_593_; lean_object* v_args_594_; lean_object* v___y_595_; lean_object* v___y_596_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___x_607_; uint8_t v___x_608_; 
v___x_607_ = l_Lean_Expr_getAppFn(v_e_552_);
v___x_608_ = l_Lean_Expr_isApp(v_e_552_);
if (v___x_608_ == 0)
{
lean_object* v___x_609_; 
v___x_609_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__0));
v_f_593_ = v___x_607_;
v_args_594_ = v___x_609_;
v___y_595_ = v_a_553_;
v___y_596_ = v_a_554_;
v___y_597_ = v_a_555_;
v___y_598_ = v_a_556_;
v___y_599_ = v_a_557_;
v___y_600_ = v_a_558_;
goto v___jp_592_;
}
else
{
lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_610_ = l_Lean_Expr_getAppNumArgs(v_e_552_);
v___x_611_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_610_, v_e_552_);
lean_dec(v___x_610_);
v_f_593_ = v___x_607_;
v_args_594_ = v___x_611_;
v___y_595_ = v_a_553_;
v___y_596_ = v_a_554_;
v___y_597_ = v_a_555_;
v___y_598_ = v_a_556_;
v___y_599_ = v_a_557_;
v___y_600_ = v_a_558_;
goto v___jp_592_;
}
v___jp_560_:
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___y_573_; uint8_t v___y_574_; 
v___x_570_ = lean_array_get_size(v___y_561_);
v___x_571_ = lean_unsigned_to_nat(0u);
v___x_572_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f_spec__1___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0___redArg(v___x_570_, v___y_561_, v_info_563_, v___x_571_, v___x_572_, v___y_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_);
v___y_573_ = _res.v0;
v___y_574_ = _res.v1;
}
lean_dec_ref(v_info_563_);
lean_dec_ref(v___y_561_);
if (v___y_574_ == 0)
{
lean_object* v_fst_575_; lean_object* v_fst_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_589_; 
v_fst_575_ = lean_ctor_get(v___y_573_, 0);
lean_inc(v_fst_575_);
v_fst_576_ = lean_ctor_get(v_fst_575_, 0);
v_isSharedCheck_589_ = !lean_is_exclusive(v_fst_575_);
if (v_isSharedCheck_589_ == 0)
{
lean_object* v_unused_590_; 
v_unused_590_ = lean_ctor_get(v_fst_575_, 1);
lean_dec(v_unused_590_);
v___x_578_ = v_fst_575_;
v_isShared_579_ = v_isSharedCheck_589_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_fst_576_);
lean_dec(v_fst_575_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_589_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
if (!lean_is_scalar(v_fst_576_))
{
lean_object* v_snd_583_; lean_object* v_val_584_; lean_object* v___x_586_; 
lean_dec_ref(v___y_562_);
v_snd_583_ = lean_ctor_get(v___y_573_, 1);
lean_inc(v_snd_583_);
lean_dec(v___y_573_);
v_val_584_ = lean_ctor_get(v_fst_576_, 0);
lean_inc(v_val_584_);
lean_dec_ref_known(v_fst_576_, 1);
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 1, v_snd_583_);
lean_ctor_set(v___x_578_, 0, v_val_584_);
v___x_586_ = v___x_578_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v_val_584_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v_snd_583_);
v___x_586_ = v_reuseFailAlloc_588_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
uint8_t v_tag_587_; 
v_tag_587_ = 0;
struct lean_results_1 _res = {v___x_586_, v_tag_587_};
return _res;
}
}
else
{
lean_object* v_snd_580_; 
lean_del_object(v___x_578_);
v_snd_580_ = lean_ctor_get(v___y_573_, 1);
lean_inc(v_snd_580_);
lean_dec(v___y_573_);
return l_Lean_Meta_FindSplitImpl_visit(v___y_562_, v___y_564_, v_snd_580_, v___y_566_, v___y_567_, v___y_568_, v___y_569_);
}
}
}
else
{
uint8_t v_tag_591_; 
lean_dec_ref(v___y_562_);
v_tag_591_ = 1;
struct lean_results_1 _res = {v___y_573_, v_tag_591_};
return _res;
}
}
v___jp_592_:
{
uint8_t v___x_601_; 
v___x_601_ = l_Lean_Expr_hasLooseBVars(v_f_593_);
if (v___x_601_ == 0)
{
lean_object* v___x_602_; lean_object* v___y_603_; uint8_t v___y_604_; 
v___x_602_ = lean_box(0);
lean_inc_ref(v_f_593_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v_f_593_, v___x_602_, v___y_597_, v___y_598_, v___y_599_, v___y_600_);
v___y_603_ = _res.v0;
v___y_604_ = _res.v1;
}
if (v___y_604_ == 0)
{
v___y_561_ = v_args_594_;
v___y_562_ = v_f_593_;
v_info_563_ = v___y_603_;
v___y_564_ = v___y_595_;
v___y_565_ = v___y_596_;
v___y_566_ = v___y_597_;
v___y_567_ = v___y_598_;
v___y_568_ = v___y_599_;
v___y_569_ = v___y_600_;
goto v___jp_560_;
}
else
{
uint8_t v_tag_605_; 
lean_dec_ref(v___y_596_);
lean_dec_ref(v_args_594_);
lean_dec_ref(v_f_593_);
v_tag_605_ = 1;
struct lean_results_1 _res = {v___y_603_, v_tag_605_};
return _res;
}
}
else
{
lean_object* v___x_606_; 
v___x_606_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f___closed__1));
v___y_561_ = v_args_594_;
v___y_562_ = v_f_593_;
v_info_563_ = v___x_606_;
v___y_564_ = v___y_595_;
v___y_565_ = v___y_596_;
v___y_566_ = v___y_597_;
v___y_567_ = v___y_598_;
v___y_568_ = v___y_599_;
v___y_569_ = v___y_600_;
goto v___jp_560_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f___boxed(lean_object* v_e_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_){
_start:
{
lean_object* v_res_620_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f(v_e_612_, v_a_613_, v_a_614_, v_a_615_, v_a_616_, v_a_617_, v_a_618_);
v_res_620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_620_, 0, _res.v0);
}
lean_dec(v_a_618_);
lean_dec_ref(v_a_617_);
lean_dec(v_a_616_);
lean_dec_ref(v_a_615_);
lean_dec_ref(v_a_613_);
lean_dec_ref(v_e_612_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0___redArg___boxed(lean_object* v_upperBound_621_, lean_object* v_args_622_, lean_object* v_info_623_, lean_object* v_a_624_, lean_object* v_b_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_){
_start:
{
lean_object* v_res_633_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0___redArg(v_upperBound_621_, v_args_622_, v_info_623_, v_a_624_, v_b_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_);
v_res_633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_633_, 0, _res.v0);
}
lean_dec(v___y_631_);
lean_dec_ref(v___y_630_);
lean_dec(v___y_629_);
lean_dec_ref(v___y_628_);
lean_dec_ref(v___y_626_);
lean_dec_ref(v_info_623_);
lean_dec_ref(v_args_622_);
lean_dec(v_upperBound_621_);
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FindSplitImpl_visit___boxed(lean_object* v_e_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_, lean_object* v_a_641_){
_start:
{
lean_object* v_res_642_; 
{
struct lean_results_1 _res = l_Lean_Meta_FindSplitImpl_visit(v_e_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v_res_642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_642_, 0, _res.v0);
}
lean_dec(v_a_640_);
lean_dec_ref(v_a_639_);
lean_dec(v_a_638_);
lean_dec_ref(v_a_637_);
lean_dec_ref(v_a_635_);
return v_res_642_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0(lean_object* v_upperBound_643_, lean_object* v_args_644_, lean_object* v_info_645_, lean_object* v_inst_646_, lean_object* v_R_647_, lean_object* v_a_648_, lean_object* v_b_649_, lean_object* v_c_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0___redArg(v_upperBound_643_, v_args_644_, v_info_645_, v_a_648_, v_b_649_, v___y_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0___boxed(lean_object* v_upperBound_660_, lean_object* v_args_661_, lean_object* v_info_662_, lean_object* v_inst_663_, lean_object* v_R_664_, lean_object* v_a_665_, lean_object* v_b_666_, lean_object* v_c_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_){
_start:
{
lean_object* v_res_675_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_visit_visitApp_x3f_spec__0(v_upperBound_660_, v_args_661_, v_info_662_, v_inst_663_, v_R_664_, v_a_665_, v_b_666_, v_c_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
v_res_675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_675_, 0, _res.v0);
}
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
lean_dec(v___y_671_);
lean_dec_ref(v___y_670_);
lean_dec_ref(v___y_668_);
lean_dec_ref(v_info_662_);
lean_dec_ref(v_args_661_);
lean_dec(v_upperBound_660_);
return v_res_675_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2(lean_object* v_00_u03b2_676_, lean_object* v_m_677_, lean_object* v_a_678_){
_start:
{
uint8_t v___x_679_; 
v___x_679_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2___redArg(v_m_677_, v_a_678_);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2___boxed(lean_object* v_00_u03b2_680_, lean_object* v_m_681_, lean_object* v_a_682_){
_start:
{
uint8_t v_res_683_; lean_object* v_r_684_; 
v_res_683_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2(v_00_u03b2_680_, v_m_681_, v_a_682_);
lean_dec_ref(v_a_682_);
lean_dec_ref(v_m_681_);
v_r_684_ = lean_box(v_res_683_);
return v_r_684_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3(lean_object* v_00_u03b2_685_, lean_object* v_m_686_, lean_object* v_a_687_, lean_object* v_b_688_){
_start:
{
lean_object* v___x_689_; 
v___x_689_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3___redArg(v_m_686_, v_a_687_, v_b_688_);
return v___x_689_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2(lean_object* v_00_u03b2_690_, lean_object* v_a_691_, lean_object* v_x_692_){
_start:
{
uint8_t v___x_693_; 
v___x_693_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2___redArg(v_a_691_, v_x_692_);
return v___x_693_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2___boxed(lean_object* v_00_u03b2_694_, lean_object* v_a_695_, lean_object* v_x_696_){
_start:
{
uint8_t v_res_697_; lean_object* v_r_698_; 
v_res_697_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FindSplitImpl_visit_spec__2_spec__2(v_00_u03b2_694_, v_a_695_, v_x_696_);
lean_dec(v_x_696_);
lean_dec_ref(v_a_695_);
v_r_698_ = lean_box(v_res_697_);
return v_r_698_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4(lean_object* v_00_u03b2_699_, lean_object* v_data_700_){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4___redArg(v_data_700_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_702_, lean_object* v_i_703_, lean_object* v_source_704_, lean_object* v_target_705_){
_start:
{
lean_object* v___x_706_; 
v___x_706_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5___redArg(v_i_703_, v_source_704_, v_target_705_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_707_, lean_object* v_x_708_, lean_object* v_x_709_){
_start:
{
lean_object* v___x_710_; 
v___x_710_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FindSplitImpl_visit_spec__3_spec__4_spec__5_spec__6___redArg(v_x_708_, v_x_709_);
return v___x_710_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1___closed__0(void){
_start:
{
lean_object* v___x_711_; lean_object* v___x_712_; 
v___x_711_ = lean_unsigned_to_nat(64u);
v___x_712_ = l_Lean_mkPtrSet___redArg(v___x_711_);
return v___x_712_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1(uint8_t v_kind_713_, lean_object* v_exceptionSet_714_, lean_object* v_e_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___y_723_; uint8_t v___y_724_; 
v___x_721_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_721_, 0, v_exceptionSet_714_);
lean_ctor_set_uint8(v___x_721_, sizeof(void*)*1, v_kind_713_);
v___x_722_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1___closed__0, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1___closed__0_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_FindSplitImpl_visit(v_e_715_, v___x_721_, v___x_722_, v_a_716_, v_a_717_, v_a_718_, v_a_719_);
v___y_723_ = _res.v0;
v___y_724_ = _res.v1;
}
lean_dec_ref_known(v___x_721_, 1);
if (v___y_724_ == 0)
{
lean_object* v_fst_725_; uint8_t v_tag_726_; 
v_fst_725_ = lean_ctor_get(v___y_723_, 0);
lean_inc(v_fst_725_);
lean_dec(v___y_723_);
v_tag_726_ = 0;
struct lean_results_1 _res = {v_fst_725_, v_tag_726_};
return _res;
}
else
{
uint8_t v_tag_727_; 
v_tag_727_ = 1;
struct lean_results_1 _res = {v___y_723_, v_tag_727_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1___boxed(lean_object* v_kind_728_, lean_object* v_exceptionSet_729_, lean_object* v_e_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_){
_start:
{
uint8_t v_kind_boxed_736_; lean_object* v_res_737_; 
v_kind_boxed_736_ = lean_unbox(v_kind_728_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1(v_kind_boxed_736_, v_exceptionSet_729_, v_e_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
v_res_737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_737_, 0, _res.v0);
}
lean_dec(v_a_734_);
lean_dec_ref(v_a_733_);
lean_dec(v_a_732_);
lean_dec_ref(v_a_731_);
return v_res_737_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0_spec__0(lean_object* v_msgData_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_){
_start:
{
lean_object* v___x_744_; lean_object* v_env_745_; uint8_t v___x_746_; lean_object* v_env_747_; lean_object* v___x_748_; lean_object* v_toCold_749_; lean_object* v_mctx_750_; lean_object* v_lctx_751_; lean_object* v_options_752_; lean_object* v___x_753_; lean_object* v___x_754_; uint8_t v_tag_755_; 
v___x_744_ = lean_st_ref_get(v___y_742_);
v_env_745_ = lean_ctor_get(v___x_744_, 0);
lean_inc_ref(v_env_745_);
lean_dec(v___x_744_);
v___x_746_ = 0;
v_env_747_ = l_Lean_Environment_setRecordingDeps(v_env_745_, v___x_746_);
v___x_748_ = lean_st_ref_get(v___y_740_);
v_toCold_749_ = lean_ctor_get(v___y_741_, 0);
v_mctx_750_ = lean_ctor_get(v___x_748_, 0);
lean_inc_ref(v_mctx_750_);
lean_dec(v___x_748_);
v_lctx_751_ = lean_ctor_get(v___y_739_, 2);
v_options_752_ = lean_ctor_get(v_toCold_749_, 2);
lean_inc_ref(v_options_752_);
lean_inc_ref(v_lctx_751_);
v___x_753_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_753_, 0, v_env_747_);
lean_ctor_set(v___x_753_, 1, v_mctx_750_);
lean_ctor_set(v___x_753_, 2, v_lctx_751_);
lean_ctor_set(v___x_753_, 3, v_options_752_);
v___x_754_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_754_, 0, v___x_753_);
lean_ctor_set(v___x_754_, 1, v_msgData_738_);
v_tag_755_ = 0;
struct lean_results_1 _res = {v___x_754_, v_tag_755_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0_spec__0___boxed(lean_object* v_msgData_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_){
_start:
{
lean_object* v_res_762_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0_spec__0(v_msgData_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_);
v_res_762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_762_, 0, _res.v0);
}
lean_dec(v___y_760_);
lean_dec_ref(v___y_759_);
lean_dec(v___y_758_);
lean_dec_ref(v___y_757_);
return v_res_762_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0(lean_object* v_cls_766_, lean_object* v_msg_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_){
_start:
{
lean_object* v_ref_773_; lean_object* v___y_774_; uint8_t v___y_775_; lean_object* v___x_776_; lean_object* v_traceState_777_; lean_object* v_env_778_; lean_object* v_nextMacroScope_779_; lean_object* v_ngen_780_; lean_object* v_auxDeclNGen_781_; lean_object* v_cache_782_; lean_object* v_recordedDeps_783_; lean_object* v_messages_784_; lean_object* v_infoState_785_; lean_object* v_snapshotTasks_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_814_; 
v_ref_773_ = lean_ctor_get(v___y_770_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0_spec__0(v_msg_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
v___y_774_ = _res.v0;
v___y_775_ = _res.v1;
}
v___x_776_ = lean_st_ref_take(v___y_771_);
v_traceState_777_ = lean_ctor_get(v___x_776_, 4);
v_env_778_ = lean_ctor_get(v___x_776_, 0);
v_nextMacroScope_779_ = lean_ctor_get(v___x_776_, 1);
v_ngen_780_ = lean_ctor_get(v___x_776_, 2);
v_auxDeclNGen_781_ = lean_ctor_get(v___x_776_, 3);
v_cache_782_ = lean_ctor_get(v___x_776_, 5);
v_recordedDeps_783_ = lean_ctor_get(v___x_776_, 6);
v_messages_784_ = lean_ctor_get(v___x_776_, 7);
v_infoState_785_ = lean_ctor_get(v___x_776_, 8);
v_snapshotTasks_786_ = lean_ctor_get(v___x_776_, 9);
v_isSharedCheck_814_ = !lean_is_exclusive(v___x_776_);
if (v_isSharedCheck_814_ == 0)
{
v___x_788_ = v___x_776_;
v_isShared_789_ = v_isSharedCheck_814_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_snapshotTasks_786_);
lean_inc(v_infoState_785_);
lean_inc(v_messages_784_);
lean_inc(v_recordedDeps_783_);
lean_inc(v_cache_782_);
lean_inc(v_traceState_777_);
lean_inc(v_auxDeclNGen_781_);
lean_inc(v_ngen_780_);
lean_inc(v_nextMacroScope_779_);
lean_inc(v_env_778_);
lean_dec(v___x_776_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_814_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
uint64_t v_tid_790_; lean_object* v_traces_791_; lean_object* v___x_793_; uint8_t v_isShared_794_; uint8_t v_isSharedCheck_813_; 
v_tid_790_ = lean_ctor_get_uint64(v_traceState_777_, sizeof(void*)*1);
v_traces_791_ = lean_ctor_get(v_traceState_777_, 0);
v_isSharedCheck_813_ = !lean_is_exclusive(v_traceState_777_);
if (v_isSharedCheck_813_ == 0)
{
v___x_793_ = v_traceState_777_;
v_isShared_794_ = v_isSharedCheck_813_;
goto v_resetjp_792_;
}
else
{
lean_inc(v_traces_791_);
lean_dec(v_traceState_777_);
v___x_793_ = lean_box(0);
v_isShared_794_ = v_isSharedCheck_813_;
goto v_resetjp_792_;
}
v_resetjp_792_:
{
lean_object* v___x_795_; lean_object* v___x_796_; double v___x_797_; uint8_t v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_806_; 
v___x_795_ = lean_box(0);
v___x_796_ = lean_box(0);
v___x_797_ = lean_float_of_bits(0ULL);
v___x_798_ = 0;
v___x_799_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___closed__0));
v___x_800_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_800_, 0, v_cls_766_);
lean_ctor_set(v___x_800_, 1, v___x_796_);
lean_ctor_set(v___x_800_, 2, v___x_799_);
lean_ctor_set_float(v___x_800_, sizeof(void*)*3, v___x_797_);
lean_ctor_set_float(v___x_800_, sizeof(void*)*3 + 8, v___x_797_);
lean_ctor_set_uint8(v___x_800_, sizeof(void*)*3 + 16, v___x_798_);
v___x_801_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___closed__1));
v___x_802_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_802_, 0, v___x_800_);
lean_ctor_set(v___x_802_, 1, v___y_774_);
lean_ctor_set(v___x_802_, 2, v___x_801_);
lean_inc(v_ref_773_);
v___x_803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_803_, 0, v_ref_773_);
lean_ctor_set(v___x_803_, 1, v___x_802_);
v___x_804_ = l_Lean_PersistentArray_push___redArg(v_traces_791_, v___x_803_);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 0, v___x_804_);
v___x_806_ = v___x_793_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v___x_804_);
lean_ctor_set_uint64(v_reuseFailAlloc_812_, sizeof(void*)*1, v_tid_790_);
v___x_806_ = v_reuseFailAlloc_812_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
lean_object* v___x_808_; 
if (v_isShared_789_ == 0)
{
lean_ctor_set(v___x_788_, 4, v___x_806_);
v___x_808_ = v___x_788_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v_env_778_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v_nextMacroScope_779_);
lean_ctor_set(v_reuseFailAlloc_811_, 2, v_ngen_780_);
lean_ctor_set(v_reuseFailAlloc_811_, 3, v_auxDeclNGen_781_);
lean_ctor_set(v_reuseFailAlloc_811_, 4, v___x_806_);
lean_ctor_set(v_reuseFailAlloc_811_, 5, v_cache_782_);
lean_ctor_set(v_reuseFailAlloc_811_, 6, v_recordedDeps_783_);
lean_ctor_set(v_reuseFailAlloc_811_, 7, v_messages_784_);
lean_ctor_set(v_reuseFailAlloc_811_, 8, v_infoState_785_);
lean_ctor_set(v_reuseFailAlloc_811_, 9, v_snapshotTasks_786_);
v___x_808_ = v_reuseFailAlloc_811_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
lean_object* v___x_809_; uint8_t v_tag_810_; 
v___x_809_ = lean_st_ref_put(v___y_771_, v___x_808_);
v_tag_810_ = 0;
struct lean_results_1 _res = {v___x_795_, v_tag_810_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___boxed(lean_object* v_cls_815_, lean_object* v_msg_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_){
_start:
{
lean_object* v_res_822_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0(v_cls_815_, v_msg_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
v_res_822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_822_, 0, _res.v0);
}
lean_dec(v___y_820_);
lean_dec_ref(v___y_819_);
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
return v_res_822_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__5(void){
_start:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_831_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__2));
v___x_832_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__4));
v___x_833_ = l_Lean_Name_append(v___x_832_, v___x_831_);
return v___x_833_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__7(void){
_start:
{
lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_835_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__6));
v___x_836_ = l_Lean_stringToMessageData(v___x_835_);
return v___x_836_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f(uint8_t v_kind_837_, lean_object* v_exceptionSet_838_, lean_object* v_e_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___y_847_; uint8_t v___y_848_; 
v___x_845_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_845_, 0, v_exceptionSet_838_);
lean_ctor_set_uint8(v___x_845_, sizeof(void*)*1, v_kind_837_);
v___x_846_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1___closed__0, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1___closed__0_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_unsafe__1___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_FindSplitImpl_visit(v_e_839_, v___x_845_, v___x_846_, v_a_840_, v_a_841_, v_a_842_, v_a_843_);
v___y_847_ = _res.v0;
v___y_848_ = _res.v1;
}
lean_dec_ref_known(v___x_845_, 1);
if (v___y_848_ == 0)
{
lean_object* v_fst_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_873_; 
v_fst_849_ = lean_ctor_get(v___y_847_, 0);
v_isSharedCheck_873_ = !lean_is_exclusive(v___y_847_);
if (v_isSharedCheck_873_ == 0)
{
lean_object* v_unused_874_; 
v_unused_874_ = lean_ctor_get(v___y_847_, 1);
lean_dec(v_unused_874_);
v___x_851_ = v___y_847_;
v_isShared_852_ = v_isSharedCheck_873_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_fst_849_);
lean_dec(v___y_847_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_873_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
if (lean_obj_tag(v_fst_849_) == 1)
{
lean_object* v_toCold_853_; lean_object* v_options_854_; lean_object* v_val_855_; lean_object* v_inheritedTraceOptions_856_; uint8_t v_hasTrace_857_; lean_object* v___x_858_; 
v_toCold_853_ = lean_ctor_get(v_a_842_, 0);
v_options_854_ = lean_ctor_get(v_toCold_853_, 2);
v_val_855_ = lean_ctor_get(v_fst_849_, 0);
v_inheritedTraceOptions_856_ = lean_ctor_get(v_toCold_853_, 11);
v_hasTrace_857_ = lean_ctor_get_uint8(v_options_854_, sizeof(void*)*1);
lean_inc_ref(v_fst_849_);
v___x_858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_858_, 0, v_fst_849_);
if (v_hasTrace_857_ == 0)
{
lean_dec_ref_known(v_fst_849_, 1);
lean_del_object(v___x_851_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_858_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_858_);
lean_dec_ref(v___x_858_);
return _res;
}
else
{
lean_object* v___x_859_; lean_object* v___x_860_; uint8_t v___x_861_; 
v___x_859_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__2));
v___x_860_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__5, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__5_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__5);
v___x_861_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_856_, v_options_854_, v___x_860_);
if (v___x_861_ == 0)
{
lean_dec_ref_known(v_fst_849_, 1);
lean_del_object(v___x_851_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_858_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_858_);
lean_dec_ref(v___x_858_);
return _res;
}
else
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_865_; 
lean_dec_ref_known(v___x_858_, 1);
v___x_862_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__7, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__7_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__7);
lean_inc(v_val_855_);
v___x_863_ = l_Lean_indentExpr(v_val_855_);
if (v_isShared_852_ == 0)
{
lean_ctor_set_tag(v___x_851_, 8);
lean_ctor_set(v___x_851_, 1, v___x_863_);
lean_ctor_set(v___x_851_, 0, v___x_862_);
v___x_865_ = v___x_851_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v___x_862_);
lean_ctor_set(v_reuseFailAlloc_870_, 1, v___x_863_);
v___x_865_ = v_reuseFailAlloc_870_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
lean_object* v___y_866_; uint8_t v___y_867_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0(v___x_859_, v___x_865_, v_a_840_, v_a_841_, v_a_842_, v_a_843_);
v___y_866_ = _res.v0;
v___y_867_ = _res.v1;
}
if (v___y_867_ == 0)
{
uint8_t v_tag_868_; 
lean_dec(v___y_866_);
v_tag_868_ = 0;
struct lean_results_1 _res = {v_fst_849_, v_tag_868_};
return _res;
}
else
{
uint8_t v_tag_869_; 
lean_dec_ref_known(v_fst_849_, 1);
v_tag_869_ = 1;
struct lean_results_1 _res = {v___y_866_, v_tag_869_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_871_; uint8_t v_tag_872_; 
lean_del_object(v___x_851_);
lean_dec(v_fst_849_);
v___x_871_ = lean_box(0);
v_tag_872_ = 0;
struct lean_results_1 _res = {v___x_871_, v_tag_872_};
return _res;
}
}
}
else
{
uint8_t v_tag_875_; 
v_tag_875_ = 1;
struct lean_results_1 _res = {v___y_847_, v_tag_875_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___boxed(lean_object* v_kind_876_, lean_object* v_exceptionSet_877_, lean_object* v_e_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_){
_start:
{
uint8_t v_kind_boxed_884_; lean_object* v_res_885_; 
v_kind_boxed_884_ = lean_unbox(v_kind_876_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f(v_kind_boxed_884_, v_exceptionSet_877_, v_e_878_, v_a_879_, v_a_880_, v_a_881_, v_a_882_);
v_res_885_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_885_, 0, _res.v0);
}
lean_dec(v_a_882_);
lean_dec_ref(v_a_881_);
lean_dec(v_a_880_);
lean_dec_ref(v_a_879_);
return v_res_885_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_go(uint8_t v_kind_886_, lean_object* v_exceptionSet_887_, lean_object* v_e_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_){
_start:
{
lean_object* v___y_895_; lean_object* v___y_898_; uint8_t v___y_899_; 
lean_inc_ref(v_exceptionSet_887_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f(v_kind_886_, v_exceptionSet_887_, v_e_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_);
v___y_898_ = _res.v0;
v___y_899_ = _res.v1;
}
if (v___y_899_ == 0)
{
if (lean_obj_tag(v___y_898_) == 1)
{
lean_object* v_val_900_; uint8_t v___x_907_; 
v_val_900_ = lean_ctor_get(v___y_898_, 0);
v___x_907_ = l_Lean_Expr_isIte(v_val_900_);
if (v___x_907_ == 0)
{
uint8_t v___x_908_; 
v___x_908_ = l_Lean_Expr_isDIte(v_val_900_);
if (v___x_908_ == 0)
{
lean_dec_ref(v_exceptionSet_887_);
struct lean_results_1 _res = {v___y_898_, v___y_899_};
return _res;
}
else
{
lean_inc(v_val_900_);
lean_dec_ref_known(v___y_898_, 1);
goto v___jp_901_;
}
}
else
{
lean_inc(v_val_900_);
lean_dec_ref_known(v___y_898_, 1);
goto v___jp_901_;
}
v___jp_901_:
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___y_904_; uint8_t v___y_905_; 
v___x_902_ = lean_unsigned_to_nat(3u);
v___x_903_ = l_Lean_Expr_getRevArg_x21(v_val_900_, v___x_902_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_go(v_kind_886_, v_exceptionSet_887_, v___x_903_, v_a_889_, v_a_890_, v_a_891_, v_a_892_);
v___y_904_ = _res.v0;
v___y_905_ = _res.v1;
}
if (v___y_905_ == 0)
{
if (!lean_is_scalar(v___y_904_))
{
lean_object* v_val_906_; 
lean_dec(v_val_900_);
v_val_906_ = lean_ctor_get(v___y_904_, 0);
lean_inc(v_val_906_);
lean_dec_ref_known(v___y_904_, 1);
v___y_895_ = v_val_906_;
goto v___jp_894_;
}
else
{
v___y_895_ = v_val_900_;
goto v___jp_894_;
}
}
else
{
lean_dec(v_val_900_);
struct lean_results_1 _res = {v___y_904_, v___y_905_};
return _res;
}
}
}
else
{
lean_object* v___x_909_; uint8_t v_tag_910_; 
lean_dec(v___y_898_);
lean_dec_ref(v_exceptionSet_887_);
v___x_909_ = lean_box(0);
v_tag_910_ = 0;
struct lean_results_1 _res = {v___x_909_, v_tag_910_};
return _res;
}
}
else
{
lean_dec_ref(v_exceptionSet_887_);
struct lean_results_1 _res = {v___y_898_, v___y_899_};
return _res;
}
v___jp_894_:
{
lean_object* v___x_896_; uint8_t v_tag_897_; 
v___x_896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_896_, 0, v___y_895_);
v_tag_897_ = 0;
struct lean_results_1 _res = {v___x_896_, v_tag_897_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_go___boxed(lean_object* v_kind_911_, lean_object* v_exceptionSet_912_, lean_object* v_e_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_){
_start:
{
uint8_t v_kind_boxed_919_; lean_object* v_res_920_; 
v_kind_boxed_919_ = lean_unbox(v_kind_911_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_go(v_kind_boxed_919_, v_exceptionSet_912_, v_e_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_);
v_res_920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_920_, 0, _res.v0);
}
lean_dec(v_a_917_);
lean_dec_ref(v_a_916_);
lean_dec(v_a_915_);
lean_dec_ref(v_a_914_);
return v_res_920_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0___redArg(lean_object* v_e_921_, lean_object* v___y_922_){
_start:
{
uint8_t v___x_924_; 
v___x_924_ = l_Lean_Expr_hasMVar(v_e_921_);
if (v___x_924_ == 0)
{
uint8_t v_tag_925_; 
v_tag_925_ = 0;
struct lean_results_1 _res = {v_e_921_, v_tag_925_};
return _res;
}
else
{
lean_object* v___x_926_; lean_object* v_mctx_927_; lean_object* v___x_928_; lean_object* v_fst_929_; lean_object* v_snd_930_; lean_object* v___x_931_; lean_object* v_cache_932_; lean_object* v_zetaDeltaFVarIds_933_; lean_object* v_postponed_934_; lean_object* v_diag_935_; lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_944_; 
v___x_926_ = lean_st_ref_get(v___y_922_);
v_mctx_927_ = lean_ctor_get(v___x_926_, 0);
lean_inc_ref(v_mctx_927_);
lean_dec(v___x_926_);
v___x_928_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_921_, v_mctx_927_);
v_fst_929_ = lean_ctor_get(v___x_928_, 0);
lean_inc(v_fst_929_);
v_snd_930_ = lean_ctor_get(v___x_928_, 1);
lean_inc(v_snd_930_);
lean_dec_ref(v___x_928_);
v___x_931_ = lean_st_ref_take(v___y_922_);
v_cache_932_ = lean_ctor_get(v___x_931_, 1);
v_zetaDeltaFVarIds_933_ = lean_ctor_get(v___x_931_, 2);
v_postponed_934_ = lean_ctor_get(v___x_931_, 3);
v_diag_935_ = lean_ctor_get(v___x_931_, 4);
v_isSharedCheck_944_ = !lean_is_exclusive(v___x_931_);
if (v_isSharedCheck_944_ == 0)
{
lean_object* v_unused_945_; 
v_unused_945_ = lean_ctor_get(v___x_931_, 0);
lean_dec(v_unused_945_);
v___x_937_ = v___x_931_;
v_isShared_938_ = v_isSharedCheck_944_;
goto v_resetjp_936_;
}
else
{
lean_inc(v_diag_935_);
lean_inc(v_postponed_934_);
lean_inc(v_zetaDeltaFVarIds_933_);
lean_inc(v_cache_932_);
lean_dec(v___x_931_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_944_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
lean_object* v___x_940_; 
if (v_isShared_938_ == 0)
{
lean_ctor_set(v___x_937_, 0, v_snd_930_);
v___x_940_ = v___x_937_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v_snd_930_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v_cache_932_);
lean_ctor_set(v_reuseFailAlloc_943_, 2, v_zetaDeltaFVarIds_933_);
lean_ctor_set(v_reuseFailAlloc_943_, 3, v_postponed_934_);
lean_ctor_set(v_reuseFailAlloc_943_, 4, v_diag_935_);
v___x_940_ = v_reuseFailAlloc_943_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
lean_object* v___x_941_; uint8_t v_tag_942_; 
v___x_941_ = lean_st_ref_put(v___y_922_, v___x_940_);
v_tag_942_ = 0;
struct lean_results_1 _res = {v_fst_929_, v_tag_942_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0___redArg___boxed(lean_object* v_e_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
lean_object* v_res_949_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0___redArg(v_e_946_, v___y_947_);
v_res_949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_949_, 0, _res.v0);
}
lean_dec(v___y_947_);
return v_res_949_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0(lean_object* v_e_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0___redArg(v_e_950_, v___y_952_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0___boxed(lean_object* v_e_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_){
_start:
{
lean_object* v_res_964_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0(v_e_958_, v___y_959_, v___y_960_, v___y_961_, v___y_962_);
v_res_964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_964_, 0, _res.v0);
}
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
return v_res_964_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_findSplit_x3f(lean_object* v_e_965_, uint8_t v_kind_966_, lean_object* v_exceptionSet_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_){
_start:
{
lean_object* v___y_973_; uint8_t v___y_974_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0___redArg(v_e_965_, v_a_969_);
v___y_973_ = _res.v0;
v___y_974_ = _res.v1;
}
return l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_go(v_kind_966_, v_exceptionSet_967_, v___y_973_, v_a_968_, v_a_969_, v_a_970_, v_a_971_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_findSplit_x3f___boxed(lean_object* v_e_977_, lean_object* v_kind_978_, lean_object* v_exceptionSet_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_){
_start:
{
uint8_t v_kind_boxed_985_; lean_object* v_res_986_; 
v_kind_boxed_985_ = lean_unbox(v_kind_978_);
{
struct lean_results_1 _res = l_Lean_Meta_findSplit_x3f(v_e_977_, v_kind_boxed_985_, v_exceptionSet_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_);
v_res_986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_986_, 0, _res.v0);
}
lean_dec(v_a_983_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_981_);
lean_dec_ref(v_a_980_);
return v_res_986_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__0(void){
_start:
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; 
v___x_987_ = lean_box(0);
v___x_988_ = lean_unsigned_to_nat(16u);
v___x_989_ = lean_mk_array(v___x_988_, v___x_987_);
return v___x_989_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__1(void){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; 
v___x_990_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__0, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__0);
v___x_991_ = lean_unsigned_to_nat(0u);
v___x_992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_992_, 0, v___x_991_);
lean_ctor_set(v___x_992_, 1, v___x_990_);
return v___x_992_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f(lean_object* v_e_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_){
_start:
{
uint8_t v___x_999_; lean_object* v___x_1000_; lean_object* v___y_1001_; uint8_t v___y_1002_; 
v___x_999_ = 0;
v___x_1000_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__1, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__1_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___closed__1);
{
struct lean_results_1 _res = l_Lean_Meta_findSplit_x3f(v_e_993_, v___x_999_, v___x_1000_, v_a_994_, v_a_995_, v_a_996_, v_a_997_);
v___y_1001_ = _res.v0;
v___y_1002_ = _res.v1;
}
if (v___y_1002_ == 0)
{
if (lean_obj_tag(v___y_1001_) == 1)
{
lean_object* v_val_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1016_; 
v_val_1003_ = lean_ctor_get(v___y_1001_, 0);
v_isSharedCheck_1016_ = !lean_is_exclusive(v___y_1001_);
if (v_isSharedCheck_1016_ == 0)
{
v___x_1005_ = v___y_1001_;
v_isShared_1006_ = v_isSharedCheck_1016_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_val_1003_);
lean_dec(v___y_1001_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1016_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1007_ = lean_unsigned_to_nat(3u);
v___x_1008_ = l_Lean_Expr_getRevArg_x21(v_val_1003_, v___x_1007_);
v___x_1009_ = lean_unsigned_to_nat(2u);
v___x_1010_ = l_Lean_Expr_getRevArg_x21(v_val_1003_, v___x_1009_);
lean_dec(v_val_1003_);
v___x_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1008_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
if (v_isShared_1006_ == 0)
{
lean_ctor_set(v___x_1005_, 0, v___x_1011_);
v___x_1013_ = v___x_1005_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v___x_1011_);
v___x_1013_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
uint8_t v_tag_1014_; 
v_tag_1014_ = 0;
struct lean_results_1 _res = {v___x_1013_, v_tag_1014_};
return _res;
}
}
}
else
{
lean_object* v___x_1017_; uint8_t v_tag_1018_; 
lean_dec(v___y_1001_);
v___x_1017_ = lean_box(0);
v_tag_1018_ = 0;
struct lean_results_1 _res = {v___x_1017_, v_tag_1018_};
return _res;
}
}
else
{
uint8_t v_tag_1019_; 
v_tag_1019_ = 1;
struct lean_results_1 _res = {v___y_1001_, v_tag_1019_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f___boxed(lean_object* v_e_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_){
_start:
{
lean_object* v_res_1026_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f(v_e_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_);
v_res_1026_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1026_, 0, _res.v0);
}
lean_dec(v_a_1024_);
lean_dec_ref(v_a_1023_);
lean_dec(v_a_1022_);
lean_dec_ref(v_a_1021_);
return v_res_1026_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__spec__0(lean_object* v_name_1027_, lean_object* v_decl_1028_, lean_object* v_ref_1029_){
_start:
{
lean_object* v_defValue_1031_; lean_object* v_descr_1032_; lean_object* v_deprecation_x3f_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; 
v_defValue_1031_ = lean_ctor_get(v_decl_1028_, 0);
v_descr_1032_ = lean_ctor_get(v_decl_1028_, 1);
v_deprecation_x3f_1033_ = lean_ctor_get(v_decl_1028_, 2);
v___x_1034_ = lean_alloc_ctor(1, 0, 1);
v___x_1035_ = lean_unbox(v_defValue_1031_);
lean_ctor_set_uint8(v___x_1034_, 0, v___x_1035_);
lean_inc(v_deprecation_x3f_1033_);
lean_inc_ref(v_descr_1032_);
lean_inc_n(v_name_1027_, 2);
v___x_1036_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1036_, 0, v_name_1027_);
lean_ctor_set(v___x_1036_, 1, v_ref_1029_);
lean_ctor_set(v___x_1036_, 2, v___x_1034_);
lean_ctor_set(v___x_1036_, 3, v_descr_1032_);
lean_ctor_set(v___x_1036_, 4, v_deprecation_x3f_1033_);
v___x_1037_ = lean_register_option(v_name_1027_, v___x_1036_);
if (lean_ptr_tag(v___x_1037_) == 0)
{
lean_object* v___x_1038_; uint8_t v_tag_1039_; 
lean_dec_ref_known(v___x_1037_, 1);
lean_inc(v_defValue_1031_);
v___x_1038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1038_, 0, v_name_1027_);
lean_ctor_set(v___x_1038_, 1, v_defValue_1031_);
v_tag_1039_ = 0;
struct lean_results_1 _res = {v___x_1038_, v_tag_1039_};
return _res;
}
else
{
lean_object* v_a_1040_; uint8_t v_tag_1041_; 
lean_dec(v_name_1027_);
v_a_1040_ = lean_ctor_get(v___x_1037_, 0);
lean_inc(v_a_1040_);
lean_dec_ref_known(v___x_1037_, 1);
v_tag_1041_ = 1;
struct lean_results_1 _res = {v_a_1040_, v_tag_1041_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_1042_, lean_object* v_decl_1043_, lean_object* v_ref_1044_, lean_object* v_a_1045_){
_start:
{
lean_object* v_res_1046_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__spec__0(v_name_1042_, v_decl_1043_, v_ref_1044_);
v_res_1046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1046_, 0, _res.v0);
}
lean_dec_ref(v_decl_1043_);
return v_res_1046_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; 
v___x_1065_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_));
v___x_1066_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_));
v___x_1067_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4__spec__0(v___x_1065_, v___x_1066_, v___x_1067_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4____boxed(lean_object* v_a_1070_){
_start:
{
lean_object* v_res_1071_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4_();
v_res_1071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1071_, 0, _res.v0);
}
return v_res_1071_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1072_; 
v___x_1072_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1072_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0);
v___x_1074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1073_);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg(){
_start:
{
lean_object* v___x_1076_; 
v___x_1076_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__1);
return v___x_1076_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___boxed(lean_object* v___dummy_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg();
return v_res_1078_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1079_; 
v___x_1079_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg();
return v___x_1079_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0(lean_object* v_00_u03b2_1080_){
_start:
{
lean_object* v___x_1081_; 
v___x_1081_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0);
return v___x_1081_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1082_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0);
v___x_1083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1083_, 0, v___x_1082_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg(){
_start:
{
lean_object* v___x_1085_; 
v___x_1085_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg___closed__0);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg___boxed(lean_object* v___dummy_1086_){
_start:
{
lean_object* v_res_1087_; 
v_res_1087_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg();
return v_res_1087_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1088_; 
v___x_1088_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___redArg();
return v___x_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1(lean_object* v_00_u03b2_1089_){
_start:
{
lean_object* v___x_1090_; 
v___x_1090_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0);
return v___x_1090_;
}
}
static lean_object* _init_l_Lean_Meta_SplitIf_getSimpContext___closed__0(void){
_start:
{
lean_object* v___x_1091_; 
v___x_1091_ = l_Lean_Meta_DiscrTree_empty___redArg();
return v___x_1091_;
}
}
static lean_object* _init_l_Lean_Meta_SplitIf_getSimpContext___closed__1(void){
_start:
{
lean_object* v___x_1092_; 
v___x_1092_ = l_Lean_ImportedConsts_empty___redArg();
return v___x_1092_;
}
}
static lean_object* _init_l_Lean_Meta_SplitIf_getSimpContext___closed__3(void){
_start:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1095_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0);
v___x_1096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1096_, 0, v___x_1095_);
return v___x_1096_;
}
}
static lean_object* _init_l_Lean_Meta_SplitIf_getSimpContext___closed__4(void){
_start:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1097_ = lean_obj_once(&l_Lean_Meta_SplitIf_getSimpContext___closed__3, &l_Lean_Meta_SplitIf_getSimpContext___closed__3_once, _init_l_Lean_Meta_SplitIf_getSimpContext___closed__3);
v___x_1098_ = ((lean_object*)(l_Lean_Meta_SplitIf_getSimpContext___closed__2));
v___x_1099_ = lean_obj_once(&l_Lean_Meta_SplitIf_getSimpContext___closed__1, &l_Lean_Meta_SplitIf_getSimpContext___closed__1_once, _init_l_Lean_Meta_SplitIf_getSimpContext___closed__1);
v___x_1100_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1099_);
lean_ctor_set(v___x_1100_, 1, v___x_1098_);
lean_ctor_set(v___x_1100_, 2, v___x_1098_);
lean_ctor_set(v___x_1100_, 3, v___x_1097_);
return v___x_1100_;
}
}
static lean_object* _init_l_Lean_Meta_SplitIf_getSimpContext___closed__5(void){
_start:
{
lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; 
v___x_1101_ = lean_obj_once(&l_Lean_Meta_SplitIf_getSimpContext___closed__3, &l_Lean_Meta_SplitIf_getSimpContext___closed__3_once, _init_l_Lean_Meta_SplitIf_getSimpContext___closed__3);
v___x_1102_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0);
v___x_1103_ = lean_obj_once(&l_Lean_Meta_SplitIf_getSimpContext___closed__4, &l_Lean_Meta_SplitIf_getSimpContext___closed__4_once, _init_l_Lean_Meta_SplitIf_getSimpContext___closed__4);
v___x_1104_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1104_, 0, v___x_1103_);
lean_ctor_set(v___x_1104_, 1, v___x_1102_);
lean_ctor_set(v___x_1104_, 2, v___x_1101_);
return v___x_1104_;
}
}
static lean_object* _init_l_Lean_Meta_SplitIf_getSimpContext___closed__6(void){
_start:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v_s_1110_; 
v___x_1105_ = lean_obj_once(&l_Lean_Meta_SplitIf_getSimpContext___closed__3, &l_Lean_Meta_SplitIf_getSimpContext___closed__3_once, _init_l_Lean_Meta_SplitIf_getSimpContext___closed__3);
v___x_1106_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___closed__0);
v___x_1107_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0);
v___x_1108_ = lean_obj_once(&l_Lean_Meta_SplitIf_getSimpContext___closed__5, &l_Lean_Meta_SplitIf_getSimpContext___closed__5_once, _init_l_Lean_Meta_SplitIf_getSimpContext___closed__5);
v___x_1109_ = lean_obj_once(&l_Lean_Meta_SplitIf_getSimpContext___closed__0, &l_Lean_Meta_SplitIf_getSimpContext___closed__0_once, _init_l_Lean_Meta_SplitIf_getSimpContext___closed__0);
v_s_1110_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_s_1110_, 0, v___x_1109_);
lean_ctor_set(v_s_1110_, 1, v___x_1109_);
lean_ctor_set(v_s_1110_, 2, v___x_1108_);
lean_ctor_set(v_s_1110_, 3, v___x_1107_);
lean_ctor_set(v_s_1110_, 4, v___x_1106_);
lean_ctor_set(v_s_1110_, 5, v___x_1105_);
return v_s_1110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SplitIf_getSimpContext(lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_){
_start:
{
lean_object* v_s_1128_; lean_object* v___x_1129_; uint8_t v___x_1130_; uint8_t v___x_1131_; lean_object* v___x_1132_; lean_object* v___y_1133_; uint8_t v___y_1134_; 
v_s_1128_ = lean_obj_once(&l_Lean_Meta_SplitIf_getSimpContext___closed__6, &l_Lean_Meta_SplitIf_getSimpContext___closed__6_once, _init_l_Lean_Meta_SplitIf_getSimpContext___closed__6);
v___x_1129_ = ((lean_object*)(l_Lean_Meta_SplitIf_getSimpContext___closed__8));
v___x_1130_ = 1;
v___x_1131_ = 0;
v___x_1132_ = lean_unsigned_to_nat(1000u);
{
struct lean_results_1 _res = l_Lean_Meta_SimpTheorems_addConst(v_s_1128_, v___x_1129_, v___x_1130_, v___x_1131_, v___x_1132_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_);
v___y_1133_ = _res.v0;
v___y_1134_ = _res.v1;
}
if (v___y_1134_ == 0)
{
lean_object* v___x_1135_; lean_object* v___y_1136_; uint8_t v___y_1137_; 
v___x_1135_ = ((lean_object*)(l_Lean_Meta_SplitIf_getSimpContext___closed__10));
{
struct lean_results_1 _res = l_Lean_Meta_SimpTheorems_addConst(v___y_1133_, v___x_1135_, v___x_1130_, v___x_1131_, v___x_1132_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_);
v___y_1136_ = _res.v0;
v___y_1137_ = _res.v1;
}
if (v___y_1137_ == 0)
{
lean_object* v___x_1138_; lean_object* v___y_1139_; uint8_t v___y_1140_; 
v___x_1138_ = ((lean_object*)(l_Lean_Meta_SplitIf_getSimpContext___closed__12));
{
struct lean_results_1 _res = l_Lean_Meta_SimpTheorems_addConst(v___y_1136_, v___x_1138_, v___x_1130_, v___x_1131_, v___x_1132_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_);
v___y_1139_ = _res.v0;
v___y_1140_ = _res.v1;
}
if (v___y_1140_ == 0)
{
lean_object* v___x_1141_; lean_object* v___y_1142_; uint8_t v___y_1143_; 
v___x_1141_ = ((lean_object*)(l_Lean_Meta_SplitIf_getSimpContext___closed__14));
{
struct lean_results_1 _res = l_Lean_Meta_SimpTheorems_addConst(v___y_1139_, v___x_1141_, v___x_1130_, v___x_1131_, v___x_1132_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_);
v___y_1142_ = _res.v0;
v___y_1143_ = _res.v1;
}
if (v___y_1143_ == 0)
{
lean_object* v___y_1144_; uint8_t v___y_1145_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSimpCongrTheorems___redArg(v_a_1126_);
v___y_1144_ = _res.v0;
v___y_1145_ = _res.v1;
}
if (v___y_1145_ == 0)
{
lean_object* v___x_1146_; lean_object* v_maxSteps_1147_; lean_object* v_maxDischargeDepth_1148_; uint8_t v_contextual_1149_; uint8_t v_memoize_1150_; uint8_t v_singlePass_1151_; uint8_t v_zeta_1152_; uint8_t v_beta_1153_; uint8_t v_eta_1154_; uint8_t v_etaStruct_1155_; uint8_t v_iota_1156_; uint8_t v_proj_1157_; uint8_t v_decide_1158_; uint8_t v_arith_1159_; uint8_t v_autoUnfold_1160_; uint8_t v_failIfUnchanged_1161_; uint8_t v_ground_1162_; uint8_t v_unfoldPartialApp_1163_; uint8_t v_zetaDelta_1164_; uint8_t v_index_1165_; uint8_t v_implicitDefEqProofs_1166_; uint8_t v_zetaUnused_1167_; uint8_t v_catchRuntime_1168_; uint8_t v_zetaHave_1169_; uint8_t v_congrConsts_1170_; uint8_t v_bitVecOfNat_1171_; uint8_t v_warnExponents_1172_; uint8_t v_suggestions_1173_; lean_object* v_maxSuggestions_1174_; uint8_t v_locals_1175_; uint8_t v_instances_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1146_ = l_Lean_Meta_Simp_neutralConfig;
v_maxSteps_1147_ = lean_ctor_get(v___x_1146_, 0);
v_maxDischargeDepth_1148_ = lean_ctor_get(v___x_1146_, 1);
v_contextual_1149_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3);
v_memoize_1150_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 1);
v_singlePass_1151_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 2);
v_zeta_1152_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 3);
v_beta_1153_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 4);
v_eta_1154_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 5);
v_etaStruct_1155_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 6);
v_iota_1156_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 7);
v_proj_1157_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 8);
v_decide_1158_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 9);
v_arith_1159_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 10);
v_autoUnfold_1160_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 11);
v_failIfUnchanged_1161_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 13);
v_ground_1162_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 14);
v_unfoldPartialApp_1163_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 15);
v_zetaDelta_1164_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 16);
v_index_1165_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 17);
v_implicitDefEqProofs_1166_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 18);
v_zetaUnused_1167_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 19);
v_catchRuntime_1168_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 20);
v_zetaHave_1169_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 21);
v_congrConsts_1170_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 23);
v_bitVecOfNat_1171_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 24);
v_warnExponents_1172_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 25);
v_suggestions_1173_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 26);
v_maxSuggestions_1174_ = lean_ctor_get(v___x_1146_, 2);
v_locals_1175_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 27);
v_instances_1176_ = lean_ctor_get_uint8(v___x_1146_, sizeof(void*)*3 + 28);
lean_inc(v_maxSuggestions_1174_);
lean_inc(v_maxDischargeDepth_1148_);
lean_inc(v_maxSteps_1147_);
v___x_1177_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_1177_, 0, v_maxSteps_1147_);
lean_ctor_set(v___x_1177_, 1, v_maxDischargeDepth_1148_);
lean_ctor_set(v___x_1177_, 2, v_maxSuggestions_1174_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3, v_contextual_1149_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 1, v_memoize_1150_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 2, v_singlePass_1151_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 3, v_zeta_1152_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 4, v_beta_1153_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 5, v_eta_1154_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 6, v_etaStruct_1155_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 7, v_iota_1156_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 8, v_proj_1157_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 9, v_decide_1158_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 10, v_arith_1159_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 11, v_autoUnfold_1160_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 12, v___x_1131_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 13, v_failIfUnchanged_1161_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 14, v_ground_1162_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 15, v_unfoldPartialApp_1163_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 16, v_zetaDelta_1164_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 17, v_index_1165_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 18, v_implicitDefEqProofs_1166_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 19, v_zetaUnused_1167_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 20, v_catchRuntime_1168_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 21, v_zetaHave_1169_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 22, v___x_1130_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 23, v_congrConsts_1170_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 24, v_bitVecOfNat_1171_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 25, v_warnExponents_1172_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 26, v_suggestions_1173_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 27, v_locals_1175_);
lean_ctor_set_uint8(v___x_1177_, sizeof(void*)*3 + 28, v_instances_1176_);
v___x_1178_ = lean_unsigned_to_nat(1u);
v___x_1179_ = lean_mk_empty_array_with_capacity(v___x_1178_);
v___x_1180_ = lean_array_push(v___x_1179_, v___y_1142_);
v___x_1181_ = l_Lean_Options_empty;
return l_Lean_Meta_Simp_mkContext___redArg(v___x_1177_, v___x_1180_, v___y_1144_, v___x_1181_, v_a_1123_, v_a_1125_, v_a_1126_);
}
else
{
uint8_t v_tag_1184_; 
lean_dec(v___y_1142_);
v_tag_1184_ = 1;
struct lean_results_1 _res = {v___y_1144_, v_tag_1184_};
return _res;
}
}
else
{
uint8_t v_tag_1185_; 
v_tag_1185_ = 1;
struct lean_results_1 _res = {v___y_1142_, v_tag_1185_};
return _res;
}
}
else
{
uint8_t v_tag_1186_; 
v_tag_1186_ = 1;
struct lean_results_1 _res = {v___y_1139_, v_tag_1186_};
return _res;
}
}
else
{
uint8_t v_tag_1187_; 
v_tag_1187_ = 1;
struct lean_results_1 _res = {v___y_1136_, v_tag_1187_};
return _res;
}
}
else
{
uint8_t v_tag_1188_; 
v_tag_1188_ = 1;
struct lean_results_1 _res = {v___y_1133_, v_tag_1188_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitIf_getSimpContext___boxed(lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_){
_start:
{
lean_object* v_res_1194_; 
{
struct lean_results_1 _res = l_Lean_Meta_SplitIf_getSimpContext(v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_);
v_res_1194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1194_, 0, _res.v0);
}
lean_dec(v_a_1192_);
lean_dec_ref(v_a_1191_);
lean_dec(v_a_1190_);
lean_dec_ref(v_a_1189_);
return v_res_1194_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg(lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_){
_start:
{
lean_object* v___y_1201_; uint8_t v___y_1202_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSimpCongrTheorems___redArg(v_a_1199_);
v___y_1201_ = _res.v0;
v___y_1202_ = _res.v1;
}
if (v___y_1202_ == 0)
{
lean_object* v___x_1203_; lean_object* v_maxSteps_1204_; lean_object* v_maxDischargeDepth_1205_; uint8_t v_contextual_1206_; uint8_t v_memoize_1207_; uint8_t v_singlePass_1208_; uint8_t v_zeta_1209_; uint8_t v_beta_1210_; uint8_t v_eta_1211_; uint8_t v_etaStruct_1212_; uint8_t v_iota_1213_; uint8_t v_proj_1214_; uint8_t v_decide_1215_; uint8_t v_arith_1216_; uint8_t v_autoUnfold_1217_; uint8_t v_failIfUnchanged_1218_; uint8_t v_ground_1219_; uint8_t v_unfoldPartialApp_1220_; uint8_t v_zetaDelta_1221_; uint8_t v_index_1222_; uint8_t v_implicitDefEqProofs_1223_; uint8_t v_zetaUnused_1224_; uint8_t v_catchRuntime_1225_; uint8_t v_zetaHave_1226_; uint8_t v_congrConsts_1227_; uint8_t v_bitVecOfNat_1228_; uint8_t v_warnExponents_1229_; uint8_t v_suggestions_1230_; lean_object* v_maxSuggestions_1231_; uint8_t v_locals_1232_; uint8_t v_instances_1233_; uint8_t v___x_1234_; uint8_t v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1203_ = l_Lean_Meta_Simp_neutralConfig;
v_maxSteps_1204_ = lean_ctor_get(v___x_1203_, 0);
v_maxDischargeDepth_1205_ = lean_ctor_get(v___x_1203_, 1);
v_contextual_1206_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3);
v_memoize_1207_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 1);
v_singlePass_1208_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 2);
v_zeta_1209_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 3);
v_beta_1210_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 4);
v_eta_1211_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 5);
v_etaStruct_1212_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 6);
v_iota_1213_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 7);
v_proj_1214_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 8);
v_decide_1215_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 9);
v_arith_1216_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 10);
v_autoUnfold_1217_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 11);
v_failIfUnchanged_1218_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 13);
v_ground_1219_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 14);
v_unfoldPartialApp_1220_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 15);
v_zetaDelta_1221_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 16);
v_index_1222_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 17);
v_implicitDefEqProofs_1223_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 18);
v_zetaUnused_1224_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 19);
v_catchRuntime_1225_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 20);
v_zetaHave_1226_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 21);
v_congrConsts_1227_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 23);
v_bitVecOfNat_1228_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 24);
v_warnExponents_1229_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 25);
v_suggestions_1230_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 26);
v_maxSuggestions_1231_ = lean_ctor_get(v___x_1203_, 2);
v_locals_1232_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 27);
v_instances_1233_ = lean_ctor_get_uint8(v___x_1203_, sizeof(void*)*3 + 28);
v___x_1234_ = 0;
v___x_1235_ = 1;
lean_inc(v_maxSuggestions_1231_);
lean_inc(v_maxDischargeDepth_1205_);
lean_inc(v_maxSteps_1204_);
v___x_1236_ = lean_alloc_ctor(0, 3, 29);
lean_ctor_set(v___x_1236_, 0, v_maxSteps_1204_);
lean_ctor_set(v___x_1236_, 1, v_maxDischargeDepth_1205_);
lean_ctor_set(v___x_1236_, 2, v_maxSuggestions_1231_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3, v_contextual_1206_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 1, v_memoize_1207_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 2, v_singlePass_1208_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 3, v_zeta_1209_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 4, v_beta_1210_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 5, v_eta_1211_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 6, v_etaStruct_1212_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 7, v_iota_1213_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 8, v_proj_1214_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 9, v_decide_1215_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 10, v_arith_1216_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 11, v_autoUnfold_1217_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 12, v___x_1234_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 13, v_failIfUnchanged_1218_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 14, v_ground_1219_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 15, v_unfoldPartialApp_1220_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 16, v_zetaDelta_1221_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 17, v_index_1222_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 18, v_implicitDefEqProofs_1223_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 19, v_zetaUnused_1224_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 20, v_catchRuntime_1225_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 21, v_zetaHave_1226_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 22, v___x_1235_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 23, v_congrConsts_1227_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 24, v_bitVecOfNat_1228_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 25, v_warnExponents_1229_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 26, v_suggestions_1230_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 27, v_locals_1232_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 28, v_instances_1233_);
v___x_1237_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg___closed__0));
v___x_1238_ = l_Lean_Options_empty;
return l_Lean_Meta_Simp_mkContext___redArg(v___x_1236_, v___x_1237_, v___y_1201_, v___x_1238_, v_a_1197_, v_a_1198_, v_a_1199_);
}
else
{
uint8_t v_tag_1241_; 
v_tag_1241_ = 1;
struct lean_results_1 _res = {v___y_1201_, v_tag_1241_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg___boxed(lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_){
_start:
{
lean_object* v_res_1246_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg(v_a_1242_, v_a_1243_, v_a_1244_);
v_res_1246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1246_, 0, _res.v0);
}
lean_dec(v_a_1244_);
lean_dec_ref(v_a_1243_);
lean_dec_ref(v_a_1242_);
return v_res_1246_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27(lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_){
_start:
{
return l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg(v_a_1247_, v_a_1249_, v_a_1250_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___boxed(lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_){
_start:
{
lean_object* v_res_1259_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27(v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_);
v_res_1259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1259_, 0, _res.v0);
}
lean_dec(v_a_1257_);
lean_dec_ref(v_a_1256_);
lean_dec(v_a_1255_);
lean_dec_ref(v_a_1254_);
return v_res_1259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0___redArg(lean_object* v_e_1260_, lean_object* v___y_1261_){
_start:
{
uint8_t v___x_1263_; 
v___x_1263_ = l_Lean_Expr_hasMVar(v_e_1260_);
if (v___x_1263_ == 0)
{
uint8_t v_tag_1264_; 
v_tag_1264_ = 0;
struct lean_results_1 _res = {v_e_1260_, v_tag_1264_};
return _res;
}
else
{
lean_object* v___x_1265_; lean_object* v_mctx_1266_; lean_object* v___x_1267_; lean_object* v_fst_1268_; lean_object* v_snd_1269_; lean_object* v___x_1270_; lean_object* v_cache_1271_; lean_object* v_zetaDeltaFVarIds_1272_; lean_object* v_postponed_1273_; lean_object* v_diag_1274_; lean_object* v___x_1276_; uint8_t v_isShared_1277_; uint8_t v_isSharedCheck_1283_; 
v___x_1265_ = lean_st_ref_get(v___y_1261_);
v_mctx_1266_ = lean_ctor_get(v___x_1265_, 0);
lean_inc_ref(v_mctx_1266_);
lean_dec(v___x_1265_);
v___x_1267_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1260_, v_mctx_1266_);
v_fst_1268_ = lean_ctor_get(v___x_1267_, 0);
lean_inc(v_fst_1268_);
v_snd_1269_ = lean_ctor_get(v___x_1267_, 1);
lean_inc(v_snd_1269_);
lean_dec_ref(v___x_1267_);
v___x_1270_ = lean_st_ref_take(v___y_1261_);
v_cache_1271_ = lean_ctor_get(v___x_1270_, 1);
v_zetaDeltaFVarIds_1272_ = lean_ctor_get(v___x_1270_, 2);
v_postponed_1273_ = lean_ctor_get(v___x_1270_, 3);
v_diag_1274_ = lean_ctor_get(v___x_1270_, 4);
v_isSharedCheck_1283_ = !lean_is_exclusive(v___x_1270_);
if (v_isSharedCheck_1283_ == 0)
{
lean_object* v_unused_1284_; 
v_unused_1284_ = lean_ctor_get(v___x_1270_, 0);
lean_dec(v_unused_1284_);
v___x_1276_ = v___x_1270_;
v_isShared_1277_ = v_isSharedCheck_1283_;
goto v_resetjp_1275_;
}
else
{
lean_inc(v_diag_1274_);
lean_inc(v_postponed_1273_);
lean_inc(v_zetaDeltaFVarIds_1272_);
lean_inc(v_cache_1271_);
lean_dec(v___x_1270_);
v___x_1276_ = lean_box(0);
v_isShared_1277_ = v_isSharedCheck_1283_;
goto v_resetjp_1275_;
}
v_resetjp_1275_:
{
lean_object* v___x_1279_; 
if (v_isShared_1277_ == 0)
{
lean_ctor_set(v___x_1276_, 0, v_snd_1269_);
v___x_1279_ = v___x_1276_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v_snd_1269_);
lean_ctor_set(v_reuseFailAlloc_1282_, 1, v_cache_1271_);
lean_ctor_set(v_reuseFailAlloc_1282_, 2, v_zetaDeltaFVarIds_1272_);
lean_ctor_set(v_reuseFailAlloc_1282_, 3, v_postponed_1273_);
lean_ctor_set(v_reuseFailAlloc_1282_, 4, v_diag_1274_);
v___x_1279_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
lean_object* v___x_1280_; uint8_t v_tag_1281_; 
v___x_1280_ = lean_st_ref_put(v___y_1261_, v___x_1279_);
v_tag_1281_ = 0;
struct lean_results_1 _res = {v_fst_1268_, v_tag_1281_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0___redArg___boxed(lean_object* v_e_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_){
_start:
{
lean_object* v_res_1288_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0___redArg(v_e_1285_, v___y_1286_);
v_res_1288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1288_, 0, _res.v0);
}
lean_dec(v___y_1286_);
return v_res_1288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0(lean_object* v_e_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0___redArg(v_e_1289_, v___y_1294_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0___boxed(lean_object* v_e_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_){
_start:
{
lean_object* v_res_1309_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0(v_e_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_);
v_res_1309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1309_, 0, _res.v0);
}
lean_dec(v___y_1307_);
lean_dec_ref(v___y_1306_);
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
return v_res_1309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2___redArg(lean_object* v_cls_1310_, lean_object* v_msg_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_){
_start:
{
lean_object* v_ref_1317_; lean_object* v___y_1318_; uint8_t v___y_1319_; lean_object* v___x_1320_; lean_object* v_traceState_1321_; lean_object* v_env_1322_; lean_object* v_nextMacroScope_1323_; lean_object* v_ngen_1324_; lean_object* v_auxDeclNGen_1325_; lean_object* v_cache_1326_; lean_object* v_recordedDeps_1327_; lean_object* v_messages_1328_; lean_object* v_infoState_1329_; lean_object* v_snapshotTasks_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1358_; 
v_ref_1317_ = lean_ctor_get(v___y_1314_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0_spec__0(v_msg_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_);
v___y_1318_ = _res.v0;
v___y_1319_ = _res.v1;
}
v___x_1320_ = lean_st_ref_take(v___y_1315_);
v_traceState_1321_ = lean_ctor_get(v___x_1320_, 4);
v_env_1322_ = lean_ctor_get(v___x_1320_, 0);
v_nextMacroScope_1323_ = lean_ctor_get(v___x_1320_, 1);
v_ngen_1324_ = lean_ctor_get(v___x_1320_, 2);
v_auxDeclNGen_1325_ = lean_ctor_get(v___x_1320_, 3);
v_cache_1326_ = lean_ctor_get(v___x_1320_, 5);
v_recordedDeps_1327_ = lean_ctor_get(v___x_1320_, 6);
v_messages_1328_ = lean_ctor_get(v___x_1320_, 7);
v_infoState_1329_ = lean_ctor_get(v___x_1320_, 8);
v_snapshotTasks_1330_ = lean_ctor_get(v___x_1320_, 9);
v_isSharedCheck_1358_ = !lean_is_exclusive(v___x_1320_);
if (v_isSharedCheck_1358_ == 0)
{
v___x_1332_ = v___x_1320_;
v_isShared_1333_ = v_isSharedCheck_1358_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_snapshotTasks_1330_);
lean_inc(v_infoState_1329_);
lean_inc(v_messages_1328_);
lean_inc(v_recordedDeps_1327_);
lean_inc(v_cache_1326_);
lean_inc(v_traceState_1321_);
lean_inc(v_auxDeclNGen_1325_);
lean_inc(v_ngen_1324_);
lean_inc(v_nextMacroScope_1323_);
lean_inc(v_env_1322_);
lean_dec(v___x_1320_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1358_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
uint64_t v_tid_1334_; lean_object* v_traces_1335_; lean_object* v___x_1337_; uint8_t v_isShared_1338_; uint8_t v_isSharedCheck_1357_; 
v_tid_1334_ = lean_ctor_get_uint64(v_traceState_1321_, sizeof(void*)*1);
v_traces_1335_ = lean_ctor_get(v_traceState_1321_, 0);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_traceState_1321_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1337_ = v_traceState_1321_;
v_isShared_1338_ = v_isSharedCheck_1357_;
goto v_resetjp_1336_;
}
else
{
lean_inc(v_traces_1335_);
lean_dec(v_traceState_1321_);
v___x_1337_ = lean_box(0);
v_isShared_1338_ = v_isSharedCheck_1357_;
goto v_resetjp_1336_;
}
v_resetjp_1336_:
{
lean_object* v___x_1339_; lean_object* v___x_1340_; double v___x_1341_; uint8_t v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1350_; 
v___x_1339_ = lean_box(0);
v___x_1340_ = lean_box(0);
v___x_1341_ = lean_float_of_bits(0ULL);
v___x_1342_ = 0;
v___x_1343_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___closed__0));
v___x_1344_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1344_, 0, v_cls_1310_);
lean_ctor_set(v___x_1344_, 1, v___x_1340_);
lean_ctor_set(v___x_1344_, 2, v___x_1343_);
lean_ctor_set_float(v___x_1344_, sizeof(void*)*3, v___x_1341_);
lean_ctor_set_float(v___x_1344_, sizeof(void*)*3 + 8, v___x_1341_);
lean_ctor_set_uint8(v___x_1344_, sizeof(void*)*3 + 16, v___x_1342_);
v___x_1345_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0___closed__1));
v___x_1346_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1346_, 0, v___x_1344_);
lean_ctor_set(v___x_1346_, 1, v___y_1318_);
lean_ctor_set(v___x_1346_, 2, v___x_1345_);
lean_inc(v_ref_1317_);
v___x_1347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1347_, 0, v_ref_1317_);
lean_ctor_set(v___x_1347_, 1, v___x_1346_);
v___x_1348_ = l_Lean_PersistentArray_push___redArg(v_traces_1335_, v___x_1347_);
if (v_isShared_1338_ == 0)
{
lean_ctor_set(v___x_1337_, 0, v___x_1348_);
v___x_1350_ = v___x_1337_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v___x_1348_);
lean_ctor_set_uint64(v_reuseFailAlloc_1356_, sizeof(void*)*1, v_tid_1334_);
v___x_1350_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
lean_object* v___x_1352_; 
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 4, v___x_1350_);
v___x_1352_ = v___x_1332_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v_env_1322_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v_nextMacroScope_1323_);
lean_ctor_set(v_reuseFailAlloc_1355_, 2, v_ngen_1324_);
lean_ctor_set(v_reuseFailAlloc_1355_, 3, v_auxDeclNGen_1325_);
lean_ctor_set(v_reuseFailAlloc_1355_, 4, v___x_1350_);
lean_ctor_set(v_reuseFailAlloc_1355_, 5, v_cache_1326_);
lean_ctor_set(v_reuseFailAlloc_1355_, 6, v_recordedDeps_1327_);
lean_ctor_set(v_reuseFailAlloc_1355_, 7, v_messages_1328_);
lean_ctor_set(v_reuseFailAlloc_1355_, 8, v_infoState_1329_);
lean_ctor_set(v_reuseFailAlloc_1355_, 9, v_snapshotTasks_1330_);
v___x_1352_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
lean_object* v___x_1353_; uint8_t v_tag_1354_; 
v___x_1353_ = lean_st_ref_put(v___y_1315_, v___x_1352_);
v_tag_1354_ = 0;
struct lean_results_1 _res = {v___x_1339_, v_tag_1354_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2___redArg___boxed(lean_object* v_cls_1359_, lean_object* v_msg_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v_res_1366_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2___redArg(v_cls_1359_, v_msg_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
v_res_1366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1366_, 0, _res.v0);
}
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
return v_res_1366_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
v___x_1373_ = lean_box(0);
v___x_1374_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__3));
v___x_1375_ = l_Lean_mkConst(v___x_1374_, v___x_1373_);
return v___x_1375_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg(lean_object* v_numIndices_1376_, lean_object* v_a_1377_, lean_object* v_as_1378_, lean_object* v_i_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_){
_start:
{
lean_object* v_zero_1385_; uint8_t v_isZero_1386_; 
v_zero_1385_ = lean_unsigned_to_nat(0u);
v_isZero_1386_ = lean_nat_dec_eq(v_i_1379_, v_zero_1385_);
if (v_isZero_1386_ == 1)
{
lean_object* v___x_1387_; uint8_t v_tag_1388_; 
lean_dec(v_i_1379_);
lean_dec_ref(v_a_1377_);
v___x_1387_ = lean_box(0);
v_tag_1388_ = 0;
struct lean_results_1 _res = {v___x_1387_, v_tag_1388_};
return _res;
}
else
{
lean_object* v_one_1389_; lean_object* v_n_1390_; lean_object* v___x_1391_; 
v_one_1389_ = lean_unsigned_to_nat(1u);
v_n_1390_ = lean_nat_sub(v_i_1379_, v_one_1389_);
lean_dec(v_i_1379_);
v___x_1391_ = lean_array_fget(v_as_1378_, v_n_1390_);
if (!lean_is_scalar(v___x_1391_))
{
lean_object* v_val_1394_; lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1437_; 
v_val_1394_ = lean_ctor_get(v___x_1391_, 0);
v_isSharedCheck_1437_ = !lean_is_exclusive(v___x_1391_);
if (v_isSharedCheck_1437_ == 0)
{
v___x_1396_ = v___x_1391_;
v_isShared_1397_ = v_isSharedCheck_1437_;
goto v_resetjp_1395_;
}
else
{
lean_inc(v_val_1394_);
lean_dec(v___x_1391_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1437_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1398_; uint8_t v___x_1399_; 
v___x_1398_ = l_Lean_LocalDecl_index(v_val_1394_);
v___x_1399_ = lean_nat_dec_le(v_numIndices_1376_, v___x_1398_);
lean_dec(v___x_1398_);
if (v___x_1399_ == 0)
{
uint8_t v___x_1400_; 
v___x_1400_ = l_Lean_LocalDecl_isAuxDecl(v_val_1394_);
if (v___x_1400_ == 0)
{
lean_object* v___x_1401_; lean_object* v___y_1402_; uint8_t v___y_1403_; 
v___x_1401_ = l_Lean_LocalDecl_type(v_val_1394_);
lean_inc_ref(v___x_1401_);
lean_inc_ref(v_a_1377_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_1377_, v___x_1401_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_);
v___y_1402_ = _res.v0;
v___y_1403_ = _res.v1;
}
if (v___y_1403_ == 0)
{
uint8_t v___x_1404_; 
v___x_1404_ = lean_unbox(v___y_1402_);
lean_dec(v___y_1402_);
if (v___x_1404_ == 0)
{
lean_object* v___x_1405_; uint8_t v___x_1406_; 
v___x_1405_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__1));
v___x_1406_ = l_Lean_Expr_isAppOfArity(v_a_1377_, v___x_1405_, v_one_1389_);
if (v___x_1406_ == 0)
{
lean_dec_ref(v___x_1401_);
lean_del_object(v___x_1396_);
lean_dec(v_val_1394_);
v_i_1379_ = v_n_1390_;
goto _start;
}
else
{
lean_object* v___x_1409_; uint8_t v___x_1410_; 
v___x_1409_ = l_Lean_Expr_appArg_x21(v_a_1377_);
v___x_1410_ = l_Lean_Expr_isAppOfArity(v___x_1409_, v___x_1405_, v_one_1389_);
if (v___x_1410_ == 0)
{
lean_dec_ref(v___x_1409_);
lean_dec_ref(v___x_1401_);
lean_del_object(v___x_1396_);
lean_dec(v_val_1394_);
v_i_1379_ = v_n_1390_;
goto _start;
}
else
{
lean_object* v___x_1413_; lean_object* v___y_1414_; uint8_t v___y_1415_; 
v___x_1413_ = l_Lean_Expr_appArg_x21(v___x_1409_);
lean_dec_ref(v___x_1409_);
lean_inc_ref(v___x_1413_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_1413_, v___x_1401_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_);
v___y_1414_ = _res.v0;
v___y_1415_ = _res.v1;
}
if (v___y_1415_ == 0)
{
uint8_t v___x_1416_; 
v___x_1416_ = lean_unbox(v___y_1414_);
lean_dec(v___y_1414_);
if (v___x_1416_ == 0)
{
lean_dec_ref(v___x_1413_);
lean_del_object(v___x_1396_);
lean_dec(v_val_1394_);
v_i_1379_ = v_n_1390_;
goto _start;
}
else
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1423_; 
lean_dec(v_n_1390_);
lean_dec_ref(v_a_1377_);
v___x_1419_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__4, &l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__4);
v___x_1420_ = l_Lean_LocalDecl_toExpr(v_val_1394_);
v___x_1421_ = l_Lean_mkAppB(v___x_1419_, v___x_1413_, v___x_1420_);
if (v_isShared_1397_ == 0)
{
lean_ctor_set(v___x_1396_, 0, v___x_1421_);
v___x_1423_ = v___x_1396_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v___x_1421_);
v___x_1423_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
uint8_t v_tag_1424_; 
v_tag_1424_ = 0;
struct lean_results_1 _res = {v___x_1423_, v_tag_1424_};
return _res;
}
}
}
else
{
uint8_t v_tag_1426_; 
lean_dec_ref(v___x_1413_);
lean_del_object(v___x_1396_);
lean_dec(v_val_1394_);
lean_dec(v_n_1390_);
lean_dec_ref(v_a_1377_);
v_tag_1426_ = 1;
struct lean_results_1 _res = {v___y_1414_, v_tag_1426_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1427_; lean_object* v___x_1429_; 
lean_dec_ref(v___x_1401_);
lean_dec(v_n_1390_);
lean_dec_ref(v_a_1377_);
v___x_1427_ = l_Lean_LocalDecl_toExpr(v_val_1394_);
if (v_isShared_1397_ == 0)
{
lean_ctor_set(v___x_1396_, 0, v___x_1427_);
v___x_1429_ = v___x_1396_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v___x_1427_);
v___x_1429_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
uint8_t v_tag_1430_; 
v_tag_1430_ = 0;
struct lean_results_1 _res = {v___x_1429_, v_tag_1430_};
return _res;
}
}
}
else
{
uint8_t v_tag_1432_; 
lean_dec_ref(v___x_1401_);
lean_del_object(v___x_1396_);
lean_dec(v_val_1394_);
lean_dec(v_n_1390_);
lean_dec_ref(v_a_1377_);
v_tag_1432_ = 1;
struct lean_results_1 _res = {v___y_1402_, v_tag_1432_};
return _res;
}
}
else
{
lean_del_object(v___x_1396_);
lean_dec(v_val_1394_);
v_i_1379_ = v_n_1390_;
goto _start;
}
}
else
{
lean_del_object(v___x_1396_);
lean_dec(v_val_1394_);
v_i_1379_ = v_n_1390_;
goto _start;
}
}
}
else
{
v_i_1379_ = v_n_1390_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_numIndices_1438_, lean_object* v_a_1439_, lean_object* v_as_1440_, lean_object* v_i_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_){
_start:
{
lean_object* v_res_1447_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg(v_numIndices_1438_, v_a_1439_, v_as_1440_, v_i_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_);
v_res_1447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1447_, 0, _res.v0);
}
lean_dec(v___y_1445_);
lean_dec_ref(v___y_1444_);
lean_dec(v___y_1443_);
lean_dec_ref(v___y_1442_);
lean_dec_ref(v_as_1440_);
lean_dec(v_numIndices_1438_);
return v_res_1447_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5___redArg(lean_object* v_numIndices_1448_, lean_object* v_a_1449_, lean_object* v_as_1450_, lean_object* v_i_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_){
_start:
{
lean_object* v_zero_1460_; uint8_t v_isZero_1461_; 
v_zero_1460_ = lean_unsigned_to_nat(0u);
v_isZero_1461_ = lean_nat_dec_eq(v_i_1451_, v_zero_1460_);
if (v_isZero_1461_ == 1)
{
lean_object* v___x_1462_; uint8_t v_tag_1463_; 
lean_dec(v_i_1451_);
lean_dec_ref(v_a_1449_);
v___x_1462_ = lean_box(0);
v_tag_1463_ = 0;
struct lean_results_1 _res = {v___x_1462_, v_tag_1463_};
return _res;
}
else
{
lean_object* v_one_1464_; lean_object* v_n_1465_; lean_object* v___x_1466_; lean_object* v___y_1467_; uint8_t v___y_1468_; 
v_one_1464_ = lean_unsigned_to_nat(1u);
v_n_1465_ = lean_nat_sub(v_i_1451_, v_one_1464_);
lean_dec(v_i_1451_);
v___x_1466_ = lean_array_fget_borrowed(v_as_1450_, v_n_1465_);
lean_inc_ref(v_a_1449_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3(v_numIndices_1448_, v_a_1449_, v___x_1466_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_);
v___y_1467_ = _res.v0;
v___y_1468_ = _res.v1;
}
if (v___y_1468_ == 0)
{
if (!lean_is_scalar(v___y_1467_))
{
lean_dec(v_n_1465_);
lean_dec_ref(v_a_1449_);
struct lean_results_1 _res = {v___y_1467_, v___y_1468_};
return _res;
}
else
{
v_i_1451_ = v_n_1465_;
goto _start;
}
}
else
{
lean_dec(v_n_1465_);
lean_dec_ref(v_a_1449_);
struct lean_results_1 _res = {v___y_1467_, v___y_1468_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3(lean_object* v_numIndices_1471_, lean_object* v_a_1472_, lean_object* v_x_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_){
_start:
{
if (lean_ptr_tag(v_x_1473_) == 0)
{
lean_object* v_cs_1482_; lean_object* v___x_1483_; 
v_cs_1482_ = lean_ctor_get(v_x_1473_, 0);
v___x_1483_ = lean_array_get_size(v_cs_1482_);
return l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5___redArg(v_numIndices_1471_, v_a_1472_, v_cs_1482_, v___x_1483_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_);
}
else
{
lean_object* v_vs_1486_; lean_object* v___x_1487_; 
v_vs_1486_ = lean_ctor_get(v_x_1473_, 0);
v___x_1487_ = lean_array_get_size(v_vs_1486_);
return l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg(v_numIndices_1471_, v_a_1472_, v_vs_1486_, v___x_1487_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3___boxed(lean_object* v_numIndices_1490_, lean_object* v_a_1491_, lean_object* v_x_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_){
_start:
{
lean_object* v_res_1501_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3(v_numIndices_1490_, v_a_1491_, v_x_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_);
v_res_1501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1501_, 0, _res.v0);
}
lean_dec(v___y_1499_);
lean_dec_ref(v___y_1498_);
lean_dec(v___y_1497_);
lean_dec_ref(v___y_1496_);
lean_dec(v___y_1495_);
lean_dec_ref(v___y_1494_);
lean_dec(v___y_1493_);
lean_dec_ref(v_x_1492_);
lean_dec(v_numIndices_1490_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_numIndices_1502_, lean_object* v_a_1503_, lean_object* v_as_1504_, lean_object* v_i_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v_res_1514_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5___redArg(v_numIndices_1502_, v_a_1503_, v_as_1504_, v_i_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_);
v_res_1514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1514_, 0, _res.v0);
}
lean_dec(v___y_1512_);
lean_dec_ref(v___y_1511_);
lean_dec(v___y_1510_);
lean_dec_ref(v___y_1509_);
lean_dec(v___y_1508_);
lean_dec_ref(v___y_1507_);
lean_dec(v___y_1506_);
lean_dec_ref(v_as_1504_);
lean_dec(v_numIndices_1502_);
return v_res_1514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1(lean_object* v_numIndices_1515_, lean_object* v_a_1516_, lean_object* v_t_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_){
_start:
{
lean_object* v_root_1526_; lean_object* v_tail_1527_; lean_object* v___x_1528_; lean_object* v___y_1529_; uint8_t v___y_1530_; 
v_root_1526_ = lean_ctor_get(v_t_1517_, 0);
v_tail_1527_ = lean_ctor_get(v_t_1517_, 1);
v___x_1528_ = lean_array_get_size(v_tail_1527_);
lean_inc_ref(v_a_1516_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg(v_numIndices_1515_, v_a_1516_, v_tail_1527_, v___x_1528_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_);
v___y_1529_ = _res.v0;
v___y_1530_ = _res.v1;
}
if (v___y_1530_ == 0)
{
if (!lean_is_scalar(v___y_1529_))
{
lean_dec_ref(v_a_1516_);
struct lean_results_1 _res = {v___y_1529_, v___y_1530_};
return _res;
}
else
{
return l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3(v_numIndices_1515_, v_a_1516_, v_root_1526_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_);
}
}
else
{
lean_dec_ref(v_a_1516_);
struct lean_results_1 _res = {v___y_1529_, v___y_1530_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1___boxed(lean_object* v_numIndices_1533_, lean_object* v_a_1534_, lean_object* v_t_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_){
_start:
{
lean_object* v_res_1544_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1(v_numIndices_1533_, v_a_1534_, v_t_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_);
v_res_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1544_, 0, _res.v0);
}
lean_dec(v___y_1542_);
lean_dec_ref(v___y_1541_);
lean_dec(v___y_1540_);
lean_dec_ref(v___y_1539_);
lean_dec(v___y_1538_);
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1536_);
lean_dec_ref(v_t_1535_);
lean_dec(v_numIndices_1533_);
return v_res_1544_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1(lean_object* v_numIndices_1545_, lean_object* v_a_1546_, lean_object* v_lctx_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_){
_start:
{
lean_object* v_decls_1556_; 
v_decls_1556_ = lean_ctor_get(v_lctx_1547_, 1);
return l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1(v_numIndices_1545_, v_a_1546_, v_decls_1556_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_);
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1___boxed(lean_object* v_numIndices_1559_, lean_object* v_a_1560_, lean_object* v_lctx_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_){
_start:
{
lean_object* v_res_1570_; 
{
struct lean_results_1 _res = l_Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1(v_numIndices_1559_, v_a_1560_, v_lctx_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_);
v_res_1570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1570_, 0, _res.v0);
}
lean_dec(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1564_);
lean_dec_ref(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec_ref(v_lctx_1561_);
lean_dec(v_numIndices_1559_);
return v_res_1570_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__3(void){
_start:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1576_ = lean_box(0);
v___x_1577_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__2));
v___x_1578_ = l_Lean_mkConst(v___x_1577_, v___x_1576_);
return v___x_1578_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__6(void){
_start:
{
lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1582_ = lean_box(0);
v___x_1583_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__5));
v___x_1584_ = l_Lean_mkConst(v___x_1583_, v___x_1582_);
return v___x_1584_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10(void){
_start:
{
lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; 
v___x_1591_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9));
v___x_1592_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__4));
v___x_1593_ = l_Lean_Name_append(v___x_1592_, v___x_1591_);
return v___x_1593_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__12(void){
_start:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__11));
v___x_1596_ = l_Lean_stringToMessageData(v___x_1595_);
return v___x_1596_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__14(void){
_start:
{
lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1598_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__13));
v___x_1599_ = l_Lean_stringToMessageData(v___x_1598_);
return v___x_1599_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f(lean_object* v_numIndices_1605_, uint8_t v_useDecide_1606_, lean_object* v_prop_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_){
_start:
{
lean_object* v___y_1616_; uint8_t v___y_1617_; lean_object* v___y_1619_; lean_object* v___y_1620_; lean_object* v___y_1621_; lean_object* v___y_1622_; lean_object* v___y_1623_; lean_object* v___y_1624_; lean_object* v___y_1625_; lean_object* v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v___y_1663_; lean_object* v___y_1664_; lean_object* v___y_1665_; lean_object* v___y_1666_; lean_object* v___y_1667_; lean_object* v_toCold_1694_; lean_object* v_options_1695_; uint8_t v_hasTrace_1696_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0___redArg(v_prop_1607_, v_a_1612_);
v___y_1616_ = _res.v0;
v___y_1617_ = _res.v1;
}
v_toCold_1694_ = lean_ctor_get(v_a_1613_, 0);
v_options_1695_ = lean_ctor_get(v_toCold_1694_, 2);
v_hasTrace_1696_ = lean_ctor_get_uint8(v_options_1695_, sizeof(void*)*1);
if (v_hasTrace_1696_ == 0)
{
v___y_1661_ = v_a_1608_;
v___y_1662_ = v_a_1609_;
v___y_1663_ = v_a_1610_;
v___y_1664_ = v_a_1611_;
v___y_1665_ = v_a_1612_;
v___y_1666_ = v_a_1613_;
v___y_1667_ = v_a_1614_;
goto v___jp_1660_;
}
else
{
lean_object* v_inheritedTraceOptions_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; uint8_t v___x_1700_; 
v_inheritedTraceOptions_1697_ = lean_ctor_get(v_toCold_1694_, 11);
v___x_1698_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9));
v___x_1699_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10);
v___x_1700_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1697_, v_options_1695_, v___x_1699_);
if (v___x_1700_ == 0)
{
v___y_1661_ = v_a_1608_;
v___y_1662_ = v_a_1609_;
v___y_1663_ = v_a_1610_;
v___y_1664_ = v_a_1611_;
v___y_1665_ = v_a_1612_;
v___y_1666_ = v_a_1613_;
v___y_1667_ = v_a_1614_;
goto v___jp_1660_;
}
else
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___y_1707_; lean_object* v___x_1714_; lean_object* v___x_1715_; uint8_t v___x_1716_; 
v___x_1701_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__12, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__12_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__12);
lean_inc(v___y_1616_);
v___x_1702_ = l_Lean_MessageData_ofExpr(v___y_1616_);
v___x_1703_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1701_);
lean_ctor_set(v___x_1703_, 1, v___x_1702_);
v___x_1704_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__14, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__14_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__14);
v___x_1705_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1705_, 0, v___x_1703_);
lean_ctor_set(v___x_1705_, 1, v___x_1704_);
v___x_1714_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg___closed__1));
v___x_1715_ = lean_unsigned_to_nat(1u);
v___x_1716_ = l_Lean_Expr_isAppOfArity(v___y_1616_, v___x_1714_, v___x_1715_);
if (v___x_1716_ == 0)
{
goto v___jp_1712_;
}
else
{
lean_object* v___x_1717_; uint8_t v___x_1718_; 
v___x_1717_ = l_Lean_Expr_appArg_x21(v___y_1616_);
v___x_1718_ = l_Lean_Expr_isAppOfArity(v___x_1717_, v___x_1714_, v___x_1715_);
if (v___x_1718_ == 0)
{
lean_dec_ref(v___x_1717_);
goto v___jp_1712_;
}
else
{
lean_object* v___x_1719_; lean_object* v___x_1720_; 
v___x_1719_ = l_Lean_Expr_appArg_x21(v___x_1717_);
lean_dec_ref(v___x_1717_);
v___x_1720_ = l_Lean_MessageData_ofExpr(v___x_1719_);
v___y_1707_ = v___x_1720_;
goto v___jp_1706_;
}
}
v___jp_1706_:
{
lean_object* v___x_1708_; lean_object* v___y_1709_; uint8_t v___y_1710_; 
v___x_1708_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1705_);
lean_ctor_set(v___x_1708_, 1, v___y_1707_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2___redArg(v___x_1698_, v___x_1708_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_);
v___y_1709_ = _res.v0;
v___y_1710_ = _res.v1;
}
if (v___y_1710_ == 0)
{
lean_dec(v___y_1709_);
v___y_1661_ = v_a_1608_;
v___y_1662_ = v_a_1609_;
v___y_1663_ = v_a_1610_;
v___y_1664_ = v_a_1611_;
v___y_1665_ = v_a_1612_;
v___y_1666_ = v_a_1613_;
v___y_1667_ = v_a_1614_;
goto v___jp_1660_;
}
else
{
uint8_t v_tag_1711_; 
lean_dec(v___y_1616_);
v_tag_1711_ = 1;
struct lean_results_1 _res = {v___y_1709_, v_tag_1711_};
return _res;
}
}
v___jp_1712_:
{
lean_object* v___x_1713_; 
v___x_1713_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__17));
v___y_1707_ = v___x_1713_;
goto v___jp_1706_;
}
}
}
v___jp_1618_:
{
lean_object* v_lctx_1626_; 
v_lctx_1626_ = lean_ctor_get(v___y_1622_, 2);
return l_Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1(v_numIndices_1605_, v___y_1616_, v_lctx_1626_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_);
}
v___jp_1629_:
{
if (lean_ptr_tag(v___y_1639_) == 0)
{
lean_object* v_a_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1657_; 
v_a_1640_ = lean_ctor_get(v___y_1639_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___y_1639_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1642_ = v___y_1639_;
v_isShared_1643_ = v_isSharedCheck_1657_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_a_1640_);
lean_dec(v___y_1639_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1657_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
lean_object* v___x_1644_; uint8_t v___x_1645_; 
v___x_1644_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__2));
v___x_1645_ = l_Lean_Expr_isConstOf(v_a_1640_, v___x_1644_);
lean_dec(v_a_1640_);
if (v___x_1645_ == 0)
{
lean_del_object(v___x_1642_);
lean_dec_ref(v___y_1637_);
lean_dec_ref(v___y_1632_);
v___y_1619_ = v___y_1631_;
v___y_1620_ = v___y_1638_;
v___y_1621_ = v___y_1636_;
v___y_1622_ = v___y_1630_;
v___y_1623_ = v___y_1635_;
v___y_1624_ = v___y_1633_;
v___y_1625_ = v___y_1634_;
goto v___jp_1618_;
}
else
{
lean_object* v___x_1646_; lean_object* v___y_1647_; uint8_t v___y_1648_; 
lean_dec(v___y_1616_);
v___x_1646_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__3, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__3_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___x_1646_, v___y_1630_, v___y_1635_, v___y_1633_, v___y_1634_);
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
if (v___y_1648_ == 0)
{
lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1653_; 
v___x_1649_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__6, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__6_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__6);
v___x_1650_ = l_Lean_Expr_appArg_x21(v___y_1637_);
lean_dec_ref(v___y_1637_);
v___x_1651_ = l_Lean_mkApp3(v___x_1649_, v___y_1632_, v___x_1650_, v___y_1647_);
if (v_isShared_1643_ == 0)
{
lean_ctor_set_tag(v___x_1642_, 1);
lean_ctor_set(v___x_1642_, 0, v___x_1651_);
v___x_1653_ = v___x_1642_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v___x_1651_);
v___x_1653_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
uint8_t v_tag_1654_; 
v_tag_1654_ = 0;
struct lean_results_1 _res = {v___x_1653_, v_tag_1654_};
return _res;
}
}
else
{
uint8_t v_tag_1656_; 
lean_del_object(v___x_1642_);
lean_dec_ref(v___y_1637_);
lean_dec_ref(v___y_1632_);
v_tag_1656_ = 1;
struct lean_results_1 _res = {v___y_1647_, v_tag_1656_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1658_; uint8_t v_tag_1659_; 
lean_dec_ref(v___y_1637_);
lean_dec_ref(v___y_1632_);
lean_dec(v___y_1616_);
v_a_1658_ = lean_ctor_get(v___y_1639_, 0);
lean_inc(v_a_1658_);
lean_dec_ref_known(v___y_1639_, 1);
v_tag_1659_ = 1;
struct lean_results_1 _res = {v_a_1658_, v_tag_1659_};
return _res;
}
}
v___jp_1660_:
{
if (v_useDecide_1606_ == 0)
{
v___y_1619_ = v___y_1661_;
v___y_1620_ = v___y_1662_;
v___y_1621_ = v___y_1663_;
v___y_1622_ = v___y_1664_;
v___y_1623_ = v___y_1665_;
v___y_1624_ = v___y_1666_;
v___y_1625_ = v___y_1667_;
goto v___jp_1618_;
}
else
{
lean_object* v___y_1668_; uint8_t v___y_1669_; uint8_t v___x_1670_; 
lean_inc(v___y_1616_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__0___redArg(v___y_1616_, v___y_1665_);
v___y_1668_ = _res.v0;
v___y_1669_ = _res.v1;
}
v___x_1670_ = l_Lean_Expr_hasFVar(v___y_1668_);
if (v___x_1670_ == 0)
{
uint8_t v___x_1671_; 
v___x_1671_ = l_Lean_Expr_hasMVar(v___y_1668_);
if (v___x_1671_ == 0)
{
lean_object* v___y_1672_; uint8_t v___y_1673_; 
lean_inc(v___y_1668_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecide(v___y_1668_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_);
v___y_1672_ = _res.v0;
v___y_1673_ = _res.v1;
}
if (v___y_1673_ == 0)
{
lean_object* v___x_1674_; uint8_t v_transparency_1675_; uint8_t v___x_1676_; uint8_t v___x_1677_; 
v___x_1674_ = l_Lean_Meta_Context_config(v___y_1664_);
v_transparency_1675_ = lean_ctor_get_uint8(v___x_1674_, 9);
lean_dec_ref(v___x_1674_);
v___x_1676_ = 1;
v___x_1677_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1675_, v___x_1676_);
if (v___x_1677_ == 0)
{
lean_object* v_keyedConfig_1678_; uint8_t v_trackZetaDelta_1679_; lean_object* v_zetaDeltaSet_1680_; lean_object* v_lctx_1681_; lean_object* v_localInstances_1682_; lean_object* v_defEqCtx_x3f_1683_; lean_object* v_synthPendingDepth_1684_; lean_object* v_customCanUnfoldPredicate_x3f_1685_; uint8_t v_univApprox_1686_; uint8_t v_inTypeClassResolution_1687_; uint8_t v_cacheInferType_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; 
v_keyedConfig_1678_ = lean_ctor_get(v___y_1664_, 0);
v_trackZetaDelta_1679_ = lean_ctor_get_uint8(v___y_1664_, sizeof(void*)*7);
v_zetaDeltaSet_1680_ = lean_ctor_get(v___y_1664_, 1);
v_lctx_1681_ = lean_ctor_get(v___y_1664_, 2);
v_localInstances_1682_ = lean_ctor_get(v___y_1664_, 3);
v_defEqCtx_x3f_1683_ = lean_ctor_get(v___y_1664_, 4);
v_synthPendingDepth_1684_ = lean_ctor_get(v___y_1664_, 5);
v_customCanUnfoldPredicate_x3f_1685_ = lean_ctor_get(v___y_1664_, 6);
v_univApprox_1686_ = lean_ctor_get_uint8(v___y_1664_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1687_ = lean_ctor_get_uint8(v___y_1664_, sizeof(void*)*7 + 2);
v_cacheInferType_1688_ = lean_ctor_get_uint8(v___y_1664_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1678_);
v___x_1689_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1676_, v_keyedConfig_1678_);
lean_inc(v_customCanUnfoldPredicate_x3f_1685_);
lean_inc(v_synthPendingDepth_1684_);
lean_inc(v_defEqCtx_x3f_1683_);
lean_inc_ref(v_localInstances_1682_);
lean_inc_ref(v_lctx_1681_);
lean_inc(v_zetaDeltaSet_1680_);
v___x_1690_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1690_, 0, v___x_1689_);
lean_ctor_set(v___x_1690_, 1, v_zetaDeltaSet_1680_);
lean_ctor_set(v___x_1690_, 2, v_lctx_1681_);
lean_ctor_set(v___x_1690_, 3, v_localInstances_1682_);
lean_ctor_set(v___x_1690_, 4, v_defEqCtx_x3f_1683_);
lean_ctor_set(v___x_1690_, 5, v_synthPendingDepth_1684_);
lean_ctor_set(v___x_1690_, 6, v_customCanUnfoldPredicate_x3f_1685_);
lean_ctor_set_uint8(v___x_1690_, sizeof(void*)*7, v_trackZetaDelta_1679_);
lean_ctor_set_uint8(v___x_1690_, sizeof(void*)*7 + 1, v_univApprox_1686_);
lean_ctor_set_uint8(v___x_1690_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1687_);
lean_ctor_set_uint8(v___x_1690_, sizeof(void*)*7 + 3, v_cacheInferType_1688_);
lean_inc(v___y_1672_);
v___x_1691_ = lean_whnf(v___y_1672_, v___x_1690_, v___y_1665_, v___y_1666_, v___y_1667_);
lean_dec_ref_known(v___x_1690_, 7);
v___y_1630_ = v___y_1664_;
v___y_1631_ = v___y_1661_;
v___y_1632_ = v___y_1668_;
v___y_1633_ = v___y_1666_;
v___y_1634_ = v___y_1667_;
v___y_1635_ = v___y_1665_;
v___y_1636_ = v___y_1663_;
v___y_1637_ = v___y_1672_;
v___y_1638_ = v___y_1662_;
v___y_1639_ = v___x_1691_;
goto v___jp_1629_;
}
else
{
lean_object* v___x_1692_; 
lean_inc(v___y_1672_);
v___x_1692_ = lean_whnf(v___y_1672_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_);
v___y_1630_ = v___y_1664_;
v___y_1631_ = v___y_1661_;
v___y_1632_ = v___y_1668_;
v___y_1633_ = v___y_1666_;
v___y_1634_ = v___y_1667_;
v___y_1635_ = v___y_1665_;
v___y_1636_ = v___y_1663_;
v___y_1637_ = v___y_1672_;
v___y_1638_ = v___y_1662_;
v___y_1639_ = v___x_1692_;
goto v___jp_1629_;
}
}
else
{
uint8_t v_tag_1693_; 
lean_dec(v___y_1668_);
lean_dec(v___y_1616_);
v_tag_1693_ = 1;
struct lean_results_1 _res = {v___y_1672_, v_tag_1693_};
return _res;
}
}
else
{
lean_dec(v___y_1668_);
v___y_1619_ = v___y_1661_;
v___y_1620_ = v___y_1662_;
v___y_1621_ = v___y_1663_;
v___y_1622_ = v___y_1664_;
v___y_1623_ = v___y_1665_;
v___y_1624_ = v___y_1666_;
v___y_1625_ = v___y_1667_;
goto v___jp_1618_;
}
}
else
{
lean_dec(v___y_1668_);
v___y_1619_ = v___y_1661_;
v___y_1620_ = v___y_1662_;
v___y_1621_ = v___y_1663_;
v___y_1622_ = v___y_1664_;
v___y_1623_ = v___y_1665_;
v___y_1624_ = v___y_1666_;
v___y_1625_ = v___y_1667_;
goto v___jp_1618_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___boxed(lean_object* v_numIndices_1721_, lean_object* v_useDecide_1722_, lean_object* v_prop_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_, lean_object* v_a_1731_){
_start:
{
uint8_t v_useDecide_boxed_1732_; lean_object* v_res_1733_; 
v_useDecide_boxed_1732_ = lean_unbox(v_useDecide_1722_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f(v_numIndices_1721_, v_useDecide_boxed_1732_, v_prop_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
v_res_1733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1733_, 0, _res.v0);
}
lean_dec(v_a_1730_);
lean_dec_ref(v_a_1729_);
lean_dec(v_a_1728_);
lean_dec_ref(v_a_1727_);
lean_dec(v_a_1726_);
lean_dec_ref(v_a_1725_);
lean_dec(v_a_1724_);
lean_dec(v_numIndices_1721_);
return v_res_1733_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2(lean_object* v_cls_1734_, lean_object* v_msg_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2___redArg(v_cls_1734_, v_msg_1735_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2___boxed(lean_object* v_cls_1746_, lean_object* v_msg_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_){
_start:
{
lean_object* v_res_1756_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__2(v_cls_1746_, v_msg_1747_, v___y_1748_, v___y_1749_, v___y_1750_, v___y_1751_, v___y_1752_, v___y_1753_, v___y_1754_);
v_res_1756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1756_, 0, _res.v0);
}
lean_dec(v___y_1754_);
lean_dec_ref(v___y_1753_);
lean_dec(v___y_1752_);
lean_dec_ref(v___y_1751_);
lean_dec(v___y_1750_);
lean_dec_ref(v___y_1749_);
lean_dec(v___y_1748_);
return v_res_1756_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2(lean_object* v_numIndices_1757_, lean_object* v_a_1758_, lean_object* v_as_1759_, lean_object* v_i_1760_, lean_object* v_a_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___redArg(v_numIndices_1757_, v_a_1758_, v_as_1759_, v_i_1760_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2___boxed(lean_object* v_numIndices_1772_, lean_object* v_a_1773_, lean_object* v_as_1774_, lean_object* v_i_1775_, lean_object* v_a_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_){
_start:
{
lean_object* v_res_1785_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__2(v_numIndices_1772_, v_a_1773_, v_as_1774_, v_i_1775_, v_a_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_);
v_res_1785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1785_, 0, _res.v0);
}
lean_dec(v___y_1783_);
lean_dec_ref(v___y_1782_);
lean_dec(v___y_1781_);
lean_dec_ref(v___y_1780_);
lean_dec(v___y_1779_);
lean_dec_ref(v___y_1778_);
lean_dec(v___y_1777_);
lean_dec_ref(v_as_1774_);
lean_dec(v_numIndices_1772_);
return v_res_1785_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5(lean_object* v_numIndices_1786_, lean_object* v_a_1787_, lean_object* v_as_1788_, lean_object* v_i_1789_, lean_object* v_a_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5___redArg(v_numIndices_1786_, v_a_1787_, v_as_1788_, v_i_1789_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5___boxed(lean_object* v_numIndices_1801_, lean_object* v_a_1802_, lean_object* v_as_1803_, lean_object* v_i_1804_, lean_object* v_a_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_){
_start:
{
lean_object* v_res_1814_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f_spec__1_spec__1_spec__3_spec__5(v_numIndices_1801_, v_a_1802_, v_as_1803_, v_i_1804_, v_a_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_);
v_res_1814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1814_, 0, _res.v0);
}
lean_dec(v___y_1812_);
lean_dec_ref(v___y_1811_);
lean_dec(v___y_1810_);
lean_dec_ref(v___y_1809_);
lean_dec(v___y_1808_);
lean_dec_ref(v___y_1807_);
lean_dec(v___y_1806_);
lean_dec_ref(v_as_1803_);
lean_dec(v_numIndices_1801_);
return v_res_1814_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__3(void){
_start:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1820_ = lean_box(0);
v___x_1821_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__2));
v___x_1822_ = l_Lean_mkConst(v___x_1821_, v___x_1820_);
return v___x_1822_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27(lean_object* v_numIndices_1826_, uint8_t v_useDecideBool_1827_, lean_object* v_e_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_){
_start:
{
lean_object* v___y_1840_; uint8_t v___y_1841_; 
lean_inc_ref(v_e_1828_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1828_, v_a_1833_);
v___y_1840_ = _res.v0;
v___y_1841_ = _res.v1;
}
if (v___y_1841_ == 0)
{
lean_object* v___x_1842_; uint8_t v___x_1843_; 
v___x_1842_ = l_Lean_Expr_cleanupAnnotations(v___y_1840_);
lean_dec(v___y_1840_);
v___x_1843_ = l_Lean_Expr_isApp(v___x_1842_);
if (v___x_1843_ == 0)
{
lean_dec_ref(v___x_1842_);
lean_dec_ref(v_e_1828_);
goto v___jp_1837_;
}
else
{
lean_object* v___x_1844_; uint8_t v___x_1845_; 
v___x_1844_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1842_);
v___x_1845_ = l_Lean_Expr_isApp(v___x_1844_);
if (v___x_1845_ == 0)
{
lean_dec_ref(v___x_1844_);
lean_dec_ref(v___x_1842_);
lean_dec_ref(v_e_1828_);
goto v___jp_1837_;
}
else
{
lean_object* v___x_1846_; uint8_t v___x_1847_; 
v___x_1846_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1844_);
v___x_1847_ = l_Lean_Expr_isApp(v___x_1846_);
if (v___x_1847_ == 0)
{
lean_dec_ref(v___x_1846_);
lean_dec_ref(v___x_1844_);
lean_dec_ref(v___x_1842_);
lean_dec_ref(v_e_1828_);
goto v___jp_1837_;
}
else
{
lean_object* v___x_1848_; uint8_t v___x_1849_; 
v___x_1848_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1846_);
v___x_1849_ = l_Lean_Expr_isApp(v___x_1848_);
if (v___x_1849_ == 0)
{
lean_dec_ref(v___x_1848_);
lean_dec_ref(v___x_1846_);
lean_dec_ref(v___x_1844_);
lean_dec_ref(v___x_1842_);
lean_dec_ref(v_e_1828_);
goto v___jp_1837_;
}
else
{
lean_object* v___x_1850_; uint8_t v___x_1851_; 
v___x_1850_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1848_);
v___x_1851_ = l_Lean_Expr_isApp(v___x_1850_);
if (v___x_1851_ == 0)
{
lean_dec_ref(v___x_1850_);
lean_dec_ref(v___x_1848_);
lean_dec_ref(v___x_1846_);
lean_dec_ref(v___x_1844_);
lean_dec_ref(v___x_1842_);
lean_dec_ref(v_e_1828_);
goto v___jp_1837_;
}
else
{
lean_object* v___x_1852_; lean_object* v___x_1853_; uint8_t v___x_1854_; 
v___x_1852_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1850_);
v___x_1853_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__2));
v___x_1854_ = l_Lean_Expr_isConstOf(v___x_1852_, v___x_1853_);
if (v___x_1854_ == 0)
{
lean_dec_ref(v___x_1852_);
lean_dec_ref(v___x_1850_);
lean_dec_ref(v___x_1848_);
lean_dec_ref(v___x_1846_);
lean_dec_ref(v___x_1844_);
lean_dec_ref(v___x_1842_);
lean_dec_ref(v_e_1828_);
goto v___jp_1837_;
}
else
{
lean_object* v_arg_1855_; lean_object* v_arg_1856_; lean_object* v_arg_1857_; lean_object* v_arg_1858_; lean_object* v_arg_1859_; lean_object* v___x_1860_; lean_object* v___y_1861_; uint8_t v___y_1862_; 
v_arg_1855_ = lean_ctor_get(v___x_1842_, 1);
lean_inc_ref(v_arg_1855_);
lean_dec_ref(v___x_1842_);
v_arg_1856_ = lean_ctor_get(v___x_1844_, 1);
lean_inc_ref(v_arg_1856_);
lean_dec_ref(v___x_1844_);
v_arg_1857_ = lean_ctor_get(v___x_1846_, 1);
lean_inc_ref(v_arg_1857_);
lean_dec_ref(v___x_1846_);
v_arg_1858_ = lean_ctor_get(v___x_1848_, 1);
lean_inc_ref_n(v_arg_1858_, 2);
lean_dec_ref(v___x_1848_);
v_arg_1859_ = lean_ctor_get(v___x_1850_, 1);
lean_inc_ref(v_arg_1859_);
lean_dec_ref(v___x_1850_);
v___x_1860_ = l_Lean_Expr_constLevels_x21(v___x_1852_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f(v_numIndices_1826_, v_useDecideBool_1827_, v_arg_1858_, v_a_1829_, v_a_1830_, v_a_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_);
v___y_1861_ = _res.v0;
v___y_1862_ = _res.v1;
}
if (v___y_1862_ == 0)
{
if (lean_obj_tag(v___y_1861_) == 1)
{
lean_object* v_val_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1876_; 
lean_dec_ref(v___x_1852_);
lean_dec_ref(v_e_1828_);
v_val_1863_ = lean_ctor_get(v___y_1861_, 0);
v_isSharedCheck_1876_ = !lean_is_exclusive(v___y_1861_);
if (v_isSharedCheck_1876_ == 0)
{
v___x_1865_ = v___y_1861_;
v_isShared_1866_ = v_isSharedCheck_1876_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_val_1863_);
lean_dec(v___y_1861_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1876_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1871_; 
v___x_1867_ = ((lean_object*)(l_Lean_Meta_SplitIf_getSimpContext___closed__8));
v___x_1868_ = l_Lean_mkConst(v___x_1867_, v___x_1860_);
lean_inc_ref(v_arg_1856_);
v___x_1869_ = l_Lean_mkApp6(v___x_1868_, v_arg_1858_, v_arg_1857_, v_val_1863_, v_arg_1859_, v_arg_1856_, v_arg_1855_);
if (v_isShared_1866_ == 0)
{
lean_ctor_set(v___x_1865_, 0, v___x_1869_);
v___x_1871_ = v___x_1865_;
goto v_reusejp_1870_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v___x_1869_);
v___x_1871_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1870_;
}
v_reusejp_1870_:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; uint8_t v_tag_1874_; 
v___x_1872_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1872_, 0, v_arg_1856_);
lean_ctor_set(v___x_1872_, 1, v___x_1871_);
lean_ctor_set_uint8(v___x_1872_, sizeof(void*)*2, v___x_1854_);
v___x_1873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1872_);
v_tag_1874_ = 0;
struct lean_results_1 _res = {v___x_1873_, v_tag_1874_};
return _res;
}
}
}
else
{
lean_object* v___x_1877_; lean_object* v___y_1878_; uint8_t v___y_1879_; 
lean_dec(v___y_1861_);
lean_inc_ref(v_arg_1858_);
v___x_1877_ = l_Lean_mkNot(v_arg_1858_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f(v_numIndices_1826_, v_useDecideBool_1827_, v___x_1877_, v_a_1829_, v_a_1830_, v_a_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_);
v___y_1878_ = _res.v0;
v___y_1879_ = _res.v1;
}
if (v___y_1879_ == 0)
{
if (lean_obj_tag(v___y_1878_) == 1)
{
lean_object* v_val_1880_; lean_object* v___x_1882_; uint8_t v_isShared_1883_; uint8_t v_isSharedCheck_1893_; 
lean_dec_ref(v___x_1852_);
lean_dec_ref(v_e_1828_);
v_val_1880_ = lean_ctor_get(v___y_1878_, 0);
v_isSharedCheck_1893_ = !lean_is_exclusive(v___y_1878_);
if (v_isSharedCheck_1893_ == 0)
{
v___x_1882_ = v___y_1878_;
v_isShared_1883_ = v_isSharedCheck_1893_;
goto v_resetjp_1881_;
}
else
{
lean_inc(v_val_1880_);
lean_dec(v___y_1878_);
v___x_1882_ = lean_box(0);
v_isShared_1883_ = v_isSharedCheck_1893_;
goto v_resetjp_1881_;
}
v_resetjp_1881_:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1888_; 
v___x_1884_ = ((lean_object*)(l_Lean_Meta_SplitIf_getSimpContext___closed__10));
v___x_1885_ = l_Lean_mkConst(v___x_1884_, v___x_1860_);
lean_inc_ref(v_arg_1855_);
v___x_1886_ = l_Lean_mkApp6(v___x_1885_, v_arg_1858_, v_arg_1857_, v_val_1880_, v_arg_1859_, v_arg_1856_, v_arg_1855_);
if (v_isShared_1883_ == 0)
{
lean_ctor_set(v___x_1882_, 0, v___x_1886_);
v___x_1888_ = v___x_1882_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v___x_1886_);
v___x_1888_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
lean_object* v___x_1889_; lean_object* v___x_1890_; uint8_t v_tag_1891_; 
v___x_1889_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1889_, 0, v_arg_1855_);
lean_ctor_set(v___x_1889_, 1, v___x_1888_);
lean_ctor_set_uint8(v___x_1889_, sizeof(void*)*2, v___x_1854_);
v___x_1890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1889_);
v_tag_1891_ = 0;
struct lean_results_1 _res = {v___x_1890_, v_tag_1891_};
return _res;
}
}
}
else
{
lean_object* v___x_1894_; 
lean_dec(v___y_1878_);
lean_inc_ref(v_arg_1858_);
v___x_1894_ = lean_simp(v_arg_1858_, v_a_1829_, v_a_1830_, v_a_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_);
if (lean_ptr_tag(v___x_1894_) == 0)
{
lean_object* v_a_1895_; lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_1954_; 
v_a_1895_ = lean_ctor_get(v___x_1894_, 0);
v_isSharedCheck_1954_ = !lean_is_exclusive(v___x_1894_);
if (v_isSharedCheck_1954_ == 0)
{
v___x_1897_ = v___x_1894_;
v_isShared_1898_ = v_isSharedCheck_1954_;
goto v_resetjp_1896_;
}
else
{
lean_inc(v_a_1895_);
lean_dec(v___x_1894_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_1954_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v_expr_1899_; uint8_t v___x_1900_; 
v_expr_1899_ = lean_ctor_get(v_a_1895_, 0);
v___x_1900_ = lean_expr_eqv(v_expr_1899_, v_arg_1858_);
if (v___x_1900_ == 0)
{
lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___y_1904_; uint8_t v___y_1905_; 
v___x_1901_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__3, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__3_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__3);
lean_inc_ref(v_expr_1899_);
v___x_1902_ = l_Lean_Expr_app___override(v___x_1901_, v_expr_1899_);
v___x_1903_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_1902_, v___x_1903_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_);
v___y_1904_ = _res.v0;
v___y_1905_ = _res.v1;
}
if (v___y_1905_ == 0)
{
if (lean_obj_tag(v___y_1904_) == 1)
{
lean_object* v_a_1906_; lean_object* v___x_1908_; uint8_t v_isShared_1909_; uint8_t v_isSharedCheck_1925_; 
lean_inc_ref(v_expr_1899_);
lean_dec_ref(v_e_1828_);
v_a_1906_ = lean_ctor_get(v___y_1904_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___y_1904_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1908_ = v___y_1904_;
v_isShared_1909_ = v_isSharedCheck_1925_;
goto v_resetjp_1907_;
}
else
{
lean_inc(v_a_1906_);
lean_dec(v___y_1904_);
v___x_1908_ = lean_box(0);
v_isShared_1909_ = v_isSharedCheck_1925_;
goto v_resetjp_1907_;
}
v_resetjp_1907_:
{
lean_object* v___y_1910_; uint8_t v___y_1911_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v_a_1895_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_);
v___y_1910_ = _res.v0;
v___y_1911_ = _res.v1;
}
if (v___y_1911_ == 0)
{
lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1917_; 
v___x_1912_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__5));
v___x_1913_ = l_Lean_mkConst(v___x_1912_, v___x_1860_);
lean_inc_ref(v_arg_1855_);
lean_inc_ref(v_arg_1856_);
lean_inc(v_a_1906_);
lean_inc_ref(v_expr_1899_);
lean_inc_ref(v_arg_1859_);
v___x_1914_ = l_Lean_mkApp8(v___x_1913_, v_arg_1859_, v_arg_1858_, v_expr_1899_, v_arg_1857_, v_a_1906_, v_arg_1856_, v_arg_1855_, v___y_1910_);
v___x_1915_ = l_Lean_mkApp5(v___x_1852_, v_arg_1859_, v_expr_1899_, v_a_1906_, v_arg_1856_, v_arg_1855_);
if (v_isShared_1909_ == 0)
{
lean_ctor_set(v___x_1908_, 0, v___x_1914_);
v___x_1917_ = v___x_1908_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1923_; 
v_reuseFailAlloc_1923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1923_, 0, v___x_1914_);
v___x_1917_ = v_reuseFailAlloc_1923_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
lean_object* v___x_1918_; lean_object* v___x_1920_; 
v___x_1918_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1918_, 0, v___x_1915_);
lean_ctor_set(v___x_1918_, 1, v___x_1917_);
lean_ctor_set_uint8(v___x_1918_, sizeof(void*)*2, v___x_1854_);
if (v_isShared_1898_ == 0)
{
lean_ctor_set(v___x_1897_, 0, v___x_1918_);
v___x_1920_ = v___x_1897_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v___x_1918_);
v___x_1920_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
uint8_t v_tag_1921_; 
v_tag_1921_ = 0;
struct lean_results_1 _res = {v___x_1920_, v_tag_1921_};
return _res;
}
}
}
else
{
uint8_t v_tag_1924_; 
lean_del_object(v___x_1908_);
lean_dec(v_a_1906_);
lean_dec_ref(v_expr_1899_);
lean_del_object(v___x_1897_);
lean_dec(v___x_1860_);
lean_dec_ref(v_arg_1859_);
lean_dec_ref(v_arg_1858_);
lean_dec_ref(v_arg_1857_);
lean_dec_ref(v_arg_1856_);
lean_dec_ref(v_arg_1855_);
lean_dec_ref(v___x_1852_);
v_tag_1924_ = 1;
struct lean_results_1 _res = {v___y_1910_, v_tag_1924_};
return _res;
}
}
}
else
{
lean_object* v___x_1927_; uint8_t v_isShared_1928_; uint8_t v_isSharedCheck_1936_; 
lean_dec(v___y_1904_);
lean_dec(v___x_1860_);
lean_dec_ref(v_arg_1859_);
lean_dec_ref(v_arg_1858_);
lean_dec_ref(v_arg_1857_);
lean_dec_ref(v_arg_1856_);
lean_dec_ref(v_arg_1855_);
lean_dec_ref(v___x_1852_);
v_isSharedCheck_1936_ = !lean_is_exclusive(v_a_1895_);
if (v_isSharedCheck_1936_ == 0)
{
lean_object* v_unused_1937_; lean_object* v_unused_1938_; 
v_unused_1937_ = lean_ctor_get(v_a_1895_, 1);
lean_dec(v_unused_1937_);
v_unused_1938_ = lean_ctor_get(v_a_1895_, 0);
lean_dec(v_unused_1938_);
v___x_1927_ = v_a_1895_;
v_isShared_1928_ = v_isSharedCheck_1936_;
goto v_resetjp_1926_;
}
else
{
lean_dec(v_a_1895_);
v___x_1927_ = lean_box(0);
v_isShared_1928_ = v_isSharedCheck_1936_;
goto v_resetjp_1926_;
}
v_resetjp_1926_:
{
lean_object* v___x_1930_; 
if (v_isShared_1928_ == 0)
{
lean_ctor_set(v___x_1927_, 1, v___x_1903_);
lean_ctor_set(v___x_1927_, 0, v_e_1828_);
v___x_1930_ = v___x_1927_;
goto v_reusejp_1929_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v_e_1828_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v___x_1903_);
v___x_1930_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1929_;
}
v_reusejp_1929_:
{
lean_object* v___x_1932_; 
lean_ctor_set_uint8(v___x_1930_, sizeof(void*)*2, v___x_1854_);
if (v_isShared_1898_ == 0)
{
lean_ctor_set(v___x_1897_, 0, v___x_1930_);
v___x_1932_ = v___x_1897_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v___x_1930_);
v___x_1932_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
uint8_t v_tag_1933_; 
v_tag_1933_ = 0;
struct lean_results_1 _res = {v___x_1932_, v_tag_1933_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1939_; 
lean_del_object(v___x_1897_);
lean_dec(v_a_1895_);
lean_dec(v___x_1860_);
lean_dec_ref(v_arg_1859_);
lean_dec_ref(v_arg_1858_);
lean_dec_ref(v_arg_1857_);
lean_dec_ref(v_arg_1856_);
lean_dec_ref(v_arg_1855_);
lean_dec_ref(v___x_1852_);
lean_dec_ref(v_e_1828_);
v_tag_1939_ = 1;
struct lean_results_1 _res = {v___y_1904_, v_tag_1939_};
return _res;
}
}
else
{
lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1951_; 
lean_dec(v___x_1860_);
lean_dec_ref(v_arg_1859_);
lean_dec_ref(v_arg_1858_);
lean_dec_ref(v_arg_1857_);
lean_dec_ref(v_arg_1856_);
lean_dec_ref(v_arg_1855_);
lean_dec_ref(v___x_1852_);
v_isSharedCheck_1951_ = !lean_is_exclusive(v_a_1895_);
if (v_isSharedCheck_1951_ == 0)
{
lean_object* v_unused_1952_; lean_object* v_unused_1953_; 
v_unused_1952_ = lean_ctor_get(v_a_1895_, 1);
lean_dec(v_unused_1952_);
v_unused_1953_ = lean_ctor_get(v_a_1895_, 0);
lean_dec(v_unused_1953_);
v___x_1941_ = v_a_1895_;
v_isShared_1942_ = v_isSharedCheck_1951_;
goto v_resetjp_1940_;
}
else
{
lean_dec(v_a_1895_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1951_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v___x_1943_; lean_object* v___x_1945_; 
v___x_1943_ = lean_box(0);
if (v_isShared_1942_ == 0)
{
lean_ctor_set(v___x_1941_, 1, v___x_1943_);
lean_ctor_set(v___x_1941_, 0, v_e_1828_);
v___x_1945_ = v___x_1941_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v_e_1828_);
lean_ctor_set(v_reuseFailAlloc_1950_, 1, v___x_1943_);
v___x_1945_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
lean_object* v___x_1947_; 
lean_ctor_set_uint8(v___x_1945_, sizeof(void*)*2, v___x_1854_);
if (v_isShared_1898_ == 0)
{
lean_ctor_set(v___x_1897_, 0, v___x_1945_);
v___x_1947_ = v___x_1897_;
goto v_reusejp_1946_;
}
else
{
lean_object* v_reuseFailAlloc_1949_; 
v_reuseFailAlloc_1949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1949_, 0, v___x_1945_);
v___x_1947_ = v_reuseFailAlloc_1949_;
goto v_reusejp_1946_;
}
v_reusejp_1946_:
{
uint8_t v_tag_1948_; 
v_tag_1948_ = 0;
struct lean_results_1 _res = {v___x_1947_, v_tag_1948_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_1955_; uint8_t v_tag_1956_; 
lean_dec(v___x_1860_);
lean_dec_ref(v_arg_1859_);
lean_dec_ref(v_arg_1858_);
lean_dec_ref(v_arg_1857_);
lean_dec_ref(v_arg_1856_);
lean_dec_ref(v_arg_1855_);
lean_dec_ref(v___x_1852_);
lean_dec_ref(v_e_1828_);
v_a_1955_ = lean_ctor_get(v___x_1894_, 0);
lean_inc(v_a_1955_);
lean_dec_ref_known(v___x_1894_, 1);
v_tag_1956_ = 1;
struct lean_results_1 _res = {v_a_1955_, v_tag_1956_};
return _res;
}
}
}
else
{
uint8_t v_tag_1957_; 
lean_dec(v___x_1860_);
lean_dec_ref(v_arg_1859_);
lean_dec_ref(v_arg_1858_);
lean_dec_ref(v_arg_1857_);
lean_dec_ref(v_arg_1856_);
lean_dec_ref(v_arg_1855_);
lean_dec_ref(v___x_1852_);
lean_dec_ref(v_e_1828_);
v_tag_1957_ = 1;
struct lean_results_1 _res = {v___y_1878_, v_tag_1957_};
return _res;
}
}
}
else
{
uint8_t v_tag_1958_; 
lean_dec(v___x_1860_);
lean_dec_ref(v_arg_1859_);
lean_dec_ref(v_arg_1858_);
lean_dec_ref(v_arg_1857_);
lean_dec_ref(v_arg_1856_);
lean_dec_ref(v_arg_1855_);
lean_dec_ref(v___x_1852_);
lean_dec_ref(v_e_1828_);
v_tag_1958_ = 1;
struct lean_results_1 _res = {v___y_1861_, v_tag_1958_};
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
uint8_t v_tag_1959_; 
lean_dec_ref(v_e_1828_);
v_tag_1959_ = 1;
struct lean_results_1 _res = {v___y_1840_, v_tag_1959_};
return _res;
}
v___jp_1837_:
{
lean_object* v___x_1838_; uint8_t v_tag_1839_; 
v___x_1838_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__0));
v_tag_1839_ = 0;
struct lean_results_1 _res = {v___x_1838_, v_tag_1839_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___boxed(lean_object* v_numIndices_1960_, lean_object* v_useDecideBool_1961_, lean_object* v_e_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_){
_start:
{
uint8_t v_useDecideBool_boxed_1971_; lean_object* v_res_1972_; 
v_useDecideBool_boxed_1971_ = lean_unbox(v_useDecideBool_1961_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27(v_numIndices_1960_, v_useDecideBool_boxed_1971_, v_e_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_, v_a_1969_);
v_res_1972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1972_, 0, _res.v0);
}
lean_dec(v_a_1969_);
lean_dec_ref(v_a_1968_);
lean_dec(v_a_1967_);
lean_dec_ref(v_a_1966_);
lean_dec(v_a_1965_);
lean_dec_ref(v_a_1964_);
lean_dec(v_a_1963_);
lean_dec(v_numIndices_1960_);
return v_res_1972_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg(lean_object* v_e_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_){
_start:
{
if (lean_ptr_tag(v_e_1976_) == 6)
{
lean_object* v_binderName_1980_; uint8_t v_tag_1981_; 
v_binderName_1980_ = lean_ctor_get(v_e_1976_, 0);
v_tag_1981_ = 0;
lean_inc(v_binderName_1980_);
struct lean_results_1 _res = {v_binderName_1980_, v_tag_1981_};
return _res;
}
else
{
lean_object* v___x_1982_; 
v___x_1982_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg___closed__1));
return l_Lean_Core_mkFreshUserName(v___x_1982_, v_a_1977_, v_a_1978_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg___boxed(lean_object* v_e_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_){
_start:
{
lean_object* v_res_1989_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg(v_e_1985_, v_a_1986_, v_a_1987_);
v_res_1989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1989_, 0, _res.v0);
}
lean_dec(v_a_1987_);
lean_dec_ref(v_a_1986_);
lean_dec_ref(v_e_1985_);
return v_res_1989_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName(lean_object* v_e_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_){
_start:
{
return l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg(v_e_1990_, v_a_1993_, v_a_1994_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___boxed(lean_object* v_e_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_){
_start:
{
lean_object* v_res_2004_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName(v_e_1998_, v_a_1999_, v_a_2000_, v_a_2001_, v_a_2002_);
v_res_2004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2004_, 0, _res.v0);
}
lean_dec(v_a_2002_);
lean_dec_ref(v_a_2001_);
lean_dec(v_a_2000_);
lean_dec_ref(v_a_1999_);
lean_dec_ref(v_e_1998_);
return v_res_2004_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__3(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; 
v___x_2010_ = lean_box(0);
v___x_2011_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__2));
v___x_2012_ = l_Lean_mkConst(v___x_2011_, v___x_2010_);
return v___x_2012_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__4(void){
_start:
{
lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2013_ = lean_unsigned_to_nat(0u);
v___x_2014_ = l_Lean_mkBVar(v___x_2013_);
return v___x_2014_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__7(void){
_start:
{
lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; 
v___x_2019_ = lean_box(0);
v___x_2020_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__6));
v___x_2021_ = l_Lean_mkConst(v___x_2020_, v___x_2019_);
return v___x_2021_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27(lean_object* v_numIndices_2025_, uint8_t v_useDecideBool_2026_, lean_object* v_e_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_){
_start:
{
lean_object* v___y_2039_; uint8_t v___y_2040_; 
lean_inc_ref(v_e_2027_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2027_, v_a_2032_);
v___y_2039_ = _res.v0;
v___y_2040_ = _res.v1;
}
if (v___y_2040_ == 0)
{
lean_object* v___x_2041_; uint8_t v___x_2042_; 
v___x_2041_ = l_Lean_Expr_cleanupAnnotations(v___y_2039_);
lean_dec(v___y_2039_);
v___x_2042_ = l_Lean_Expr_isApp(v___x_2041_);
if (v___x_2042_ == 0)
{
lean_dec_ref(v___x_2041_);
lean_dec_ref(v_e_2027_);
goto v___jp_2036_;
}
else
{
lean_object* v___x_2043_; uint8_t v___x_2044_; 
v___x_2043_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2041_);
v___x_2044_ = l_Lean_Expr_isApp(v___x_2043_);
if (v___x_2044_ == 0)
{
lean_dec_ref(v___x_2043_);
lean_dec_ref(v___x_2041_);
lean_dec_ref(v_e_2027_);
goto v___jp_2036_;
}
else
{
lean_object* v___x_2045_; uint8_t v___x_2046_; 
v___x_2045_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2043_);
v___x_2046_ = l_Lean_Expr_isApp(v___x_2045_);
if (v___x_2046_ == 0)
{
lean_dec_ref(v___x_2045_);
lean_dec_ref(v___x_2043_);
lean_dec_ref(v___x_2041_);
lean_dec_ref(v_e_2027_);
goto v___jp_2036_;
}
else
{
lean_object* v___x_2047_; uint8_t v___x_2048_; 
v___x_2047_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2045_);
v___x_2048_ = l_Lean_Expr_isApp(v___x_2047_);
if (v___x_2048_ == 0)
{
lean_dec_ref(v___x_2047_);
lean_dec_ref(v___x_2045_);
lean_dec_ref(v___x_2043_);
lean_dec_ref(v___x_2041_);
lean_dec_ref(v_e_2027_);
goto v___jp_2036_;
}
else
{
lean_object* v___x_2049_; uint8_t v___x_2050_; 
v___x_2049_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2047_);
v___x_2050_ = l_Lean_Expr_isApp(v___x_2049_);
if (v___x_2050_ == 0)
{
lean_dec_ref(v___x_2049_);
lean_dec_ref(v___x_2047_);
lean_dec_ref(v___x_2045_);
lean_dec_ref(v___x_2043_);
lean_dec_ref(v___x_2041_);
lean_dec_ref(v_e_2027_);
goto v___jp_2036_;
}
else
{
lean_object* v___x_2051_; lean_object* v___x_2052_; uint8_t v___x_2053_; 
v___x_2051_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2049_);
v___x_2052_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_FindSplitImpl_isCandidate_x3f___closed__4));
v___x_2053_ = l_Lean_Expr_isConstOf(v___x_2051_, v___x_2052_);
if (v___x_2053_ == 0)
{
lean_dec_ref(v___x_2051_);
lean_dec_ref(v___x_2049_);
lean_dec_ref(v___x_2047_);
lean_dec_ref(v___x_2045_);
lean_dec_ref(v___x_2043_);
lean_dec_ref(v___x_2041_);
lean_dec_ref(v_e_2027_);
goto v___jp_2036_;
}
else
{
lean_object* v_arg_2054_; lean_object* v_arg_2055_; lean_object* v_arg_2056_; lean_object* v_arg_2057_; lean_object* v_arg_2058_; lean_object* v___x_2059_; lean_object* v___y_2060_; uint8_t v___y_2061_; 
v_arg_2054_ = lean_ctor_get(v___x_2041_, 1);
lean_inc_ref(v_arg_2054_);
lean_dec_ref(v___x_2041_);
v_arg_2055_ = lean_ctor_get(v___x_2043_, 1);
lean_inc_ref(v_arg_2055_);
lean_dec_ref(v___x_2043_);
v_arg_2056_ = lean_ctor_get(v___x_2045_, 1);
lean_inc_ref(v_arg_2056_);
lean_dec_ref(v___x_2045_);
v_arg_2057_ = lean_ctor_get(v___x_2047_, 1);
lean_inc_ref_n(v_arg_2057_, 2);
lean_dec_ref(v___x_2047_);
v_arg_2058_ = lean_ctor_get(v___x_2049_, 1);
lean_inc_ref(v_arg_2058_);
lean_dec_ref(v___x_2049_);
v___x_2059_ = l_Lean_Expr_constLevels_x21(v___x_2051_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f(v_numIndices_2025_, v_useDecideBool_2026_, v_arg_2057_, v_a_2028_, v_a_2029_, v_a_2030_, v_a_2031_, v_a_2032_, v_a_2033_, v_a_2034_);
v___y_2060_ = _res.v0;
v___y_2061_ = _res.v1;
}
if (v___y_2061_ == 0)
{
if (lean_obj_tag(v___y_2060_) == 1)
{
lean_object* v_val_2062_; lean_object* v___x_2064_; uint8_t v_isShared_2065_; uint8_t v_isSharedCheck_2077_; 
lean_dec_ref(v___x_2051_);
lean_dec_ref(v_e_2027_);
v_val_2062_ = lean_ctor_get(v___y_2060_, 0);
v_isSharedCheck_2077_ = !lean_is_exclusive(v___y_2060_);
if (v_isSharedCheck_2077_ == 0)
{
v___x_2064_ = v___y_2060_;
v_isShared_2065_ = v_isSharedCheck_2077_;
goto v_resetjp_2063_;
}
else
{
lean_inc(v_val_2062_);
lean_dec(v___y_2060_);
v___x_2064_ = lean_box(0);
v_isShared_2065_ = v_isSharedCheck_2077_;
goto v_resetjp_2063_;
}
v_resetjp_2063_:
{
lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2072_; 
lean_inc(v_val_2062_);
lean_inc_ref(v_arg_2055_);
v___x_2066_ = l_Lean_Expr_app___override(v_arg_2055_, v_val_2062_);
v___x_2067_ = l_Lean_Expr_headBeta(v___x_2066_);
lean_dec_ref(v___x_2066_);
v___x_2068_ = ((lean_object*)(l_Lean_Meta_SplitIf_getSimpContext___closed__12));
v___x_2069_ = l_Lean_mkConst(v___x_2068_, v___x_2059_);
v___x_2070_ = l_Lean_mkApp6(v___x_2069_, v_arg_2057_, v_arg_2056_, v_val_2062_, v_arg_2058_, v_arg_2055_, v_arg_2054_);
if (v_isShared_2065_ == 0)
{
lean_ctor_set(v___x_2064_, 0, v___x_2070_);
v___x_2072_ = v___x_2064_;
goto v_reusejp_2071_;
}
else
{
lean_object* v_reuseFailAlloc_2076_; 
v_reuseFailAlloc_2076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2076_, 0, v___x_2070_);
v___x_2072_ = v_reuseFailAlloc_2076_;
goto v_reusejp_2071_;
}
v_reusejp_2071_:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; uint8_t v_tag_2075_; 
v___x_2073_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2073_, 0, v___x_2067_);
lean_ctor_set(v___x_2073_, 1, v___x_2072_);
lean_ctor_set_uint8(v___x_2073_, sizeof(void*)*2, v___x_2053_);
v___x_2074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2074_, 0, v___x_2073_);
v_tag_2075_ = 0;
struct lean_results_1 _res = {v___x_2074_, v_tag_2075_};
return _res;
}
}
}
else
{
lean_object* v___x_2078_; lean_object* v___y_2079_; uint8_t v___y_2080_; 
lean_dec(v___y_2060_);
lean_inc_ref(v_arg_2057_);
v___x_2078_ = l_Lean_mkNot(v_arg_2057_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f(v_numIndices_2025_, v_useDecideBool_2026_, v___x_2078_, v_a_2028_, v_a_2029_, v_a_2030_, v_a_2031_, v_a_2032_, v_a_2033_, v_a_2034_);
v___y_2079_ = _res.v0;
v___y_2080_ = _res.v1;
}
if (v___y_2080_ == 0)
{
if (lean_obj_tag(v___y_2079_) == 1)
{
lean_object* v_val_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2096_; 
lean_dec_ref(v___x_2051_);
lean_dec_ref(v_e_2027_);
v_val_2081_ = lean_ctor_get(v___y_2079_, 0);
v_isSharedCheck_2096_ = !lean_is_exclusive(v___y_2079_);
if (v_isSharedCheck_2096_ == 0)
{
v___x_2083_ = v___y_2079_;
v_isShared_2084_ = v_isSharedCheck_2096_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_val_2081_);
lean_dec(v___y_2079_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2096_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2091_; 
lean_inc(v_val_2081_);
lean_inc_ref(v_arg_2054_);
v___x_2085_ = l_Lean_Expr_app___override(v_arg_2054_, v_val_2081_);
v___x_2086_ = l_Lean_Expr_headBeta(v___x_2085_);
lean_dec_ref(v___x_2085_);
v___x_2087_ = ((lean_object*)(l_Lean_Meta_SplitIf_getSimpContext___closed__14));
v___x_2088_ = l_Lean_mkConst(v___x_2087_, v___x_2059_);
v___x_2089_ = l_Lean_mkApp6(v___x_2088_, v_arg_2057_, v_arg_2056_, v_val_2081_, v_arg_2058_, v_arg_2055_, v_arg_2054_);
if (v_isShared_2084_ == 0)
{
lean_ctor_set(v___x_2083_, 0, v___x_2089_);
v___x_2091_ = v___x_2083_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v___x_2089_);
v___x_2091_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
lean_object* v___x_2092_; lean_object* v___x_2093_; uint8_t v_tag_2094_; 
v___x_2092_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2092_, 0, v___x_2086_);
lean_ctor_set(v___x_2092_, 1, v___x_2091_);
lean_ctor_set_uint8(v___x_2092_, sizeof(void*)*2, v___x_2053_);
v___x_2093_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2093_, 0, v___x_2092_);
v_tag_2094_ = 0;
struct lean_results_1 _res = {v___x_2093_, v_tag_2094_};
return _res;
}
}
}
else
{
lean_object* v___x_2097_; 
lean_dec(v___y_2079_);
lean_inc_ref(v_arg_2057_);
v___x_2097_ = lean_simp(v_arg_2057_, v_a_2028_, v_a_2029_, v_a_2030_, v_a_2031_, v_a_2032_, v_a_2033_, v_a_2034_);
if (lean_ptr_tag(v___x_2097_) == 0)
{
lean_object* v_a_2098_; lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2168_; 
v_a_2098_ = lean_ctor_get(v___x_2097_, 0);
v_isSharedCheck_2168_ = !lean_is_exclusive(v___x_2097_);
if (v_isSharedCheck_2168_ == 0)
{
v___x_2100_ = v___x_2097_;
v_isShared_2101_ = v_isSharedCheck_2168_;
goto v_resetjp_2099_;
}
else
{
lean_inc(v_a_2098_);
lean_dec(v___x_2097_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2168_;
goto v_resetjp_2099_;
}
v_resetjp_2099_:
{
lean_object* v_expr_2102_; uint8_t v___x_2103_; 
v_expr_2102_ = lean_ctor_get(v_a_2098_, 0);
v___x_2103_ = lean_expr_eqv(v_expr_2102_, v_arg_2057_);
if (v___x_2103_ == 0)
{
lean_object* v___y_2104_; uint8_t v___y_2105_; 
lean_inc_ref(v_expr_2102_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v_a_2098_, v_a_2031_, v_a_2032_, v_a_2033_, v_a_2034_);
v___y_2104_ = _res.v0;
v___y_2105_ = _res.v1;
}
if (v___y_2105_ == 0)
{
lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___y_2109_; uint8_t v___y_2110_; 
v___x_2106_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__3, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__3_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__3);
lean_inc_ref(v_expr_2102_);
v___x_2107_ = l_Lean_Expr_app___override(v___x_2106_, v_expr_2102_);
v___x_2108_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_2107_, v___x_2108_, v_a_2031_, v_a_2032_, v_a_2033_, v_a_2034_);
v___y_2109_ = _res.v0;
v___y_2110_ = _res.v1;
}
if (v___y_2110_ == 0)
{
if (lean_obj_tag(v___y_2109_) == 1)
{
lean_object* v_a_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2146_; 
lean_dec_ref(v_e_2027_);
v_a_2111_ = lean_ctor_get(v___y_2109_, 0);
v_isSharedCheck_2146_ = !lean_is_exclusive(v___y_2109_);
if (v_isSharedCheck_2146_ == 0)
{
v___x_2113_ = v___y_2109_;
v_isShared_2114_ = v_isSharedCheck_2146_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_a_2111_);
lean_dec(v___y_2109_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2146_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___y_2120_; uint8_t v___y_2121_; 
v___x_2115_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__3, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__3_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__3);
v___x_2116_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__4, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__4_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__4);
lean_inc(v___y_2104_);
lean_inc_ref(v_expr_2102_);
lean_inc_ref(v_arg_2057_);
v___x_2117_ = l_Lean_mkApp4(v___x_2115_, v_arg_2057_, v_expr_2102_, v___y_2104_, v___x_2116_);
lean_inc_ref(v_arg_2055_);
v___x_2118_ = l_Lean_Expr_app___override(v_arg_2055_, v___x_2117_);
v___x_2119_ = l_Lean_Expr_headBeta(v___x_2118_);
lean_dec_ref(v___x_2118_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg(v_arg_2055_, v_a_2033_, v_a_2034_);
v___y_2120_ = _res.v0;
v___y_2121_ = _res.v1;
}
if (v___y_2121_ == 0)
{
uint8_t v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___y_2128_; uint8_t v___y_2129_; 
v___x_2122_ = 0;
lean_inc_ref_n(v_expr_2102_, 2);
v___x_2123_ = l_Lean_mkLambda(v___y_2120_, v___x_2122_, v_expr_2102_, v___x_2119_);
v___x_2124_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__7, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__7_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__7);
lean_inc(v___y_2104_);
lean_inc_ref(v_arg_2057_);
v___x_2125_ = l_Lean_mkApp4(v___x_2124_, v_arg_2057_, v_expr_2102_, v___y_2104_, v___x_2116_);
lean_inc_ref(v_arg_2054_);
v___x_2126_ = l_Lean_Expr_app___override(v_arg_2054_, v___x_2125_);
v___x_2127_ = l_Lean_Expr_headBeta(v___x_2126_);
lean_dec_ref(v___x_2126_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg(v_arg_2054_, v_a_2033_, v_a_2034_);
v___y_2128_ = _res.v0;
v___y_2129_ = _res.v1;
}
if (v___y_2129_ == 0)
{
lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2137_; 
lean_inc_ref_n(v_expr_2102_, 2);
v___x_2130_ = l_Lean_mkNot(v_expr_2102_);
v___x_2131_ = l_Lean_mkLambda(v___y_2128_, v___x_2122_, v___x_2130_, v___x_2127_);
lean_inc(v_a_2111_);
lean_inc_ref(v_arg_2058_);
v___x_2132_ = l_Lean_mkApp5(v___x_2051_, v_arg_2058_, v_expr_2102_, v_a_2111_, v___x_2123_, v___x_2131_);
v___x_2133_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___closed__9));
v___x_2134_ = l_Lean_mkConst(v___x_2133_, v___x_2059_);
v___x_2135_ = l_Lean_mkApp8(v___x_2134_, v_arg_2058_, v_arg_2057_, v_expr_2102_, v_arg_2056_, v_a_2111_, v_arg_2055_, v_arg_2054_, v___y_2104_);
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 0, v___x_2135_);
v___x_2137_ = v___x_2113_;
goto v_reusejp_2136_;
}
else
{
lean_object* v_reuseFailAlloc_2143_; 
v_reuseFailAlloc_2143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2143_, 0, v___x_2135_);
v___x_2137_ = v_reuseFailAlloc_2143_;
goto v_reusejp_2136_;
}
v_reusejp_2136_:
{
lean_object* v___x_2138_; lean_object* v___x_2140_; 
v___x_2138_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2138_, 0, v___x_2132_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
lean_ctor_set_uint8(v___x_2138_, sizeof(void*)*2, v___x_2053_);
if (v_isShared_2101_ == 0)
{
lean_ctor_set(v___x_2100_, 0, v___x_2138_);
v___x_2140_ = v___x_2100_;
goto v_reusejp_2139_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v___x_2138_);
v___x_2140_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2139_;
}
v_reusejp_2139_:
{
uint8_t v_tag_2141_; 
v_tag_2141_ = 0;
struct lean_results_1 _res = {v___x_2140_, v_tag_2141_};
return _res;
}
}
}
else
{
uint8_t v_tag_2144_; 
lean_dec_ref(v___x_2127_);
lean_dec_ref(v___x_2123_);
lean_del_object(v___x_2113_);
lean_dec(v_a_2111_);
lean_dec(v___y_2104_);
lean_dec_ref(v_expr_2102_);
lean_del_object(v___x_2100_);
lean_dec(v___x_2059_);
lean_dec_ref(v_arg_2058_);
lean_dec_ref(v_arg_2057_);
lean_dec_ref(v_arg_2056_);
lean_dec_ref(v_arg_2055_);
lean_dec_ref(v_arg_2054_);
lean_dec_ref(v___x_2051_);
v_tag_2144_ = 1;
struct lean_results_1 _res = {v___y_2128_, v_tag_2144_};
return _res;
}
}
else
{
uint8_t v_tag_2145_; 
lean_dec_ref(v___x_2119_);
lean_del_object(v___x_2113_);
lean_dec(v_a_2111_);
lean_dec(v___y_2104_);
lean_dec_ref(v_expr_2102_);
lean_del_object(v___x_2100_);
lean_dec(v___x_2059_);
lean_dec_ref(v_arg_2058_);
lean_dec_ref(v_arg_2057_);
lean_dec_ref(v_arg_2056_);
lean_dec_ref(v_arg_2055_);
lean_dec_ref(v_arg_2054_);
lean_dec_ref(v___x_2051_);
v_tag_2145_ = 1;
struct lean_results_1 _res = {v___y_2120_, v_tag_2145_};
return _res;
}
}
}
else
{
lean_object* v___x_2147_; lean_object* v___x_2149_; 
lean_dec(v___y_2109_);
lean_dec(v___y_2104_);
lean_dec_ref(v_expr_2102_);
lean_dec(v___x_2059_);
lean_dec_ref(v_arg_2058_);
lean_dec_ref(v_arg_2057_);
lean_dec_ref(v_arg_2056_);
lean_dec_ref(v_arg_2055_);
lean_dec_ref(v_arg_2054_);
lean_dec_ref(v___x_2051_);
v___x_2147_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2147_, 0, v_e_2027_);
lean_ctor_set(v___x_2147_, 1, v___x_2108_);
lean_ctor_set_uint8(v___x_2147_, sizeof(void*)*2, v___x_2053_);
if (v_isShared_2101_ == 0)
{
lean_ctor_set(v___x_2100_, 0, v___x_2147_);
v___x_2149_ = v___x_2100_;
goto v_reusejp_2148_;
}
else
{
lean_object* v_reuseFailAlloc_2151_; 
v_reuseFailAlloc_2151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2151_, 0, v___x_2147_);
v___x_2149_ = v_reuseFailAlloc_2151_;
goto v_reusejp_2148_;
}
v_reusejp_2148_:
{
uint8_t v_tag_2150_; 
v_tag_2150_ = 0;
struct lean_results_1 _res = {v___x_2149_, v_tag_2150_};
return _res;
}
}
}
else
{
uint8_t v_tag_2152_; 
lean_dec(v___y_2104_);
lean_dec_ref(v_expr_2102_);
lean_del_object(v___x_2100_);
lean_dec(v___x_2059_);
lean_dec_ref(v_arg_2058_);
lean_dec_ref(v_arg_2057_);
lean_dec_ref(v_arg_2056_);
lean_dec_ref(v_arg_2055_);
lean_dec_ref(v_arg_2054_);
lean_dec_ref(v___x_2051_);
lean_dec_ref(v_e_2027_);
v_tag_2152_ = 1;
struct lean_results_1 _res = {v___y_2109_, v_tag_2152_};
return _res;
}
}
else
{
uint8_t v_tag_2153_; 
lean_dec_ref(v_expr_2102_);
lean_del_object(v___x_2100_);
lean_dec(v___x_2059_);
lean_dec_ref(v_arg_2058_);
lean_dec_ref(v_arg_2057_);
lean_dec_ref(v_arg_2056_);
lean_dec_ref(v_arg_2055_);
lean_dec_ref(v_arg_2054_);
lean_dec_ref(v___x_2051_);
lean_dec_ref(v_e_2027_);
v_tag_2153_ = 1;
struct lean_results_1 _res = {v___y_2104_, v_tag_2153_};
return _res;
}
}
else
{
lean_object* v___x_2155_; uint8_t v_isShared_2156_; uint8_t v_isSharedCheck_2165_; 
lean_dec(v___x_2059_);
lean_dec_ref(v_arg_2058_);
lean_dec_ref(v_arg_2057_);
lean_dec_ref(v_arg_2056_);
lean_dec_ref(v_arg_2055_);
lean_dec_ref(v_arg_2054_);
lean_dec_ref(v___x_2051_);
v_isSharedCheck_2165_ = !lean_is_exclusive(v_a_2098_);
if (v_isSharedCheck_2165_ == 0)
{
lean_object* v_unused_2166_; lean_object* v_unused_2167_; 
v_unused_2166_ = lean_ctor_get(v_a_2098_, 1);
lean_dec(v_unused_2166_);
v_unused_2167_ = lean_ctor_get(v_a_2098_, 0);
lean_dec(v_unused_2167_);
v___x_2155_ = v_a_2098_;
v_isShared_2156_ = v_isSharedCheck_2165_;
goto v_resetjp_2154_;
}
else
{
lean_dec(v_a_2098_);
v___x_2155_ = lean_box(0);
v_isShared_2156_ = v_isSharedCheck_2165_;
goto v_resetjp_2154_;
}
v_resetjp_2154_:
{
lean_object* v___x_2157_; lean_object* v___x_2159_; 
v___x_2157_ = lean_box(0);
if (v_isShared_2156_ == 0)
{
lean_ctor_set(v___x_2155_, 1, v___x_2157_);
lean_ctor_set(v___x_2155_, 0, v_e_2027_);
v___x_2159_ = v___x_2155_;
goto v_reusejp_2158_;
}
else
{
lean_object* v_reuseFailAlloc_2164_; 
v_reuseFailAlloc_2164_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_2164_, 0, v_e_2027_);
lean_ctor_set(v_reuseFailAlloc_2164_, 1, v___x_2157_);
v___x_2159_ = v_reuseFailAlloc_2164_;
goto v_reusejp_2158_;
}
v_reusejp_2158_:
{
lean_object* v___x_2161_; 
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*2, v___x_2053_);
if (v_isShared_2101_ == 0)
{
lean_ctor_set(v___x_2100_, 0, v___x_2159_);
v___x_2161_ = v___x_2100_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v___x_2159_);
v___x_2161_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
uint8_t v_tag_2162_; 
v_tag_2162_ = 0;
struct lean_results_1 _res = {v___x_2161_, v_tag_2162_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_2169_; uint8_t v_tag_2170_; 
lean_dec(v___x_2059_);
lean_dec_ref(v_arg_2058_);
lean_dec_ref(v_arg_2057_);
lean_dec_ref(v_arg_2056_);
lean_dec_ref(v_arg_2055_);
lean_dec_ref(v_arg_2054_);
lean_dec_ref(v___x_2051_);
lean_dec_ref(v_e_2027_);
v_a_2169_ = lean_ctor_get(v___x_2097_, 0);
lean_inc(v_a_2169_);
lean_dec_ref_known(v___x_2097_, 1);
v_tag_2170_ = 1;
struct lean_results_1 _res = {v_a_2169_, v_tag_2170_};
return _res;
}
}
}
else
{
uint8_t v_tag_2171_; 
lean_dec(v___x_2059_);
lean_dec_ref(v_arg_2058_);
lean_dec_ref(v_arg_2057_);
lean_dec_ref(v_arg_2056_);
lean_dec_ref(v_arg_2055_);
lean_dec_ref(v_arg_2054_);
lean_dec_ref(v___x_2051_);
lean_dec_ref(v_e_2027_);
v_tag_2171_ = 1;
struct lean_results_1 _res = {v___y_2079_, v_tag_2171_};
return _res;
}
}
}
else
{
uint8_t v_tag_2172_; 
lean_dec(v___x_2059_);
lean_dec_ref(v_arg_2058_);
lean_dec_ref(v_arg_2057_);
lean_dec_ref(v_arg_2056_);
lean_dec_ref(v_arg_2055_);
lean_dec_ref(v_arg_2054_);
lean_dec_ref(v___x_2051_);
lean_dec_ref(v_e_2027_);
v_tag_2172_ = 1;
struct lean_results_1 _res = {v___y_2060_, v_tag_2172_};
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
uint8_t v_tag_2173_; 
lean_dec_ref(v_e_2027_);
v_tag_2173_ = 1;
struct lean_results_1 _res = {v___y_2039_, v_tag_2173_};
return _res;
}
v___jp_2036_:
{
lean_object* v___x_2037_; uint8_t v_tag_2038_; 
v___x_2037_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___closed__0));
v_tag_2038_ = 0;
struct lean_results_1 _res = {v___x_2037_, v_tag_2038_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___boxed(lean_object* v_numIndices_2174_, lean_object* v_useDecideBool_2175_, lean_object* v_e_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_){
_start:
{
uint8_t v_useDecideBool_boxed_2185_; lean_object* v_res_2186_; 
v_useDecideBool_boxed_2185_ = lean_unbox(v_useDecideBool_2175_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27(v_numIndices_2174_, v_useDecideBool_boxed_2185_, v_e_2176_, v_a_2177_, v_a_2178_, v_a_2179_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_);
v_res_2186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2186_, 0, _res.v0);
}
lean_dec(v_a_2183_);
lean_dec_ref(v_a_2182_);
lean_dec(v_a_2181_);
lean_dec_ref(v_a_2180_);
lean_dec(v_a_2179_);
lean_dec_ref(v_a_2178_);
lean_dec(v_a_2177_);
lean_dec(v_numIndices_2174_);
return v_res_2186_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__0(void){
_start:
{
lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v_s_2189_; 
v___x_2187_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__1___closed__0);
v___x_2188_ = lean_obj_once(&l_Lean_Meta_SplitIf_getSimpContext___closed__0, &l_Lean_Meta_SplitIf_getSimpContext___closed__0_once, _init_l_Lean_Meta_SplitIf_getSimpContext___closed__0);
v_s_2189_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_s_2189_, 0, v___x_2188_);
lean_ctor_set(v_s_2189_, 1, v___x_2188_);
lean_ctor_set(v_s_2189_, 2, v___x_2187_);
lean_ctor_set(v_s_2189_, 3, v___x_2187_);
return v_s_2189_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg(lean_object* v_numIndices_2253_, uint8_t v_useDecide_2254_){
_start:
{
lean_object* v_s_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; uint8_t v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v_s_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v_s_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; uint8_t v_tag_2273_; 
v_s_2256_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__0, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__0);
v___x_2257_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__2));
v___x_2258_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__15));
v___x_2259_ = 0;
v___x_2260_ = lean_box(v_useDecide_2254_);
lean_inc(v_numIndices_2253_);
v___x_2261_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceIte_x27___boxed), 11, 2);
lean_closure_set(v___x_2261_, 0, v_numIndices_2253_);
lean_closure_set(v___x_2261_, 1, v___x_2260_);
v___x_2262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2261_);
v_s_2263_ = l_Lean_Meta_Simp_Simprocs_addCore(v_s_2256_, v___x_2257_, v___x_2258_, v___x_2259_, v___x_2262_);
v___x_2264_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__17));
v___x_2265_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___closed__19));
v___x_2266_ = lean_box(v_useDecide_2254_);
v___x_2267_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_reduceDIte_x27___boxed), 11, 2);
lean_closure_set(v___x_2267_, 0, v_numIndices_2253_);
lean_closure_set(v___x_2267_, 1, v___x_2266_);
v___x_2268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2268_, 0, v___x_2267_);
v_s_2269_ = l_Lean_Meta_Simp_Simprocs_addCore(v_s_2263_, v___x_2264_, v___x_2265_, v___x_2259_, v___x_2268_);
v___x_2270_ = lean_unsigned_to_nat(1u);
v___x_2271_ = lean_mk_empty_array_with_capacity(v___x_2270_);
v___x_2272_ = lean_array_push(v___x_2271_, v_s_2269_);
v_tag_2273_ = 0;
struct lean_results_1 _res = {v___x_2272_, v_tag_2273_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg___boxed(lean_object* v_numIndices_2274_, lean_object* v_useDecide_2275_, lean_object* v_a_2276_){
_start:
{
uint8_t v_useDecide_boxed_2277_; lean_object* v_res_2278_; 
v_useDecide_boxed_2277_ = lean_unbox(v_useDecide_2275_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg(v_numIndices_2274_, v_useDecide_boxed_2277_);
v_res_2278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2278_, 0, _res.v0);
}
return v_res_2278_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs(lean_object* v_numIndices_2279_, uint8_t v_useDecide_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_){
_start:
{
return l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg(v_numIndices_2279_, v_useDecide_2280_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___boxed(lean_object* v_numIndices_2288_, lean_object* v_useDecide_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_){
_start:
{
uint8_t v_useDecide_boxed_2295_; lean_object* v_res_2296_; 
v_useDecide_boxed_2295_ = lean_unbox(v_useDecide_2289_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs(v_numIndices_2288_, v_useDecide_boxed_2295_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_);
v_res_2296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2296_, 0, _res.v0);
}
lean_dec(v_a_2293_);
lean_dec_ref(v_a_2292_);
lean_dec(v_a_2291_);
lean_dec_ref(v_a_2290_);
return v_res_2296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SplitIf_mkDischarge_x3f___redArg(uint8_t v_useDecide_2297_, lean_object* v_a_2298_){
_start:
{
lean_object* v_lctx_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; uint8_t v_tag_2304_; 
v_lctx_2300_ = lean_ctor_get(v_a_2298_, 2);
v___x_2301_ = lean_local_ctx_num_indices(v_lctx_2300_);
v___x_2302_ = lean_box(v_useDecide_2297_);
v___x_2303_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___boxed), 11, 2);
lean_closure_set(v___x_2303_, 0, v___x_2301_);
lean_closure_set(v___x_2303_, 1, v___x_2302_);
v_tag_2304_ = 0;
struct lean_results_1 _res = {v___x_2303_, v_tag_2304_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitIf_mkDischarge_x3f___redArg___boxed(lean_object* v_useDecide_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_){
_start:
{
uint8_t v_useDecide_boxed_2308_; lean_object* v_res_2309_; 
v_useDecide_boxed_2308_ = lean_unbox(v_useDecide_2305_);
{
struct lean_results_1 _res = l_Lean_Meta_SplitIf_mkDischarge_x3f___redArg(v_useDecide_boxed_2308_, v_a_2306_);
v_res_2309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2309_, 0, _res.v0);
}
lean_dec_ref(v_a_2306_);
return v_res_2309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SplitIf_mkDischarge_x3f(uint8_t v_useDecide_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_){
_start:
{
return l_Lean_Meta_SplitIf_mkDischarge_x3f___redArg(v_useDecide_2310_, v_a_2311_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitIf_mkDischarge_x3f___boxed(lean_object* v_useDecide_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_){
_start:
{
uint8_t v_useDecide_boxed_2324_; lean_object* v_res_2325_; 
v_useDecide_boxed_2324_ = lean_unbox(v_useDecide_2318_);
{
struct lean_results_1 _res = l_Lean_Meta_SplitIf_mkDischarge_x3f(v_useDecide_boxed_2324_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
v_res_2325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2325_, 0, _res.v0);
}
lean_dec(v_a_2322_);
lean_dec_ref(v_a_2321_);
lean_dec(v_a_2320_);
lean_dec_ref(v_a_2319_);
return v_res_2325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___redArg(lean_object* v_mvarId_2326_, lean_object* v_x_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_){
_start:
{
lean_object* v___y_2333_; uint8_t v___y_2334_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2326_, v_x_2327_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_);
v___y_2333_ = _res.v0;
v___y_2334_ = _res.v1;
}
if (v___y_2334_ == 0)
{
uint8_t v_tag_2335_; 
v_tag_2335_ = 0;
struct lean_results_1 _res = {v___y_2333_, v_tag_2335_};
return _res;
}
else
{
uint8_t v_tag_2336_; 
v_tag_2336_ = 1;
struct lean_results_1 _res = {v___y_2333_, v_tag_2336_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___redArg___boxed(lean_object* v_mvarId_2337_, lean_object* v_x_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_){
_start:
{
lean_object* v_res_2344_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___redArg(v_mvarId_2337_, v_x_2338_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_);
v_res_2344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2344_, 0, _res.v0);
}
lean_dec(v___y_2342_);
lean_dec_ref(v___y_2341_);
lean_dec(v___y_2340_);
lean_dec_ref(v___y_2339_);
return v_res_2344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0(lean_object* v_00_u03b1_2345_, lean_object* v_mvarId_2346_, lean_object* v_x_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___redArg(v_mvarId_2346_, v_x_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___boxed(lean_object* v_00_u03b1_2355_, lean_object* v_mvarId_2356_, lean_object* v_x_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_){
_start:
{
lean_object* v_res_2363_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0(v_00_u03b1_2355_, v_mvarId_2356_, v_x_2357_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_);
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
static lean_object* _init_l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___x_2365_ = ((lean_object*)(l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__0));
v___x_2366_ = l_Lean_stringToMessageData(v___x_2365_);
return v___x_2366_;
}
}
static lean_object* _init_l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2368_; lean_object* v___x_2369_; 
v___x_2368_ = ((lean_object*)(l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__2));
v___x_2369_ = l_Lean_stringToMessageData(v___x_2368_);
return v___x_2369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0(lean_object* v_e_2370_, lean_object* v_mvarId_2371_, lean_object* v_hName_x3f_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_){
_start:
{
lean_object* v___y_2381_; uint8_t v___y_2382_; lean_object* v___y_2383_; uint8_t v___y_2384_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_findSplit_x3f_spec__0___redArg(v_e_2370_, v___y_2374_);
v___y_2381_ = _res.v0;
v___y_2382_ = _res.v1;
}
lean_inc(v___y_2381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findIfToSplit_x3f(v___y_2381_, v___y_2373_, v___y_2374_, v___y_2375_, v___y_2376_);
v___y_2383_ = _res.v0;
v___y_2384_ = _res.v1;
}
if (v___y_2384_ == 0)
{
if (lean_obj_tag(v___y_2383_) == 1)
{
lean_object* v_val_2385_; lean_object* v___x_2387_; uint8_t v_isShared_2388_; uint8_t v_isSharedCheck_2434_; 
lean_dec(v___y_2381_);
v_val_2385_ = lean_ctor_get(v___y_2383_, 0);
v_isSharedCheck_2434_ = !lean_is_exclusive(v___y_2383_);
if (v_isSharedCheck_2434_ == 0)
{
v___x_2387_ = v___y_2383_;
v_isShared_2388_ = v_isSharedCheck_2434_;
goto v_resetjp_2386_;
}
else
{
lean_inc(v_val_2385_);
lean_dec(v___y_2383_);
v___x_2387_ = lean_box(0);
v_isShared_2388_ = v_isSharedCheck_2434_;
goto v_resetjp_2386_;
}
v_resetjp_2386_:
{
lean_object* v_fst_2389_; lean_object* v_snd_2390_; lean_object* v___x_2392_; uint8_t v_isShared_2393_; uint8_t v_isSharedCheck_2433_; 
v_fst_2389_ = lean_ctor_get(v_val_2385_, 0);
v_snd_2390_ = lean_ctor_get(v_val_2385_, 1);
v_isSharedCheck_2433_ = !lean_is_exclusive(v_val_2385_);
if (v_isSharedCheck_2433_ == 0)
{
v___x_2392_ = v_val_2385_;
v_isShared_2393_ = v_isSharedCheck_2433_;
goto v_resetjp_2391_;
}
else
{
lean_inc(v_snd_2390_);
lean_inc(v_fst_2389_);
lean_dec(v_val_2385_);
v___x_2392_ = lean_box(0);
v_isShared_2393_ = v_isSharedCheck_2433_;
goto v_resetjp_2391_;
}
v_resetjp_2391_:
{
lean_object* v___y_2395_; lean_object* v___y_2396_; lean_object* v___y_2397_; lean_object* v___y_2398_; lean_object* v___y_2399_; lean_object* v_hName_2408_; lean_object* v___y_2409_; lean_object* v___y_2410_; lean_object* v___y_2411_; lean_object* v___y_2412_; 
if (!lean_is_scalar(v_hName_x3f_2372_))
{
lean_object* v_val_2432_; 
v_val_2432_ = lean_ctor_get(v_hName_x3f_2372_, 0);
lean_inc(v_val_2432_);
lean_dec_ref_known(v_hName_x3f_2372_, 1);
v_hName_2408_ = v_val_2432_;
v___y_2409_ = v___y_2373_;
v___y_2410_ = v___y_2374_;
v___y_2411_ = v___y_2375_;
v___y_2412_ = v___y_2376_;
goto v___jp_2407_;
}
else
{
lean_object* v___x_2428_; lean_object* v___y_2429_; uint8_t v___y_2430_; 
v___x_2428_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getBinderName___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_2428_, v___y_2375_, v___y_2376_);
v___y_2429_ = _res.v0;
v___y_2430_ = _res.v1;
}
if (v___y_2430_ == 0)
{
v_hName_2408_ = v___y_2429_;
v___y_2409_ = v___y_2373_;
v___y_2410_ = v___y_2374_;
v___y_2411_ = v___y_2375_;
v___y_2412_ = v___y_2376_;
goto v___jp_2407_;
}
else
{
uint8_t v_tag_2431_; 
lean_del_object(v___x_2392_);
lean_dec(v_snd_2390_);
lean_dec(v_fst_2389_);
lean_del_object(v___x_2387_);
lean_dec(v_mvarId_2371_);
v_tag_2431_ = 1;
struct lean_results_1 _res = {v___y_2429_, v_tag_2431_};
return _res;
}
}
v___jp_2394_:
{
lean_object* v___y_2400_; uint8_t v___y_2401_; 
{
struct lean_results_1 _res = l_Lean_MVarId_byCasesDec(v_mvarId_2371_, v_fst_2389_, v_snd_2390_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
v___y_2400_ = _res.v0;
v___y_2401_ = _res.v1;
}
if (v___y_2401_ == 0)
{
lean_object* v___x_2403_; 
if (v_isShared_2388_ == 0)
{
lean_ctor_set(v___x_2387_, 0, v___y_2400_);
v___x_2403_ = v___x_2387_;
goto v_reusejp_2402_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v___y_2400_);
v___x_2403_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2402_;
}
v_reusejp_2402_:
{
uint8_t v_tag_2404_; 
v_tag_2404_ = 0;
struct lean_results_1 _res = {v___x_2403_, v_tag_2404_};
return _res;
}
}
else
{
uint8_t v_tag_2406_; 
lean_del_object(v___x_2387_);
v_tag_2406_ = 1;
struct lean_results_1 _res = {v___y_2400_, v_tag_2406_};
return _res;
}
}
v___jp_2407_:
{
lean_object* v_toCold_2413_; lean_object* v_options_2414_; uint8_t v_hasTrace_2415_; 
v_toCold_2413_ = lean_ctor_get(v___y_2411_, 0);
v_options_2414_ = lean_ctor_get(v_toCold_2413_, 2);
v_hasTrace_2415_ = lean_ctor_get_uint8(v_options_2414_, sizeof(void*)*1);
if (v_hasTrace_2415_ == 0)
{
lean_del_object(v___x_2392_);
v___y_2395_ = v_hName_2408_;
v___y_2396_ = v___y_2409_;
v___y_2397_ = v___y_2410_;
v___y_2398_ = v___y_2411_;
v___y_2399_ = v___y_2412_;
goto v___jp_2394_;
}
else
{
lean_object* v_inheritedTraceOptions_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; uint8_t v___x_2419_; 
v_inheritedTraceOptions_2416_ = lean_ctor_get(v_toCold_2413_, 11);
v___x_2417_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9));
v___x_2418_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10);
v___x_2419_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2416_, v_options_2414_, v___x_2418_);
if (v___x_2419_ == 0)
{
lean_del_object(v___x_2392_);
v___y_2395_ = v_hName_2408_;
v___y_2396_ = v___y_2409_;
v___y_2397_ = v___y_2410_;
v___y_2398_ = v___y_2411_;
v___y_2399_ = v___y_2412_;
goto v___jp_2394_;
}
else
{
lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2423_; 
v___x_2420_ = lean_obj_once(&l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__1, &l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__1_once, _init_l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__1);
lean_inc(v_snd_2390_);
v___x_2421_ = l_Lean_MessageData_ofExpr(v_snd_2390_);
if (v_isShared_2393_ == 0)
{
lean_ctor_set_tag(v___x_2392_, 8);
lean_ctor_set(v___x_2392_, 1, v___x_2421_);
lean_ctor_set(v___x_2392_, 0, v___x_2420_);
v___x_2423_ = v___x_2392_;
goto v_reusejp_2422_;
}
else
{
lean_object* v_reuseFailAlloc_2427_; 
v_reuseFailAlloc_2427_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2427_, 0, v___x_2420_);
lean_ctor_set(v_reuseFailAlloc_2427_, 1, v___x_2421_);
v___x_2423_ = v_reuseFailAlloc_2427_;
goto v_reusejp_2422_;
}
v_reusejp_2422_:
{
lean_object* v___y_2424_; uint8_t v___y_2425_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0(v___x_2417_, v___x_2423_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_);
v___y_2424_ = _res.v0;
v___y_2425_ = _res.v1;
}
if (v___y_2425_ == 0)
{
lean_dec(v___y_2424_);
v___y_2395_ = v_hName_2408_;
v___y_2396_ = v___y_2409_;
v___y_2397_ = v___y_2410_;
v___y_2398_ = v___y_2411_;
v___y_2399_ = v___y_2412_;
goto v___jp_2394_;
}
else
{
uint8_t v_tag_2426_; 
lean_dec(v_hName_2408_);
lean_dec(v_snd_2390_);
lean_dec(v_fst_2389_);
lean_del_object(v___x_2387_);
lean_dec(v_mvarId_2371_);
v_tag_2426_ = 1;
struct lean_results_1 _res = {v___y_2424_, v_tag_2426_};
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
lean_object* v_toCold_2435_; lean_object* v_options_2436_; uint8_t v_hasTrace_2437_; 
lean_dec(v___y_2383_);
lean_dec(v_hName_x3f_2372_);
lean_dec(v_mvarId_2371_);
v_toCold_2435_ = lean_ctor_get(v___y_2375_, 0);
v_options_2436_ = lean_ctor_get(v_toCold_2435_, 2);
v_hasTrace_2437_ = lean_ctor_get_uint8(v_options_2436_, sizeof(void*)*1);
if (v_hasTrace_2437_ == 0)
{
lean_dec(v___y_2381_);
goto v___jp_2378_;
}
else
{
lean_object* v_inheritedTraceOptions_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; uint8_t v___x_2441_; 
v_inheritedTraceOptions_2438_ = lean_ctor_get(v_toCold_2435_, 11);
v___x_2439_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9));
v___x_2440_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10_once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__10);
v___x_2441_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2438_, v_options_2436_, v___x_2440_);
if (v___x_2441_ == 0)
{
lean_dec(v___y_2381_);
goto v___jp_2378_;
}
else
{
lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___y_2445_; uint8_t v___y_2446_; 
v___x_2442_ = lean_obj_once(&l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__3, &l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__3_once, _init_l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___closed__3);
v___x_2443_ = l_Lean_indentExpr(v___y_2381_);
v___x_2444_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2444_, 0, v___x_2442_);
lean_ctor_set(v___x_2444_, 1, v___x_2443_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0(v___x_2439_, v___x_2444_, v___y_2373_, v___y_2374_, v___y_2375_, v___y_2376_);
v___y_2445_ = _res.v0;
v___y_2446_ = _res.v1;
}
if (v___y_2446_ == 0)
{
lean_dec(v___y_2445_);
goto v___jp_2378_;
}
else
{
uint8_t v_tag_2447_; 
v_tag_2447_ = 1;
struct lean_results_1 _res = {v___y_2445_, v_tag_2447_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2448_; 
lean_dec(v___y_2381_);
lean_dec(v_hName_x3f_2372_);
lean_dec(v_mvarId_2371_);
v_tag_2448_ = 1;
struct lean_results_1 _res = {v___y_2383_, v_tag_2448_};
return _res;
}
v___jp_2378_:
{
lean_object* v___x_2379_; uint8_t v_tag_2380_; 
v___x_2379_ = lean_box(0);
v_tag_2380_ = 0;
struct lean_results_1 _res = {v___x_2379_, v_tag_2380_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___boxed(lean_object* v_e_2449_, lean_object* v_mvarId_2450_, lean_object* v_hName_x3f_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_){
_start:
{
lean_object* v_res_2457_; 
{
struct lean_results_1 _res = l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0(v_e_2449_, v_mvarId_2450_, v_hName_x3f_2451_, v___y_2452_, v___y_2453_, v___y_2454_, v___y_2455_);
v_res_2457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2457_, 0, _res.v0);
}
lean_dec(v___y_2455_);
lean_dec_ref(v___y_2454_);
lean_dec(v___y_2453_);
lean_dec_ref(v___y_2452_);
return v_res_2457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SplitIf_splitIfAt_x3f(lean_object* v_mvarId_2458_, lean_object* v_e_2459_, lean_object* v_hName_x3f_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_){
_start:
{
lean_object* v___f_2466_; 
lean_inc(v_mvarId_2458_);
v___f_2466_ = lean_alloc_closure((void*)(l_Lean_Meta_SplitIf_splitIfAt_x3f___lam__0___boxed), 8, 3);
lean_closure_set(v___f_2466_, 0, v_e_2459_);
lean_closure_set(v___f_2466_, 1, v_mvarId_2458_);
lean_closure_set(v___f_2466_, 2, v_hName_x3f_2460_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___redArg(v_mvarId_2458_, v___f_2466_, v_a_2461_, v_a_2462_, v_a_2463_, v_a_2464_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SplitIf_splitIfAt_x3f___boxed(lean_object* v_mvarId_2469_, lean_object* v_e_2470_, lean_object* v_hName_x3f_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_){
_start:
{
lean_object* v_res_2477_; 
{
struct lean_results_1 _res = l_Lean_Meta_SplitIf_splitIfAt_x3f(v_mvarId_2469_, v_e_2470_, v_hName_x3f_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_);
v_res_2477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2477_, 0, _res.v0);
}
lean_dec(v_a_2475_);
lean_dec_ref(v_a_2474_);
lean_dec(v_a_2473_);
lean_dec_ref(v_a_2472_);
return v_res_2477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___lam__0(lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_){
_start:
{
lean_object* v_lctx_2483_; lean_object* v___x_2484_; uint8_t v_tag_2485_; 
v_lctx_2483_ = lean_ctor_get(v___y_2478_, 2);
v___x_2484_ = lean_local_ctx_num_indices(v_lctx_2483_);
v_tag_2485_ = 0;
struct lean_results_1 _res = {v___x_2484_, v_tag_2485_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___lam__0___boxed(lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_){
_start:
{
lean_object* v_res_2491_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___lam__0(v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_);
v_res_2491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2491_, 0, _res.v0);
}
lean_dec(v___y_2489_);
lean_dec_ref(v___y_2488_);
lean_dec(v___y_2487_);
lean_dec_ref(v___y_2486_);
return v_res_2491_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices(lean_object* v_mvarId_2493_, lean_object* v_a_2494_, lean_object* v_a_2495_, lean_object* v_a_2496_, lean_object* v_a_2497_){
_start:
{
lean_object* v___f_2499_; 
v___f_2499_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___closed__0));
return l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___redArg(v_mvarId_2493_, v___f_2499_, v_a_2494_, v_a_2495_, v_a_2496_, v_a_2497_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices___boxed(lean_object* v_mvarId_2502_, lean_object* v_a_2503_, lean_object* v_a_2504_, lean_object* v_a_2505_, lean_object* v_a_2506_, lean_object* v_a_2507_){
_start:
{
lean_object* v_res_2508_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices(v_mvarId_2502_, v_a_2503_, v_a_2504_, v_a_2505_, v_a_2506_);
v_res_2508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2508_, 0, _res.v0);
}
lean_dec(v_a_2506_);
lean_dec_ref(v_a_2505_);
lean_dec(v_a_2504_);
lean_dec_ref(v_a_2503_);
return v_res_2508_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_simpIfTarget_spec__0(lean_object* v_msg_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_){
_start:
{
lean_object* v___f_2516_; lean_object* v___x_1446__overap_2517_; lean_object* v___x_2518_; 
v___f_2516_ = ((lean_object*)(l_panic___at___00Lean_Meta_simpIfTarget_spec__0___closed__0));
v___x_1446__overap_2517_ = lean_panic_fn_borrowed(v___f_2516_, v_msg_2510_);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
lean_inc(v___y_2512_);
lean_inc_ref(v___y_2511_);
v___x_2518_ = lean_apply_5(v___x_1446__overap_2517_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2518_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2518_);
lean_dec_ref(v___x_2518_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_simpIfTarget_spec__0___boxed(lean_object* v_msg_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_){
_start:
{
lean_object* v_res_2525_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_simpIfTarget_spec__0(v_msg_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_);
v_res_2525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2525_, 0, _res.v0);
}
lean_dec(v___y_2523_);
lean_dec_ref(v___y_2522_);
lean_dec(v___y_2521_);
lean_dec_ref(v___y_2520_);
return v_res_2525_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_simpIfTarget_spec__1(lean_object* v_opts_2526_, lean_object* v_opt_2527_){
_start:
{
lean_object* v_name_2528_; lean_object* v_defValue_2529_; lean_object* v_map_2530_; lean_object* v___x_2531_; 
v_name_2528_ = lean_ctor_get(v_opt_2527_, 0);
v_defValue_2529_ = lean_ctor_get(v_opt_2527_, 1);
v_map_2530_ = lean_ctor_get(v_opts_2526_, 0);
v___x_2531_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2530_, v_name_2528_);
if (!lean_is_scalar(v___x_2531_))
{
lean_object* v_val_2533_; 
v_val_2533_ = lean_ctor_get(v___x_2531_, 0);
lean_inc(v_val_2533_);
lean_dec_ref_known(v___x_2531_, 1);
if (lean_obj_tag(v_val_2533_) == 1)
{
uint8_t v_v_2534_; 
v_v_2534_ = lean_ctor_get_uint8(v_val_2533_, 0);
lean_dec_ref_known(v_val_2533_, 0);
return v_v_2534_;
}
else
{
uint8_t v___x_2535_; 
lean_dec(v_val_2533_);
v___x_2535_ = lean_unbox(v_defValue_2529_);
return v___x_2535_;
}
}
else
{
uint8_t v___x_2532_; 
v___x_2532_ = lean_unbox(v_defValue_2529_);
return v___x_2532_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_simpIfTarget_spec__1___boxed(lean_object* v_opts_2536_, lean_object* v_opt_2537_){
_start:
{
uint8_t v_res_2538_; lean_object* v_r_2539_; 
v_res_2538_ = l_Lean_Option_get___at___00Lean_Meta_simpIfTarget_spec__1(v_opts_2536_, v_opt_2537_);
lean_dec_ref(v_opt_2537_);
lean_dec_ref(v_opts_2536_);
v_r_2539_ = lean_box(v_res_2538_);
return v_r_2539_;
}
}
static lean_object* _init_l_Lean_Meta_simpIfTarget___closed__0(void){
_start:
{
lean_object* v___x_2540_; lean_object* v___x_2541_; 
v___x_2540_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_SplitIf_getSimpContext_spec__0___redArg___closed__0);
v___x_2541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2541_, 0, v___x_2540_);
return v___x_2541_;
}
}
static lean_object* _init_l_Lean_Meta_simpIfTarget___closed__1(void){
_start:
{
lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___x_2542_ = lean_unsigned_to_nat(0u);
v___x_2543_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__0, &l_Lean_Meta_simpIfTarget___closed__0_once, _init_l_Lean_Meta_simpIfTarget___closed__0);
v___x_2544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2544_, 0, v___x_2543_);
lean_ctor_set(v___x_2544_, 1, v___x_2542_);
return v___x_2544_;
}
}
static lean_object* _init_l_Lean_Meta_simpIfTarget___closed__2(void){
_start:
{
lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; 
v___x_2545_ = lean_unsigned_to_nat(32u);
v___x_2546_ = lean_mk_empty_array_with_capacity(v___x_2545_);
v___x_2547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2547_, 0, v___x_2546_);
return v___x_2547_;
}
}
static lean_object* _init_l_Lean_Meta_simpIfTarget___closed__3(void){
_start:
{
size_t v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; 
v___x_2548_ = ((size_t)5ULL);
v___x_2549_ = lean_unsigned_to_nat(0u);
v___x_2550_ = lean_unsigned_to_nat(32u);
v___x_2551_ = lean_mk_empty_array_with_capacity(v___x_2550_);
v___x_2552_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__2, &l_Lean_Meta_simpIfTarget___closed__2_once, _init_l_Lean_Meta_simpIfTarget___closed__2);
v___x_2553_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2553_, 0, v___x_2552_);
lean_ctor_set(v___x_2553_, 1, v___x_2551_);
lean_ctor_set(v___x_2553_, 2, v___x_2549_);
lean_ctor_set(v___x_2553_, 3, v___x_2549_);
lean_ctor_set_usize(v___x_2553_, 4, v___x_2548_);
return v___x_2553_;
}
}
static lean_object* _init_l_Lean_Meta_simpIfTarget___closed__4(void){
_start:
{
lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2554_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__3, &l_Lean_Meta_simpIfTarget___closed__3_once, _init_l_Lean_Meta_simpIfTarget___closed__3);
v___x_2555_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__0, &l_Lean_Meta_simpIfTarget___closed__0_once, _init_l_Lean_Meta_simpIfTarget___closed__0);
v___x_2556_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2556_, 0, v___x_2555_);
lean_ctor_set(v___x_2556_, 1, v___x_2555_);
lean_ctor_set(v___x_2556_, 2, v___x_2555_);
lean_ctor_set(v___x_2556_, 3, v___x_2554_);
return v___x_2556_;
}
}
static lean_object* _init_l_Lean_Meta_simpIfTarget___closed__5(void){
_start:
{
lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; 
v___x_2557_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__4, &l_Lean_Meta_simpIfTarget___closed__4_once, _init_l_Lean_Meta_simpIfTarget___closed__4);
v___x_2558_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__1, &l_Lean_Meta_simpIfTarget___closed__1_once, _init_l_Lean_Meta_simpIfTarget___closed__1);
v___x_2559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2559_, 0, v___x_2558_);
lean_ctor_set(v___x_2559_, 1, v___x_2557_);
return v___x_2559_;
}
}
static lean_object* _init_l_Lean_Meta_simpIfTarget___closed__9(void){
_start:
{
lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; 
v___x_2563_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__8));
v___x_2564_ = lean_unsigned_to_nat(78u);
v___x_2565_ = lean_unsigned_to_nat(297u);
v___x_2566_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__7));
v___x_2567_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__6));
v___x_2568_ = l_mkPanicMessageWithDecl(v___x_2567_, v___x_2566_, v___x_2565_, v___x_2564_, v___x_2563_);
return v___x_2568_;
}
}
static lean_object* _init_l_Lean_Meta_simpIfTarget___closed__11(void){
_start:
{
lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; 
v___x_2571_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__8));
v___x_2572_ = lean_unsigned_to_nat(39u);
v___x_2573_ = lean_unsigned_to_nat(304u);
v___x_2574_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__7));
v___x_2575_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__6));
v___x_2576_ = l_mkPanicMessageWithDecl(v___x_2575_, v___x_2574_, v___x_2573_, v___x_2572_, v___x_2571_);
return v___x_2576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_simpIfTarget(lean_object* v_mvarId_2577_, uint8_t v_useDecide_2578_, uint8_t v_useNewSemantics_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_){
_start:
{
if (v_useNewSemantics_2579_ == 0)
{
lean_object* v___x_2606_; lean_object* v___x_2607_; uint8_t v___x_2608_; 
v___x_2606_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2582_);
v___x_2607_ = l_Lean_Meta_backward_split;
v___x_2608_ = l_Lean_Option_get___at___00Lean_Meta_simpIfTarget_spec__1(v___x_2606_, v___x_2607_);
lean_dec_ref(v___x_2606_);
if (v___x_2608_ == 0)
{
goto v___jp_2585_;
}
else
{
lean_object* v___y_2609_; uint8_t v___y_2610_; 
{
struct lean_results_1 _res = l_Lean_Meta_SplitIf_getSimpContext(v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_);
v___y_2609_ = _res.v0;
v___y_2610_ = _res.v1;
}
if (v___y_2610_ == 0)
{
lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___y_2613_; uint8_t v___y_2614_; 
v___x_2611_ = lean_box(v_useDecide_2578_);
v___x_2612_ = lean_alloc_closure((void*)(l_Lean_Meta_SplitIf_mkDischarge_x3f___boxed), 6, 1);
lean_closure_set(v___x_2612_, 0, v___x_2611_);
lean_inc(v_mvarId_2577_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___redArg(v_mvarId_2577_, v___x_2612_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_);
v___y_2613_ = _res.v0;
v___y_2614_ = _res.v1;
}
if (v___y_2614_ == 0)
{
lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___y_2618_; uint8_t v___y_2619_; 
v___x_2615_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__10));
v___x_2616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2616_, 0, v___y_2613_);
v___x_2617_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__5, &l_Lean_Meta_simpIfTarget___closed__5_once, _init_l_Lean_Meta_simpIfTarget___closed__5);
{
struct lean_results_1 _res = l_Lean_Meta_simpTarget(v_mvarId_2577_, v___y_2609_, v___x_2615_, v___x_2616_, v_useNewSemantics_2579_, v___x_2617_, v___x_2608_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_);
v___y_2618_ = _res.v0;
v___y_2619_ = _res.v1;
}
if (v___y_2619_ == 0)
{
lean_object* v_fst_2620_; 
v_fst_2620_ = lean_ctor_get(v___y_2618_, 0);
lean_inc(v_fst_2620_);
lean_dec(v___y_2618_);
if (lean_obj_tag(v_fst_2620_) == 1)
{
lean_object* v_val_2621_; uint8_t v_tag_2622_; 
v_val_2621_ = lean_ctor_get(v_fst_2620_, 0);
lean_inc(v_val_2621_);
lean_dec_ref_known(v_fst_2620_, 1);
v_tag_2622_ = 0;
struct lean_results_1 _res = {v_val_2621_, v_tag_2622_};
return _res;
}
else
{
lean_object* v___x_2623_; 
lean_dec(v_fst_2620_);
v___x_2623_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__11, &l_Lean_Meta_simpIfTarget___closed__11_once, _init_l_Lean_Meta_simpIfTarget___closed__11);
return l_panic___at___00Lean_Meta_simpIfTarget_spec__0(v___x_2623_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_);
}
}
else
{
uint8_t v_tag_2626_; 
v_tag_2626_ = 1;
struct lean_results_1 _res = {v___y_2618_, v_tag_2626_};
return _res;
}
}
else
{
uint8_t v_tag_2627_; 
lean_dec(v___y_2609_);
lean_dec(v_mvarId_2577_);
v_tag_2627_ = 1;
struct lean_results_1 _res = {v___y_2613_, v_tag_2627_};
return _res;
}
}
else
{
uint8_t v_tag_2628_; 
lean_dec(v_mvarId_2577_);
v_tag_2628_ = 1;
struct lean_results_1 _res = {v___y_2609_, v_tag_2628_};
return _res;
}
}
}
else
{
goto v___jp_2585_;
}
v___jp_2585_:
{
lean_object* v___y_2586_; uint8_t v___y_2587_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg(v_a_2580_, v_a_2582_, v_a_2583_);
v___y_2586_ = _res.v0;
v___y_2587_ = _res.v1;
}
if (v___y_2587_ == 0)
{
lean_object* v___y_2588_; uint8_t v___y_2589_; 
lean_inc(v_mvarId_2577_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices(v_mvarId_2577_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_);
v___y_2588_ = _res.v0;
v___y_2589_ = _res.v1;
}
if (v___y_2589_ == 0)
{
lean_object* v___y_2590_; uint8_t v___y_2591_; lean_object* v___x_2592_; uint8_t v___x_2593_; lean_object* v___x_2594_; lean_object* v___y_2595_; uint8_t v___y_2596_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg(v___y_2588_, v_useDecide_2578_);
v___y_2590_ = _res.v0;
v___y_2591_ = _res.v1;
}
v___x_2592_ = lean_box(0);
v___x_2593_ = 0;
v___x_2594_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__5, &l_Lean_Meta_simpIfTarget___closed__5_once, _init_l_Lean_Meta_simpIfTarget___closed__5);
{
struct lean_results_1 _res = l_Lean_Meta_simpTarget(v_mvarId_2577_, v___y_2586_, v___y_2590_, v___x_2592_, v___x_2593_, v___x_2594_, v___x_2593_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_);
v___y_2595_ = _res.v0;
v___y_2596_ = _res.v1;
}
if (v___y_2596_ == 0)
{
lean_object* v_fst_2597_; 
v_fst_2597_ = lean_ctor_get(v___y_2595_, 0);
lean_inc(v_fst_2597_);
lean_dec(v___y_2595_);
if (lean_obj_tag(v_fst_2597_) == 1)
{
lean_object* v_val_2598_; uint8_t v_tag_2599_; 
v_val_2598_ = lean_ctor_get(v_fst_2597_, 0);
lean_inc(v_val_2598_);
lean_dec_ref_known(v_fst_2597_, 1);
v_tag_2599_ = 0;
struct lean_results_1 _res = {v_val_2598_, v_tag_2599_};
return _res;
}
else
{
lean_object* v___x_2600_; 
lean_dec(v_fst_2597_);
v___x_2600_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__9, &l_Lean_Meta_simpIfTarget___closed__9_once, _init_l_Lean_Meta_simpIfTarget___closed__9);
return l_panic___at___00Lean_Meta_simpIfTarget_spec__0(v___x_2600_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_);
}
}
else
{
uint8_t v_tag_2603_; 
v_tag_2603_ = 1;
struct lean_results_1 _res = {v___y_2595_, v_tag_2603_};
return _res;
}
}
else
{
uint8_t v_tag_2604_; 
lean_dec(v___y_2586_);
lean_dec(v_mvarId_2577_);
v_tag_2604_ = 1;
struct lean_results_1 _res = {v___y_2588_, v_tag_2604_};
return _res;
}
}
else
{
uint8_t v_tag_2605_; 
lean_dec(v_mvarId_2577_);
v_tag_2605_ = 1;
struct lean_results_1 _res = {v___y_2586_, v_tag_2605_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpIfTarget___boxed(lean_object* v_mvarId_2629_, lean_object* v_useDecide_2630_, lean_object* v_useNewSemantics_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_){
_start:
{
uint8_t v_useDecide_boxed_2637_; uint8_t v_useNewSemantics_boxed_2638_; lean_object* v_res_2639_; 
v_useDecide_boxed_2637_ = lean_unbox(v_useDecide_2630_);
v_useNewSemantics_boxed_2638_ = lean_unbox(v_useNewSemantics_2631_);
{
struct lean_results_1 _res = l_Lean_Meta_simpIfTarget(v_mvarId_2629_, v_useDecide_boxed_2637_, v_useNewSemantics_boxed_2638_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_);
v_res_2639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2639_, 0, _res.v0);
}
lean_dec(v_a_2635_);
lean_dec_ref(v_a_2634_);
lean_dec(v_a_2633_);
lean_dec_ref(v_a_2632_);
return v_res_2639_;
}
}
static lean_object* _init_l_Lean_Meta_simpIfLocalDecl___closed__1(void){
_start:
{
lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; 
v___x_2641_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__8));
v___x_2642_ = lean_unsigned_to_nat(93u);
v___x_2643_ = lean_unsigned_to_nat(316u);
v___x_2644_ = ((lean_object*)(l_Lean_Meta_simpIfLocalDecl___closed__0));
v___x_2645_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__6));
v___x_2646_ = l_mkPanicMessageWithDecl(v___x_2645_, v___x_2644_, v___x_2643_, v___x_2642_, v___x_2641_);
return v___x_2646_;
}
}
static lean_object* _init_l_Lean_Meta_simpIfLocalDecl___closed__2(void){
_start:
{
lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; 
v___x_2647_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__8));
v___x_2648_ = lean_unsigned_to_nat(39u);
v___x_2649_ = lean_unsigned_to_nat(322u);
v___x_2650_ = ((lean_object*)(l_Lean_Meta_simpIfLocalDecl___closed__0));
v___x_2651_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__6));
v___x_2652_ = l_mkPanicMessageWithDecl(v___x_2651_, v___x_2650_, v___x_2649_, v___x_2648_, v___x_2647_);
return v___x_2652_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_simpIfLocalDecl(lean_object* v_mvarId_2653_, lean_object* v_fvarId_2654_, uint8_t v_useNewSemantics_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_){
_start:
{
if (v_useNewSemantics_2655_ == 0)
{
lean_object* v___x_2683_; lean_object* v___x_2684_; uint8_t v___x_2685_; 
v___x_2683_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2658_);
v___x_2684_ = l_Lean_Meta_backward_split;
v___x_2685_ = l_Lean_Option_get___at___00Lean_Meta_simpIfTarget_spec__1(v___x_2683_, v___x_2684_);
lean_dec_ref(v___x_2683_);
if (v___x_2685_ == 0)
{
goto v___jp_2661_;
}
else
{
lean_object* v___y_2686_; uint8_t v___y_2687_; 
{
struct lean_results_1 _res = l_Lean_Meta_SplitIf_getSimpContext(v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_);
v___y_2686_ = _res.v0;
v___y_2687_ = _res.v1;
}
if (v___y_2687_ == 0)
{
lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___y_2690_; uint8_t v___y_2691_; 
v___x_2688_ = lean_box(v_useNewSemantics_2655_);
v___x_2689_ = lean_alloc_closure((void*)(l_Lean_Meta_SplitIf_mkDischarge_x3f___boxed), 6, 1);
lean_closure_set(v___x_2689_, 0, v___x_2688_);
lean_inc(v_mvarId_2653_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___redArg(v_mvarId_2653_, v___x_2689_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_);
v___y_2690_ = _res.v0;
v___y_2691_ = _res.v1;
}
if (v___y_2691_ == 0)
{
lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___y_2695_; uint8_t v___y_2696_; 
v___x_2692_ = ((lean_object*)(l_Lean_Meta_simpIfTarget___closed__10));
v___x_2693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2693_, 0, v___y_2690_);
v___x_2694_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__5, &l_Lean_Meta_simpIfTarget___closed__5_once, _init_l_Lean_Meta_simpIfTarget___closed__5);
{
struct lean_results_1 _res = l_Lean_Meta_simpLocalDecl(v_mvarId_2653_, v_fvarId_2654_, v___y_2686_, v___x_2692_, v___x_2693_, v_useNewSemantics_2655_, v___x_2694_, v___x_2685_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_);
v___y_2695_ = _res.v0;
v___y_2696_ = _res.v1;
}
if (v___y_2696_ == 0)
{
lean_object* v_fst_2697_; 
v_fst_2697_ = lean_ctor_get(v___y_2695_, 0);
lean_inc(v_fst_2697_);
lean_dec(v___y_2695_);
if (lean_obj_tag(v_fst_2697_) == 1)
{
lean_object* v_val_2698_; lean_object* v_snd_2699_; uint8_t v_tag_2700_; 
v_val_2698_ = lean_ctor_get(v_fst_2697_, 0);
lean_inc(v_val_2698_);
lean_dec_ref_known(v_fst_2697_, 1);
v_snd_2699_ = lean_ctor_get(v_val_2698_, 1);
lean_inc(v_snd_2699_);
lean_dec(v_val_2698_);
v_tag_2700_ = 0;
struct lean_results_1 _res = {v_snd_2699_, v_tag_2700_};
return _res;
}
else
{
lean_object* v___x_2701_; 
lean_dec(v_fst_2697_);
v___x_2701_ = lean_obj_once(&l_Lean_Meta_simpIfLocalDecl___closed__2, &l_Lean_Meta_simpIfLocalDecl___closed__2_once, _init_l_Lean_Meta_simpIfLocalDecl___closed__2);
return l_panic___at___00Lean_Meta_simpIfTarget_spec__0(v___x_2701_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_);
}
}
else
{
uint8_t v_tag_2704_; 
v_tag_2704_ = 1;
struct lean_results_1 _res = {v___y_2695_, v_tag_2704_};
return _res;
}
}
else
{
uint8_t v_tag_2705_; 
lean_dec(v___y_2686_);
lean_dec(v_fvarId_2654_);
lean_dec(v_mvarId_2653_);
v_tag_2705_ = 1;
struct lean_results_1 _res = {v___y_2690_, v_tag_2705_};
return _res;
}
}
else
{
uint8_t v_tag_2706_; 
lean_dec(v_fvarId_2654_);
lean_dec(v_mvarId_2653_);
v_tag_2706_ = 1;
struct lean_results_1 _res = {v___y_2686_, v_tag_2706_};
return _res;
}
}
}
else
{
goto v___jp_2661_;
}
v___jp_2661_:
{
lean_object* v___y_2662_; uint8_t v___y_2663_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimpContext_x27___redArg(v_a_2656_, v_a_2658_, v_a_2659_);
v___y_2662_ = _res.v0;
v___y_2663_ = _res.v1;
}
if (v___y_2663_ == 0)
{
lean_object* v___y_2664_; uint8_t v___y_2665_; 
lean_inc(v_mvarId_2653_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_getNumIndices(v_mvarId_2653_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_);
v___y_2664_ = _res.v0;
v___y_2665_ = _res.v1;
}
if (v___y_2665_ == 0)
{
uint8_t v___x_2666_; lean_object* v___y_2667_; uint8_t v___y_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___y_2671_; uint8_t v___y_2672_; 
v___x_2666_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_getSimprocs___redArg(v___y_2664_, v___x_2666_);
v___y_2667_ = _res.v0;
v___y_2668_ = _res.v1;
}
v___x_2669_ = lean_box(0);
v___x_2670_ = lean_obj_once(&l_Lean_Meta_simpIfTarget___closed__5, &l_Lean_Meta_simpIfTarget___closed__5_once, _init_l_Lean_Meta_simpIfTarget___closed__5);
{
struct lean_results_1 _res = l_Lean_Meta_simpLocalDecl(v_mvarId_2653_, v_fvarId_2654_, v___y_2662_, v___y_2667_, v___x_2669_, v___x_2666_, v___x_2670_, v___x_2666_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_);
v___y_2671_ = _res.v0;
v___y_2672_ = _res.v1;
}
if (v___y_2672_ == 0)
{
lean_object* v_fst_2673_; 
v_fst_2673_ = lean_ctor_get(v___y_2671_, 0);
lean_inc(v_fst_2673_);
lean_dec(v___y_2671_);
if (lean_obj_tag(v_fst_2673_) == 1)
{
lean_object* v_val_2674_; lean_object* v_snd_2675_; uint8_t v_tag_2676_; 
v_val_2674_ = lean_ctor_get(v_fst_2673_, 0);
lean_inc(v_val_2674_);
lean_dec_ref_known(v_fst_2673_, 1);
v_snd_2675_ = lean_ctor_get(v_val_2674_, 1);
lean_inc(v_snd_2675_);
lean_dec(v_val_2674_);
v_tag_2676_ = 0;
struct lean_results_1 _res = {v_snd_2675_, v_tag_2676_};
return _res;
}
else
{
lean_object* v___x_2677_; 
lean_dec(v_fst_2673_);
v___x_2677_ = lean_obj_once(&l_Lean_Meta_simpIfLocalDecl___closed__1, &l_Lean_Meta_simpIfLocalDecl___closed__1_once, _init_l_Lean_Meta_simpIfLocalDecl___closed__1);
return l_panic___at___00Lean_Meta_simpIfTarget_spec__0(v___x_2677_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_);
}
}
else
{
uint8_t v_tag_2680_; 
v_tag_2680_ = 1;
struct lean_results_1 _res = {v___y_2671_, v_tag_2680_};
return _res;
}
}
else
{
uint8_t v_tag_2681_; 
lean_dec(v___y_2662_);
lean_dec(v_fvarId_2654_);
lean_dec(v_mvarId_2653_);
v_tag_2681_ = 1;
struct lean_results_1 _res = {v___y_2664_, v_tag_2681_};
return _res;
}
}
else
{
uint8_t v_tag_2682_; 
lean_dec(v_fvarId_2654_);
lean_dec(v_mvarId_2653_);
v_tag_2682_ = 1;
struct lean_results_1 _res = {v___y_2662_, v_tag_2682_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpIfLocalDecl___boxed(lean_object* v_mvarId_2707_, lean_object* v_fvarId_2708_, lean_object* v_useNewSemantics_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_){
_start:
{
uint8_t v_useNewSemantics_boxed_2715_; lean_object* v_res_2716_; 
v_useNewSemantics_boxed_2715_ = lean_unbox(v_useNewSemantics_2709_);
{
struct lean_results_1 _res = l_Lean_Meta_simpIfLocalDecl(v_mvarId_2707_, v_fvarId_2708_, v_useNewSemantics_boxed_2715_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_);
v_res_2716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2716_, 0, _res.v0);
}
lean_dec(v_a_2713_);
lean_dec_ref(v_a_2712_);
lean_dec(v_a_2711_);
lean_dec_ref(v_a_2710_);
return v_res_2716_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0___redArg(lean_object* v_x_x3f_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_){
_start:
{
lean_object* v___y_2723_; uint8_t v___y_2724_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_2719_, v___y_2721_);
v___y_2723_ = _res.v0;
v___y_2724_ = _res.v1;
}
if (v___y_2724_ == 0)
{
lean_object* v_a_2726_; lean_object* v___x_2735_; 
lean_inc(v___y_2721_);
lean_inc_ref(v___y_2720_);
lean_inc(v___y_2719_);
lean_inc_ref(v___y_2718_);
v___x_2735_ = lean_apply_5(v_x_x3f_2717_, v___y_2718_, v___y_2719_, v___y_2720_, v___y_2721_, lean_box(0));
if (lean_ptr_tag(v___x_2735_) == 0)
{
lean_object* v_a_2736_; 
v_a_2736_ = lean_ctor_get(v___x_2735_, 0);
lean_inc(v_a_2736_);
if (!lean_is_scalar(v_a_2736_))
{
lean_dec_ref_known(v_a_2736_, 1);
lean_dec(v___y_2723_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2735_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2735_);
lean_dec_ref(v___x_2735_);
return _res;
}
else
{
lean_object* v___y_2737_; uint8_t v___y_2738_; 
lean_dec_ref_known(v___x_2735_, 1);
lean_inc(v___y_2723_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2723_, v___y_2719_, v___y_2721_);
v___y_2737_ = _res.v0;
v___y_2738_ = _res.v1;
}
if (v___y_2738_ == 0)
{
uint8_t v_tag_2739_; 
lean_dec(v___y_2737_);
lean_dec(v___y_2723_);
v_tag_2739_ = 0;
struct lean_results_1 _res = {v_a_2736_, v_tag_2739_};
return _res;
}
else
{
v_a_2726_ = v___y_2737_;
goto v___jp_2725_;
}
}
}
else
{
lean_object* v_a_2740_; 
v_a_2740_ = lean_ctor_get(v___x_2735_, 0);
lean_inc(v_a_2740_);
lean_dec_ref_known(v___x_2735_, 1);
v_a_2726_ = v_a_2740_;
goto v___jp_2725_;
}
v___jp_2725_:
{
uint8_t v___x_2727_; 
v___x_2727_ = l_Lean_Exception_isInterrupt(v_a_2726_);
if (v___x_2727_ == 0)
{
uint8_t v___x_2728_; 
lean_inc_ref(v_a_2726_);
v___x_2728_ = l_Lean_Exception_isRuntime(v_a_2726_);
if (v___x_2728_ == 0)
{
lean_object* v___y_2729_; uint8_t v___y_2730_; 
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2723_, v___y_2719_, v___y_2721_);
v___y_2729_ = _res.v0;
v___y_2730_ = _res.v1;
}
if (v___y_2730_ == 0)
{
uint8_t v_tag_2731_; 
lean_dec(v___y_2729_);
v_tag_2731_ = 1;
struct lean_results_1 _res = {v_a_2726_, v_tag_2731_};
return _res;
}
else
{
uint8_t v_tag_2732_; 
lean_dec_ref(v_a_2726_);
v_tag_2732_ = 1;
struct lean_results_1 _res = {v___y_2729_, v_tag_2732_};
return _res;
}
}
else
{
uint8_t v_tag_2733_; 
lean_dec(v___y_2723_);
v_tag_2733_ = 1;
struct lean_results_1 _res = {v_a_2726_, v_tag_2733_};
return _res;
}
}
else
{
uint8_t v_tag_2734_; 
lean_dec(v___y_2723_);
v_tag_2734_ = 1;
struct lean_results_1 _res = {v_a_2726_, v_tag_2734_};
return _res;
}
}
}
else
{
uint8_t v_tag_2741_; 
lean_dec_ref(v_x_x3f_2717_);
v_tag_2741_ = 1;
struct lean_results_1 _res = {v___y_2723_, v_tag_2741_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0___redArg___boxed(lean_object* v_x_x3f_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_){
_start:
{
lean_object* v_res_2748_; 
{
struct lean_results_1 _res = l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0___redArg(v_x_x3f_2742_, v___y_2743_, v___y_2744_, v___y_2745_, v___y_2746_);
v_res_2748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2748_, 0, _res.v0);
}
lean_dec(v___y_2746_);
lean_dec_ref(v___y_2745_);
lean_dec(v___y_2744_);
lean_dec_ref(v___y_2743_);
return v_res_2748_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0(lean_object* v_00_u03b1_2749_, lean_object* v_x_x3f_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_){
_start:
{
return l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0___redArg(v_x_x3f_2750_, v___y_2751_, v___y_2752_, v___y_2753_, v___y_2754_);
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0___boxed(lean_object* v_00_u03b1_2758_, lean_object* v_x_x3f_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_, lean_object* v___y_2763_, lean_object* v___y_2764_){
_start:
{
lean_object* v_res_2765_; 
{
struct lean_results_1 _res = l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0(v_00_u03b1_2758_, v_x_x3f_2759_, v___y_2760_, v___y_2761_, v___y_2762_, v___y_2763_);
v_res_2765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2765_, 0, _res.v0);
}
lean_dec(v___y_2763_);
lean_dec_ref(v___y_2762_);
lean_dec(v___y_2761_);
lean_dec_ref(v___y_2760_);
return v_res_2765_;
}
}
static lean_object* _init_l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__2(void){
_start:
{
lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; 
v___x_2770_ = ((lean_object*)(l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__1));
v___x_2771_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f___closed__4));
v___x_2772_ = l_Lean_Name_append(v___x_2771_, v___x_2770_);
return v___x_2772_;
}
}
static lean_object* _init_l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__4(void){
_start:
{
lean_object* v___x_2774_; lean_object* v___x_2775_; 
v___x_2774_ = ((lean_object*)(l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__3));
v___x_2775_ = l_Lean_stringToMessageData(v___x_2774_);
return v___x_2775_;
}
}
static lean_object* _init_l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__6(void){
_start:
{
lean_object* v___x_2777_; lean_object* v___x_2778_; 
v___x_2777_ = ((lean_object*)(l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__5));
v___x_2778_ = l_Lean_stringToMessageData(v___x_2777_);
return v___x_2778_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitIfTarget_x3f___lam__0(lean_object* v_mvarId_2779_, lean_object* v_hName_x3f_2780_, uint8_t v_useNewSemantics_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_){
_start:
{
lean_object* v___y_2790_; uint8_t v___y_2791_; 
lean_inc(v_mvarId_2779_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2779_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_);
v___y_2790_ = _res.v0;
v___y_2791_ = _res.v1;
}
if (v___y_2791_ == 0)
{
lean_object* v___y_2792_; uint8_t v___y_2793_; 
{
struct lean_results_1 _res = l_Lean_Meta_SplitIf_splitIfAt_x3f(v_mvarId_2779_, v___y_2790_, v_hName_x3f_2780_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_);
v___y_2792_ = _res.v0;
v___y_2793_ = _res.v1;
}
if (v___y_2793_ == 0)
{
if (lean_obj_tag(v___y_2792_) == 1)
{
lean_object* v_val_2794_; lean_object* v___x_2796_; uint8_t v_isShared_2797_; uint8_t v_isSharedCheck_2856_; 
v_val_2794_ = lean_ctor_get(v___y_2792_, 0);
v_isSharedCheck_2856_ = !lean_is_exclusive(v___y_2792_);
if (v_isSharedCheck_2856_ == 0)
{
v___x_2796_ = v___y_2792_;
v_isShared_2797_ = v_isSharedCheck_2856_;
goto v_resetjp_2795_;
}
else
{
lean_inc(v_val_2794_);
lean_dec(v___y_2792_);
v___x_2796_ = lean_box(0);
v_isShared_2797_ = v_isSharedCheck_2856_;
goto v_resetjp_2795_;
}
v_resetjp_2795_:
{
lean_object* v_fst_2798_; lean_object* v_snd_2799_; lean_object* v___x_2801_; uint8_t v_isShared_2802_; uint8_t v_isSharedCheck_2855_; 
v_fst_2798_ = lean_ctor_get(v_val_2794_, 0);
v_snd_2799_ = lean_ctor_get(v_val_2794_, 1);
v_isSharedCheck_2855_ = !lean_is_exclusive(v_val_2794_);
if (v_isSharedCheck_2855_ == 0)
{
v___x_2801_ = v_val_2794_;
v_isShared_2802_ = v_isSharedCheck_2855_;
goto v_resetjp_2800_;
}
else
{
lean_inc(v_snd_2799_);
lean_inc(v_fst_2798_);
lean_dec(v_val_2794_);
v___x_2801_ = lean_box(0);
v_isShared_2802_ = v_isSharedCheck_2855_;
goto v_resetjp_2800_;
}
v_resetjp_2800_:
{
lean_object* v_mvarId_2803_; lean_object* v_fvarId_2804_; lean_object* v___x_2806_; uint8_t v_isShared_2807_; uint8_t v_isSharedCheck_2854_; 
v_mvarId_2803_ = lean_ctor_get(v_fst_2798_, 0);
v_fvarId_2804_ = lean_ctor_get(v_fst_2798_, 1);
v_isSharedCheck_2854_ = !lean_is_exclusive(v_fst_2798_);
if (v_isSharedCheck_2854_ == 0)
{
v___x_2806_ = v_fst_2798_;
v_isShared_2807_ = v_isSharedCheck_2854_;
goto v_resetjp_2805_;
}
else
{
lean_inc(v_fvarId_2804_);
lean_inc(v_mvarId_2803_);
lean_dec(v_fst_2798_);
v___x_2806_ = lean_box(0);
v_isShared_2807_ = v_isSharedCheck_2854_;
goto v_resetjp_2805_;
}
v_resetjp_2805_:
{
uint8_t v___x_2808_; lean_object* v___y_2809_; uint8_t v___y_2810_; 
v___x_2808_ = 0;
lean_inc(v_mvarId_2803_);
{
struct lean_results_1 _res = l_Lean_Meta_simpIfTarget(v_mvarId_2803_, v___x_2808_, v_useNewSemantics_2781_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_);
v___y_2809_ = _res.v0;
v___y_2810_ = _res.v1;
}
if (v___y_2810_ == 0)
{
lean_object* v_mvarId_2811_; lean_object* v_fvarId_2812_; lean_object* v___x_2814_; uint8_t v_isShared_2815_; uint8_t v_isSharedCheck_2852_; 
v_mvarId_2811_ = lean_ctor_get(v_snd_2799_, 0);
v_fvarId_2812_ = lean_ctor_get(v_snd_2799_, 1);
v_isSharedCheck_2852_ = !lean_is_exclusive(v_snd_2799_);
if (v_isSharedCheck_2852_ == 0)
{
v___x_2814_ = v_snd_2799_;
v_isShared_2815_ = v_isSharedCheck_2852_;
goto v_resetjp_2813_;
}
else
{
lean_inc(v_fvarId_2812_);
lean_inc(v_mvarId_2811_);
lean_dec(v_snd_2799_);
v___x_2814_ = lean_box(0);
v_isShared_2815_ = v_isSharedCheck_2852_;
goto v_resetjp_2813_;
}
v_resetjp_2813_:
{
lean_object* v___y_2816_; uint8_t v___y_2817_; 
lean_inc(v_mvarId_2811_);
{
struct lean_results_1 _res = l_Lean_Meta_simpIfTarget(v_mvarId_2811_, v___x_2808_, v_useNewSemantics_2781_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_);
v___y_2816_ = _res.v0;
v___y_2817_ = _res.v1;
}
if (v___y_2817_ == 0)
{
uint8_t v___x_2832_; 
v___x_2832_ = l_Lean_instBEqMVarId_beq(v_mvarId_2803_, v___y_2809_);
lean_dec(v_mvarId_2803_);
if (v___x_2832_ == 0)
{
lean_dec(v_mvarId_2811_);
goto v___jp_2818_;
}
else
{
uint8_t v___x_2833_; 
v___x_2833_ = l_Lean_instBEqMVarId_beq(v_mvarId_2811_, v___y_2816_);
lean_dec(v_mvarId_2811_);
if (v___x_2833_ == 0)
{
goto v___jp_2818_;
}
else
{
lean_object* v_toCold_2834_; lean_object* v_options_2835_; uint8_t v_hasTrace_2836_; 
lean_del_object(v___x_2814_);
lean_dec(v_fvarId_2812_);
lean_del_object(v___x_2806_);
lean_dec(v_fvarId_2804_);
lean_del_object(v___x_2801_);
lean_del_object(v___x_2796_);
v_toCold_2834_ = lean_ctor_get(v___y_2784_, 0);
v_options_2835_ = lean_ctor_get(v_toCold_2834_, 2);
v_hasTrace_2836_ = lean_ctor_get_uint8(v_options_2835_, sizeof(void*)*1);
if (v_hasTrace_2836_ == 0)
{
lean_dec(v___y_2816_);
lean_dec(v___y_2809_);
goto v___jp_2787_;
}
else
{
lean_object* v_inheritedTraceOptions_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; uint8_t v___x_2840_; 
v_inheritedTraceOptions_2837_ = lean_ctor_get(v_toCold_2834_, 11);
v___x_2838_ = ((lean_object*)(l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__1));
v___x_2839_ = lean_obj_once(&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__2, &l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__2_once, _init_l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__2);
v___x_2840_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2837_, v_options_2835_, v___x_2839_);
if (v___x_2840_ == 0)
{
lean_dec(v___y_2816_);
lean_dec(v___y_2809_);
goto v___jp_2787_;
}
else
{
lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___y_2848_; uint8_t v___y_2849_; 
v___x_2841_ = lean_obj_once(&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__4, &l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__4_once, _init_l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__4);
v___x_2842_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2842_, 0, v___y_2809_);
v___x_2843_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2843_, 0, v___x_2841_);
lean_ctor_set(v___x_2843_, 1, v___x_2842_);
v___x_2844_ = lean_obj_once(&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__6, &l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__6_once, _init_l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__6);
v___x_2845_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2845_, 0, v___x_2843_);
lean_ctor_set(v___x_2845_, 1, v___x_2844_);
v___x_2846_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2846_, 0, v___y_2816_);
v___x_2847_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2847_, 0, v___x_2845_);
lean_ctor_set(v___x_2847_, 1, v___x_2846_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0(v___x_2838_, v___x_2847_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_);
v___y_2848_ = _res.v0;
v___y_2849_ = _res.v1;
}
if (v___y_2849_ == 0)
{
lean_dec(v___y_2848_);
goto v___jp_2787_;
}
else
{
uint8_t v_tag_2850_; 
v_tag_2850_ = 1;
struct lean_results_1 _res = {v___y_2848_, v_tag_2850_};
return _res;
}
}
}
}
}
v___jp_2818_:
{
lean_object* v___x_2820_; 
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 1, v_fvarId_2804_);
lean_ctor_set(v___x_2814_, 0, v___y_2809_);
v___x_2820_ = v___x_2814_;
goto v_reusejp_2819_;
}
else
{
lean_object* v_reuseFailAlloc_2831_; 
v_reuseFailAlloc_2831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2831_, 0, v___y_2809_);
lean_ctor_set(v_reuseFailAlloc_2831_, 1, v_fvarId_2804_);
v___x_2820_ = v_reuseFailAlloc_2831_;
goto v_reusejp_2819_;
}
v_reusejp_2819_:
{
lean_object* v___x_2822_; 
if (v_isShared_2807_ == 0)
{
lean_ctor_set(v___x_2806_, 1, v_fvarId_2812_);
lean_ctor_set(v___x_2806_, 0, v___y_2816_);
v___x_2822_ = v___x_2806_;
goto v_reusejp_2821_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v___y_2816_);
lean_ctor_set(v_reuseFailAlloc_2830_, 1, v_fvarId_2812_);
v___x_2822_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2821_;
}
v_reusejp_2821_:
{
lean_object* v___x_2824_; 
if (v_isShared_2802_ == 0)
{
lean_ctor_set(v___x_2801_, 1, v___x_2822_);
lean_ctor_set(v___x_2801_, 0, v___x_2820_);
v___x_2824_ = v___x_2801_;
goto v_reusejp_2823_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v___x_2820_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v___x_2822_);
v___x_2824_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2823_;
}
v_reusejp_2823_:
{
lean_object* v___x_2826_; 
if (v_isShared_2797_ == 0)
{
lean_ctor_set(v___x_2796_, 0, v___x_2824_);
v___x_2826_ = v___x_2796_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2828_; 
v_reuseFailAlloc_2828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2828_, 0, v___x_2824_);
v___x_2826_ = v_reuseFailAlloc_2828_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
uint8_t v_tag_2827_; 
v_tag_2827_ = 0;
struct lean_results_1 _res = {v___x_2826_, v_tag_2827_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2851_; 
lean_del_object(v___x_2814_);
lean_dec(v_fvarId_2812_);
lean_dec(v_mvarId_2811_);
lean_dec(v___y_2809_);
lean_del_object(v___x_2806_);
lean_dec(v_fvarId_2804_);
lean_dec(v_mvarId_2803_);
lean_del_object(v___x_2801_);
lean_del_object(v___x_2796_);
v_tag_2851_ = 1;
struct lean_results_1 _res = {v___y_2816_, v_tag_2851_};
return _res;
}
}
}
else
{
uint8_t v_tag_2853_; 
lean_del_object(v___x_2806_);
lean_dec(v_fvarId_2804_);
lean_dec(v_mvarId_2803_);
lean_del_object(v___x_2801_);
lean_dec(v_snd_2799_);
lean_del_object(v___x_2796_);
v_tag_2853_ = 1;
struct lean_results_1 _res = {v___y_2809_, v_tag_2853_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2857_; uint8_t v_tag_2858_; 
lean_dec(v___y_2792_);
v___x_2857_ = lean_box(0);
v_tag_2858_ = 0;
struct lean_results_1 _res = {v___x_2857_, v_tag_2858_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2792_, v___y_2793_};
return _res;
}
}
else
{
uint8_t v_tag_2859_; 
lean_dec(v_hName_x3f_2780_);
lean_dec(v_mvarId_2779_);
v_tag_2859_ = 1;
struct lean_results_1 _res = {v___y_2790_, v_tag_2859_};
return _res;
}
v___jp_2787_:
{
lean_object* v___x_2788_; uint8_t v_tag_2789_; 
v___x_2788_ = lean_box(0);
v_tag_2789_ = 0;
struct lean_results_1 _res = {v___x_2788_, v_tag_2789_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitIfTarget_x3f___lam__0___boxed(lean_object* v_mvarId_2860_, lean_object* v_hName_x3f_2861_, lean_object* v_useNewSemantics_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_){
_start:
{
uint8_t v_useNewSemantics_boxed_2868_; lean_object* v_res_2869_; 
v_useNewSemantics_boxed_2868_ = lean_unbox(v_useNewSemantics_2862_);
{
struct lean_results_1 _res = l_Lean_Meta_splitIfTarget_x3f___lam__0(v_mvarId_2860_, v_hName_x3f_2861_, v_useNewSemantics_boxed_2868_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_);
v_res_2869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2869_, 0, _res.v0);
}
lean_dec(v___y_2866_);
lean_dec_ref(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec_ref(v___y_2863_);
return v_res_2869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitIfTarget_x3f(lean_object* v_mvarId_2870_, lean_object* v_hName_x3f_2871_, uint8_t v_useNewSemantics_2872_, lean_object* v_a_2873_, lean_object* v_a_2874_, lean_object* v_a_2875_, lean_object* v_a_2876_){
_start:
{
lean_object* v___x_2878_; lean_object* v___f_2879_; 
v___x_2878_ = lean_box(v_useNewSemantics_2872_);
v___f_2879_ = lean_alloc_closure((void*)(l_Lean_Meta_splitIfTarget_x3f___lam__0___boxed), 8, 3);
lean_closure_set(v___f_2879_, 0, v_mvarId_2870_);
lean_closure_set(v___f_2879_, 1, v_hName_x3f_2871_);
lean_closure_set(v___f_2879_, 2, v___x_2878_);
return l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0___redArg(v___f_2879_, v_a_2873_, v_a_2874_, v_a_2875_, v_a_2876_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitIfTarget_x3f___boxed(lean_object* v_mvarId_2882_, lean_object* v_hName_x3f_2883_, lean_object* v_useNewSemantics_2884_, lean_object* v_a_2885_, lean_object* v_a_2886_, lean_object* v_a_2887_, lean_object* v_a_2888_, lean_object* v_a_2889_){
_start:
{
uint8_t v_useNewSemantics_boxed_2890_; lean_object* v_res_2891_; 
v_useNewSemantics_boxed_2890_ = lean_unbox(v_useNewSemantics_2884_);
{
struct lean_results_1 _res = l_Lean_Meta_splitIfTarget_x3f(v_mvarId_2882_, v_hName_x3f_2883_, v_useNewSemantics_boxed_2890_, v_a_2885_, v_a_2886_, v_a_2887_, v_a_2888_);
v_res_2891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2891_, 0, _res.v0);
}
lean_dec(v_a_2888_);
lean_dec_ref(v_a_2887_);
lean_dec(v_a_2886_);
lean_dec_ref(v_a_2885_);
return v_res_2891_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitIfLocalDecl_x3f___lam__0(lean_object* v___x_2892_, lean_object* v_mvarId_2893_, lean_object* v_hName_x3f_2894_, lean_object* v_fvarId_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_){
_start:
{
lean_object* v___x_2904_; 
v___x_2904_ = lean_infer_type(v___x_2892_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
if (lean_ptr_tag(v___x_2904_) == 0)
{
lean_object* v_a_2905_; lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2977_; 
v_a_2905_ = lean_ctor_get(v___x_2904_, 0);
v_isSharedCheck_2977_ = !lean_is_exclusive(v___x_2904_);
if (v_isSharedCheck_2977_ == 0)
{
v___x_2907_ = v___x_2904_;
v_isShared_2908_ = v_isSharedCheck_2977_;
goto v_resetjp_2906_;
}
else
{
lean_inc(v_a_2905_);
lean_dec(v___x_2904_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2977_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v___y_2909_; uint8_t v___y_2910_; 
{
struct lean_results_1 _res = l_Lean_Meta_SplitIf_splitIfAt_x3f(v_mvarId_2893_, v_a_2905_, v_hName_x3f_2894_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_2909_ = _res.v0;
v___y_2910_ = _res.v1;
}
if (v___y_2910_ == 0)
{
if (lean_obj_tag(v___y_2909_) == 1)
{
lean_object* v_val_2911_; lean_object* v___x_2913_; uint8_t v_isShared_2914_; uint8_t v_isSharedCheck_2973_; 
v_val_2911_ = lean_ctor_get(v___y_2909_, 0);
v_isSharedCheck_2973_ = !lean_is_exclusive(v___y_2909_);
if (v_isSharedCheck_2973_ == 0)
{
v___x_2913_ = v___y_2909_;
v_isShared_2914_ = v_isSharedCheck_2973_;
goto v_resetjp_2912_;
}
else
{
lean_inc(v_val_2911_);
lean_dec(v___y_2909_);
v___x_2913_ = lean_box(0);
v_isShared_2914_ = v_isSharedCheck_2973_;
goto v_resetjp_2912_;
}
v_resetjp_2912_:
{
lean_object* v_fst_2915_; lean_object* v_snd_2916_; lean_object* v___x_2918_; uint8_t v_isShared_2919_; uint8_t v_isSharedCheck_2972_; 
v_fst_2915_ = lean_ctor_get(v_val_2911_, 0);
v_snd_2916_ = lean_ctor_get(v_val_2911_, 1);
v_isSharedCheck_2972_ = !lean_is_exclusive(v_val_2911_);
if (v_isSharedCheck_2972_ == 0)
{
v___x_2918_ = v_val_2911_;
v_isShared_2919_ = v_isSharedCheck_2972_;
goto v_resetjp_2917_;
}
else
{
lean_inc(v_snd_2916_);
lean_inc(v_fst_2915_);
lean_dec(v_val_2911_);
v___x_2918_ = lean_box(0);
v_isShared_2919_ = v_isSharedCheck_2972_;
goto v_resetjp_2917_;
}
v_resetjp_2917_:
{
lean_object* v_mvarId_2920_; lean_object* v___x_2922_; uint8_t v_isShared_2923_; uint8_t v_isSharedCheck_2970_; 
v_mvarId_2920_ = lean_ctor_get(v_fst_2915_, 0);
v_isSharedCheck_2970_ = !lean_is_exclusive(v_fst_2915_);
if (v_isSharedCheck_2970_ == 0)
{
lean_object* v_unused_2971_; 
v_unused_2971_ = lean_ctor_get(v_fst_2915_, 1);
lean_dec(v_unused_2971_);
v___x_2922_ = v_fst_2915_;
v_isShared_2923_ = v_isSharedCheck_2970_;
goto v_resetjp_2921_;
}
else
{
lean_inc(v_mvarId_2920_);
lean_dec(v_fst_2915_);
v___x_2922_ = lean_box(0);
v_isShared_2923_ = v_isSharedCheck_2970_;
goto v_resetjp_2921_;
}
v_resetjp_2921_:
{
uint8_t v___x_2924_; lean_object* v___y_2925_; uint8_t v___y_2926_; 
v___x_2924_ = 0;
lean_inc(v_fvarId_2895_);
lean_inc(v_mvarId_2920_);
{
struct lean_results_1 _res = l_Lean_Meta_simpIfLocalDecl(v_mvarId_2920_, v_fvarId_2895_, v___x_2924_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_2925_ = _res.v0;
v___y_2926_ = _res.v1;
}
if (v___y_2926_ == 0)
{
lean_object* v_mvarId_2927_; lean_object* v___x_2929_; uint8_t v_isShared_2930_; uint8_t v_isSharedCheck_2967_; 
v_mvarId_2927_ = lean_ctor_get(v_snd_2916_, 0);
v_isSharedCheck_2967_ = !lean_is_exclusive(v_snd_2916_);
if (v_isSharedCheck_2967_ == 0)
{
lean_object* v_unused_2968_; 
v_unused_2968_ = lean_ctor_get(v_snd_2916_, 1);
lean_dec(v_unused_2968_);
v___x_2929_ = v_snd_2916_;
v_isShared_2930_ = v_isSharedCheck_2967_;
goto v_resetjp_2928_;
}
else
{
lean_inc(v_mvarId_2927_);
lean_dec(v_snd_2916_);
v___x_2929_ = lean_box(0);
v_isShared_2930_ = v_isSharedCheck_2967_;
goto v_resetjp_2928_;
}
v_resetjp_2928_:
{
lean_object* v___y_2931_; uint8_t v___y_2932_; 
lean_inc(v_mvarId_2927_);
{
struct lean_results_1 _res = l_Lean_Meta_simpIfLocalDecl(v_mvarId_2927_, v_fvarId_2895_, v___x_2924_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_2931_ = _res.v0;
v___y_2932_ = _res.v1;
}
if (v___y_2932_ == 0)
{
uint8_t v___x_2941_; 
v___x_2941_ = l_Lean_instBEqMVarId_beq(v_mvarId_2920_, v___y_2925_);
lean_dec(v_mvarId_2920_);
if (v___x_2941_ == 0)
{
lean_del_object(v___x_2929_);
lean_dec(v_mvarId_2927_);
lean_del_object(v___x_2922_);
lean_del_object(v___x_2907_);
goto v___jp_2933_;
}
else
{
uint8_t v___x_2942_; 
v___x_2942_ = l_Lean_instBEqMVarId_beq(v_mvarId_2927_, v___y_2931_);
lean_dec(v_mvarId_2927_);
if (v___x_2942_ == 0)
{
lean_del_object(v___x_2929_);
lean_del_object(v___x_2922_);
lean_del_object(v___x_2907_);
goto v___jp_2933_;
}
else
{
lean_object* v_toCold_2943_; lean_object* v_options_2944_; uint8_t v_hasTrace_2945_; 
lean_del_object(v___x_2918_);
lean_del_object(v___x_2913_);
v_toCold_2943_ = lean_ctor_get(v___y_2898_, 0);
v_options_2944_ = lean_ctor_get(v_toCold_2943_, 2);
v_hasTrace_2945_ = lean_ctor_get_uint8(v_options_2944_, sizeof(void*)*1);
if (v_hasTrace_2945_ == 0)
{
lean_dec(v___y_2931_);
lean_del_object(v___x_2929_);
lean_dec(v___y_2925_);
lean_del_object(v___x_2922_);
lean_del_object(v___x_2907_);
goto v___jp_2901_;
}
else
{
lean_object* v_inheritedTraceOptions_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; uint8_t v___x_2949_; 
v_inheritedTraceOptions_2946_ = lean_ctor_get(v_toCold_2943_, 11);
v___x_2947_ = ((lean_object*)(l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__1));
v___x_2948_ = lean_obj_once(&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__2, &l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__2_once, _init_l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__2);
v___x_2949_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2946_, v_options_2944_, v___x_2948_);
if (v___x_2949_ == 0)
{
lean_dec(v___y_2931_);
lean_del_object(v___x_2929_);
lean_dec(v___y_2925_);
lean_del_object(v___x_2922_);
lean_del_object(v___x_2907_);
goto v___jp_2901_;
}
else
{
lean_object* v___x_2950_; lean_object* v___x_2952_; 
v___x_2950_ = lean_obj_once(&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__4, &l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__4_once, _init_l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__4);
if (v_isShared_2908_ == 0)
{
lean_ctor_set_tag(v___x_2907_, 2);
lean_ctor_set(v___x_2907_, 0, v___y_2925_);
v___x_2952_ = v___x_2907_;
goto v_reusejp_2951_;
}
else
{
lean_object* v_reuseFailAlloc_2965_; 
v_reuseFailAlloc_2965_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2965_, 0, v___y_2925_);
v___x_2952_ = v_reuseFailAlloc_2965_;
goto v_reusejp_2951_;
}
v_reusejp_2951_:
{
lean_object* v___x_2954_; 
if (v_isShared_2930_ == 0)
{
lean_ctor_set_tag(v___x_2929_, 8);
lean_ctor_set(v___x_2929_, 1, v___x_2952_);
lean_ctor_set(v___x_2929_, 0, v___x_2950_);
v___x_2954_ = v___x_2929_;
goto v_reusejp_2953_;
}
else
{
lean_object* v_reuseFailAlloc_2964_; 
v_reuseFailAlloc_2964_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2964_, 0, v___x_2950_);
lean_ctor_set(v_reuseFailAlloc_2964_, 1, v___x_2952_);
v___x_2954_ = v_reuseFailAlloc_2964_;
goto v_reusejp_2953_;
}
v_reusejp_2953_:
{
lean_object* v___x_2955_; lean_object* v___x_2957_; 
v___x_2955_ = lean_obj_once(&l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__6, &l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__6_once, _init_l_Lean_Meta_splitIfTarget_x3f___lam__0___closed__6);
if (v_isShared_2923_ == 0)
{
lean_ctor_set_tag(v___x_2922_, 8);
lean_ctor_set(v___x_2922_, 1, v___x_2955_);
lean_ctor_set(v___x_2922_, 0, v___x_2954_);
v___x_2957_ = v___x_2922_;
goto v_reusejp_2956_;
}
else
{
lean_object* v_reuseFailAlloc_2963_; 
v_reuseFailAlloc_2963_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2963_, 0, v___x_2954_);
lean_ctor_set(v_reuseFailAlloc_2963_, 1, v___x_2955_);
v___x_2957_ = v_reuseFailAlloc_2963_;
goto v_reusejp_2956_;
}
v_reusejp_2956_:
{
lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___y_2960_; uint8_t v___y_2961_; 
v___x_2958_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2958_, 0, v___y_2931_);
v___x_2959_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2957_);
lean_ctor_set(v___x_2959_, 1, v___x_2958_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_findSplit_x3f_find_x3f_spec__0(v___x_2947_, v___x_2959_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_);
v___y_2960_ = _res.v0;
v___y_2961_ = _res.v1;
}
if (v___y_2961_ == 0)
{
lean_dec(v___y_2960_);
goto v___jp_2901_;
}
else
{
uint8_t v_tag_2962_; 
v_tag_2962_ = 1;
struct lean_results_1 _res = {v___y_2960_, v_tag_2962_};
return _res;
}
}
}
}
}
}
}
}
v___jp_2933_:
{
lean_object* v___x_2935_; 
if (v_isShared_2919_ == 0)
{
lean_ctor_set(v___x_2918_, 1, v___y_2931_);
lean_ctor_set(v___x_2918_, 0, v___y_2925_);
v___x_2935_ = v___x_2918_;
goto v_reusejp_2934_;
}
else
{
lean_object* v_reuseFailAlloc_2940_; 
v_reuseFailAlloc_2940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2940_, 0, v___y_2925_);
lean_ctor_set(v_reuseFailAlloc_2940_, 1, v___y_2931_);
v___x_2935_ = v_reuseFailAlloc_2940_;
goto v_reusejp_2934_;
}
v_reusejp_2934_:
{
lean_object* v___x_2937_; 
if (v_isShared_2914_ == 0)
{
lean_ctor_set(v___x_2913_, 0, v___x_2935_);
v___x_2937_ = v___x_2913_;
goto v_reusejp_2936_;
}
else
{
lean_object* v_reuseFailAlloc_2939_; 
v_reuseFailAlloc_2939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2939_, 0, v___x_2935_);
v___x_2937_ = v_reuseFailAlloc_2939_;
goto v_reusejp_2936_;
}
v_reusejp_2936_:
{
uint8_t v_tag_2938_; 
v_tag_2938_ = 0;
struct lean_results_1 _res = {v___x_2937_, v_tag_2938_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2966_; 
lean_del_object(v___x_2929_);
lean_dec(v_mvarId_2927_);
lean_dec(v___y_2925_);
lean_del_object(v___x_2922_);
lean_dec(v_mvarId_2920_);
lean_del_object(v___x_2918_);
lean_del_object(v___x_2913_);
lean_del_object(v___x_2907_);
v_tag_2966_ = 1;
struct lean_results_1 _res = {v___y_2931_, v_tag_2966_};
return _res;
}
}
}
else
{
uint8_t v_tag_2969_; 
lean_del_object(v___x_2922_);
lean_dec(v_mvarId_2920_);
lean_del_object(v___x_2918_);
lean_dec(v_snd_2916_);
lean_del_object(v___x_2913_);
lean_del_object(v___x_2907_);
lean_dec(v_fvarId_2895_);
v_tag_2969_ = 1;
struct lean_results_1 _res = {v___y_2925_, v_tag_2969_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2974_; uint8_t v_tag_2975_; 
lean_dec(v___y_2909_);
lean_del_object(v___x_2907_);
lean_dec(v_fvarId_2895_);
v___x_2974_ = lean_box(0);
v_tag_2975_ = 0;
struct lean_results_1 _res = {v___x_2974_, v_tag_2975_};
return _res;
}
}
else
{
uint8_t v_tag_2976_; 
lean_del_object(v___x_2907_);
lean_dec(v_fvarId_2895_);
v_tag_2976_ = 1;
struct lean_results_1 _res = {v___y_2909_, v_tag_2976_};
return _res;
}
}
}
else
{
lean_object* v_a_2978_; uint8_t v_tag_2979_; 
lean_dec(v_fvarId_2895_);
lean_dec(v_hName_x3f_2894_);
lean_dec(v_mvarId_2893_);
v_a_2978_ = lean_ctor_get(v___x_2904_, 0);
lean_inc(v_a_2978_);
lean_dec_ref_known(v___x_2904_, 1);
v_tag_2979_ = 1;
struct lean_results_1 _res = {v_a_2978_, v_tag_2979_};
return _res;
}
v___jp_2901_:
{
lean_object* v___x_2902_; uint8_t v_tag_2903_; 
v___x_2902_ = lean_box(0);
v_tag_2903_ = 0;
struct lean_results_1 _res = {v___x_2902_, v_tag_2903_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitIfLocalDecl_x3f___lam__0___boxed(lean_object* v___x_2980_, lean_object* v_mvarId_2981_, lean_object* v_hName_x3f_2982_, lean_object* v_fvarId_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_){
_start:
{
lean_object* v_res_2989_; 
{
struct lean_results_1 _res = l_Lean_Meta_splitIfLocalDecl_x3f___lam__0(v___x_2980_, v_mvarId_2981_, v_hName_x3f_2982_, v_fvarId_2983_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
v_res_2989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2989_, 0, _res.v0);
}
lean_dec(v___y_2987_);
lean_dec_ref(v___y_2986_);
lean_dec(v___y_2985_);
lean_dec_ref(v___y_2984_);
return v_res_2989_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitIfLocalDecl_x3f(lean_object* v_mvarId_2990_, lean_object* v_fvarId_2991_, lean_object* v_hName_x3f_2992_, lean_object* v_a_2993_, lean_object* v_a_2994_, lean_object* v_a_2995_, lean_object* v_a_2996_){
_start:
{
lean_object* v___x_2998_; lean_object* v___f_2999_; lean_object* v___x_3000_; 
lean_inc(v_fvarId_2991_);
v___x_2998_ = l_Lean_mkFVar(v_fvarId_2991_);
lean_inc(v_mvarId_2990_);
v___f_2999_ = lean_alloc_closure((void*)(l_Lean_Meta_splitIfLocalDecl_x3f___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2999_, 0, v___x_2998_);
lean_closure_set(v___f_2999_, 1, v_mvarId_2990_);
lean_closure_set(v___f_2999_, 2, v_hName_x3f_2992_);
lean_closure_set(v___f_2999_, 3, v_fvarId_2991_);
v___x_3000_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_SplitIf_splitIfAt_x3f_spec__0___boxed), 8, 3);
lean_closure_set(v___x_3000_, 0, lean_box(0));
lean_closure_set(v___x_3000_, 1, v_mvarId_2990_);
lean_closure_set(v___x_3000_, 2, v___f_2999_);
return l_Lean_commitWhenSome_x3f___at___00Lean_Meta_splitIfTarget_x3f_spec__0___redArg(v___x_3000_, v_a_2993_, v_a_2994_, v_a_2995_, v_a_2996_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitIfLocalDecl_x3f___boxed(lean_object* v_mvarId_3003_, lean_object* v_fvarId_3004_, lean_object* v_hName_x3f_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_, lean_object* v_a_3008_, lean_object* v_a_3009_, lean_object* v_a_3010_){
_start:
{
lean_object* v_res_3011_; 
{
struct lean_results_1 _res = l_Lean_Meta_splitIfLocalDecl_x3f(v_mvarId_3003_, v_fvarId_3004_, v_hName_x3f_3005_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_);
v_res_3011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3011_, 0, _res.v0);
}
lean_dec(v_a_3009_);
lean_dec_ref(v_a_3008_);
lean_dec(v_a_3007_);
lean_dec_ref(v_a_3006_);
return v_res_3011_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; 
v___x_3032_ = lean_unsigned_to_nat(3526097586u);
v___x_3033_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_));
v___x_3034_ = l_Lean_Name_num___override(v___x_3033_, v___x_3032_);
return v___x_3034_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; 
v___x_3036_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_));
v___x_3037_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_);
v___x_3038_ = l_Lean_Name_str___override(v___x_3037_, v___x_3036_);
return v___x_3038_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; 
v___x_3040_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_));
v___x_3041_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_);
v___x_3042_ = l_Lean_Name_str___override(v___x_3041_, v___x_3040_);
return v___x_3042_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; 
v___x_3043_ = lean_unsigned_to_nat(2u);
v___x_3044_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_);
v___x_3045_ = l_Lean_Name_num___override(v___x_3044_, v___x_3043_);
return v___x_3045_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3047_; uint8_t v___x_3048_; lean_object* v___x_3049_; 
v___x_3047_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_SplitIf_discharge_x3f___closed__9));
v___x_3048_ = 0;
v___x_3049_ = lean_obj_once(&l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_3047_, v___x_3048_, v___x_3049_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2____boxed(lean_object* v_a_3052_){
_start:
{
lean_object* v_res_3053_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2_();
v_res_3053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3053_, 0, _res.v0);
}
return v_res_3053_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Cases(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_SplitIf(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_4163081528____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_backward_split = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_backward_split);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_SplitIf_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_SplitIf_3526097586____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_SplitIf(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Cases(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_SplitIf(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_SplitIf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_SplitIf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_SplitIf(builtin);
}
#ifdef __cplusplus
}
#endif
