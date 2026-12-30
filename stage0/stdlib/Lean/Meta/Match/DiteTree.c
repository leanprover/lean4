// Lean compiler output
// Module: Lean.Meta.Match.DiteTree
// Imports: public import Lean.Meta.Basic import Lean.Meta.Tactic.Contradiction import Lean.Meta.Tactic.Subst import Lean.Meta.Tactic.Refl import Lean.Meta.Tactic.Replace import Lean.Meta.Tactic.Simp.Rewrite import Lean.Meta.Match.Value import Lean.Util.ForEachExpr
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
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
uint8_t l_Lean_Meta_Simp_isEqnThmHypothesis(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_normMatchValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_normLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Meta_whnfCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_get(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_substCore(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_modifyTargetEqLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVar(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
uint8_t l_Lean_Expr_containsFVar(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqNDRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkGenDiseqFalseProof_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFalseElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Float"};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 69, 114, 85, 163, 177, 220, 67)}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Float32"};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 232, 182, 48, 64, 193, 160, 231)}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__3 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__0 = (const lean_object*)&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__1;
static lean_once_cell_t l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__2;
static lean_once_cell_t l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_instInhabitedNode;
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0_spec__1(lean_object*);
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Std.Data.DHashMap.Internal.AssocList.Basic"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__0_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DHashMap.Internal.AssocList.get!"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__1 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__1_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "key is not present in hash table"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__2 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__2_value;
static lean_once_cell_t l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ndrec_symm"};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 160, 179, 99, 219, 64, 47, 167)}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3;
static const lean_string_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__5 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "dite_ndrec_symm_eq"};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__6 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(194, 73, 54, 171, 152, 243, 9, 82)}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__7 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_whnfCore___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Match_splitDiteTree___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "equality expected"};
static const lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Match_splitDiteTree___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1;
static const lean_array_object l_Lean_Meta_Match_splitDiteTree___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Match_splitDiteTree___lam__0___closed__2_value;
static const lean_string_object l_Lean_Meta_Match_splitDiteTree___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "`dite (x = v) (Eq.ndrec_symm m) e` expected"};
static const lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_Match_splitDiteTree___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_splitDiteTree___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_splitDiteTree(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(lean_object* v_v_1_){
_start:
{
uint8_t v___x_2_; 
v___x_2_ = l_Lean_Expr_hasFVar(v_v_1_);
if (v___x_2_ == 0)
{
uint8_t v___x_3_; 
v___x_3_ = l_Lean_Expr_hasLooseBVars(v_v_1_);
if (v___x_3_ == 0)
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_v_1_);
if (v___x_4_ == 0)
{
uint8_t v___x_5_; 
v___x_5_ = 1;
return v___x_5_;
}
else
{
return v___x_3_;
}
}
else
{
return v___x_2_;
}
}
else
{
uint8_t v___x_6_; 
v___x_6_ = 0;
return v___x_6_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue___boxed(lean_object* v_v_7_){
_start:
{
uint8_t v_res_8_; lean_object* v_r_9_; 
v_res_8_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(v_v_7_);
lean_dec_ref(v_v_7_);
v_r_9_ = lean_box(v_res_8_);
return v_r_9_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0(lean_object* v_x_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_){
_start:
{
lean_object* v___y_16_; uint8_t v___y_17_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_x_10_, v___y_11_, v___y_13_, v___y_14_);
v___y_16_ = _res.v0;
v___y_17_ = _res.v1;
}
if (v___y_17_ == 0)
{
lean_object* v___x_18_; 
v___x_18_ = lean_whnf(v___y_16_, v___y_11_, v___y_12_, v___y_13_, v___y_14_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_18_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_18_);
lean_dec_ref(v___x_18_);
return _res;
}
else
{
struct lean_results_1 _res = {v___y_16_, v___y_17_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0___boxed(lean_object* v_x_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0(v_x_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(lean_object* v_x_32_, lean_object* v_v_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v___y_46_; lean_object* v___x_59_; uint8_t v_transparency_60_; uint8_t v___x_61_; uint8_t v___x_62_; 
v___x_59_ = l_Lean_Meta_Context_config(v_a_34_);
v_transparency_60_ = lean_ctor_get_uint8(v___x_59_, 9);
lean_dec_ref(v___x_59_);
v___x_61_ = 5;
v___x_62_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_60_, v___x_61_);
if (v___x_62_ == 0)
{
lean_object* v_keyedConfig_63_; uint8_t v_trackZetaDelta_64_; lean_object* v_zetaDeltaSet_65_; lean_object* v_lctx_66_; lean_object* v_localInstances_67_; lean_object* v_defEqCtx_x3f_68_; lean_object* v_synthPendingDepth_69_; lean_object* v_customCanUnfoldPredicate_x3f_70_; uint8_t v_univApprox_71_; uint8_t v_inTypeClassResolution_72_; uint8_t v_cacheInferType_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v_keyedConfig_63_ = lean_ctor_get(v_a_34_, 0);
v_trackZetaDelta_64_ = lean_ctor_get_uint8(v_a_34_, sizeof(void*)*7);
v_zetaDeltaSet_65_ = lean_ctor_get(v_a_34_, 1);
v_lctx_66_ = lean_ctor_get(v_a_34_, 2);
v_localInstances_67_ = lean_ctor_get(v_a_34_, 3);
v_defEqCtx_x3f_68_ = lean_ctor_get(v_a_34_, 4);
v_synthPendingDepth_69_ = lean_ctor_get(v_a_34_, 5);
v_customCanUnfoldPredicate_x3f_70_ = lean_ctor_get(v_a_34_, 6);
v_univApprox_71_ = lean_ctor_get_uint8(v_a_34_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_72_ = lean_ctor_get_uint8(v_a_34_, sizeof(void*)*7 + 2);
v_cacheInferType_73_ = lean_ctor_get_uint8(v_a_34_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_63_);
v___x_74_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_61_, v_keyedConfig_63_);
lean_inc(v_customCanUnfoldPredicate_x3f_70_);
lean_inc(v_synthPendingDepth_69_);
lean_inc(v_defEqCtx_x3f_68_);
lean_inc_ref(v_localInstances_67_);
lean_inc_ref(v_lctx_66_);
lean_inc(v_zetaDeltaSet_65_);
v___x_75_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_75_, 0, v___x_74_);
lean_ctor_set(v___x_75_, 1, v_zetaDeltaSet_65_);
lean_ctor_set(v___x_75_, 2, v_lctx_66_);
lean_ctor_set(v___x_75_, 3, v_localInstances_67_);
lean_ctor_set(v___x_75_, 4, v_defEqCtx_x3f_68_);
lean_ctor_set(v___x_75_, 5, v_synthPendingDepth_69_);
lean_ctor_set(v___x_75_, 6, v_customCanUnfoldPredicate_x3f_70_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*7, v_trackZetaDelta_64_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*7 + 1, v_univApprox_71_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*7 + 2, v_inTypeClassResolution_72_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*7 + 3, v_cacheInferType_73_);
lean_inc(v_x_32_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0(v_x_32_, v___x_75_, v_a_35_, v_a_36_, v_a_37_);
v___x_76_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_76_, 0, _res.v0);
}
lean_dec_ref_known(v___x_75_, 7);
v___y_46_ = v___x_76_;
goto v___jp_45_;
}
else
{
lean_object* v___x_77_; 
lean_inc(v_x_32_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0(v_x_32_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
v___x_77_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_77_, 0, _res.v0);
}
v___y_46_ = v___x_77_;
goto v___jp_45_;
}
v___jp_39_:
{
lean_object* v___y_40_; uint8_t v___y_41_; 
{
struct lean_results_1 _res = l_Lean_Meta_normMatchValue(v_v_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
v___y_40_ = _res.v0;
v___y_41_ = _res.v1;
}
if (v___y_41_ == 0)
{
lean_object* v___x_42_; uint8_t v_tag_43_; 
v___x_42_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_42_, 0, v_x_32_);
lean_ctor_set(v___x_42_, 1, v___y_40_);
v_tag_43_ = 0;
struct lean_results_1 _res = {v___x_42_, v_tag_43_};
return _res;
}
else
{
uint8_t v_tag_44_; 
lean_dec(v_x_32_);
v_tag_44_ = 1;
struct lean_results_1 _res = {v___y_40_, v_tag_44_};
return _res;
}
}
v___jp_45_:
{
if (lean_ptr_tag(v___y_46_) == 0)
{
lean_object* v_a_47_; lean_object* v___x_48_; uint8_t v___x_49_; 
v_a_47_ = lean_ctor_get(v___y_46_, 0);
lean_inc(v_a_47_);
lean_dec_ref_known(v___y_46_, 1);
v___x_48_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__1));
v___x_49_ = l_Lean_Expr_isConstOf(v_a_47_, v___x_48_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; uint8_t v___x_51_; 
v___x_50_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__3));
v___x_51_ = l_Lean_Expr_isConstOf(v_a_47_, v___x_50_);
lean_dec(v_a_47_);
if (v___x_51_ == 0)
{
lean_object* v___y_52_; uint8_t v___y_53_; 
{
struct lean_results_1 _res = l_Lean_Meta_normLitValue(v_v_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
v___y_52_ = _res.v0;
v___y_53_ = _res.v1;
}
if (v___y_53_ == 0)
{
lean_object* v___x_54_; uint8_t v_tag_55_; 
v___x_54_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_54_, 0, v_x_32_);
lean_ctor_set(v___x_54_, 1, v___y_52_);
v_tag_55_ = 0;
struct lean_results_1 _res = {v___x_54_, v_tag_55_};
return _res;
}
else
{
uint8_t v_tag_56_; 
lean_dec(v_x_32_);
v_tag_56_ = 1;
struct lean_results_1 _res = {v___y_52_, v_tag_56_};
return _res;
}
}
else
{
goto v___jp_39_;
}
}
else
{
lean_dec(v_a_47_);
goto v___jp_39_;
}
}
else
{
lean_object* v_a_57_; uint8_t v_tag_58_; 
lean_dec_ref(v_v_33_);
lean_dec(v_x_32_);
v_a_57_ = lean_ctor_get(v___y_46_, 0);
lean_inc(v_a_57_);
lean_dec_ref_known(v___y_46_, 1);
v_tag_58_ = 1;
struct lean_results_1 _res = {v_a_57_, v_tag_58_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___boxed(lean_object* v_x_78_, lean_object* v_v_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_){
_start:
{
lean_object* v_res_85_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(v_x_78_, v_v_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_);
v_res_85_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_85_, 0, _res.v0);
}
lean_dec(v_a_83_);
lean_dec_ref(v_a_82_);
lean_dec(v_a_81_);
lean_dec_ref(v_a_80_);
return v_res_85_;
}
}
static lean_object* _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__1(void){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_88_ = lean_box(0);
v___x_89_ = lean_unsigned_to_nat(16u);
v___x_90_ = lean_mk_array(v___x_89_, v___x_88_);
return v___x_90_;
}
}
static lean_object* _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__2(void){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_91_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__1, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__1_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__1);
v___x_92_ = lean_unsigned_to_nat(0u);
v___x_93_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_93_, 0, v___x_92_);
lean_ctor_set(v___x_93_, 1, v___x_91_);
return v___x_93_;
}
}
static lean_object* _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3(void){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_94_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__2, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__2_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__2);
v___x_95_ = ((lean_object*)(l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__0));
v___x_96_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_96_, 0, v___x_95_);
lean_ctor_set(v___x_96_, 1, v___x_94_);
return v___x_96_;
}
}
static lean_object* _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default(void){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3);
return v___x_97_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_instInhabitedNode(void){
_start:
{
lean_object* v___x_98_; 
v___x_98_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
return v___x_98_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(lean_object* v_a_99_, lean_object* v_x_100_){
_start:
{
if (!lean_is_scalar(v_x_100_))
{
lean_object* v_key_102_; lean_object* v_tail_103_; uint8_t v___x_104_; 
v_key_102_ = lean_ctor_get(v_x_100_, 0);
v_tail_103_ = lean_ctor_get(v_x_100_, 2);
v___x_104_ = l_Lean_instBEqFVarId_beq(v_key_102_, v_a_99_);
if (v___x_104_ == 0)
{
v_x_100_ = v_tail_103_;
goto _start;
}
else
{
return v___x_104_;
}
}
else
{
uint8_t v___x_101_; 
v___x_101_ = 0;
return v___x_101_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg___boxed(lean_object* v_a_106_, lean_object* v_x_107_){
_start:
{
uint8_t v_res_108_; lean_object* v_r_109_; 
v_res_108_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(v_a_106_, v_x_107_);
lean_dec(v_x_107_);
lean_dec(v_a_106_);
v_r_109_ = lean_box(v_res_108_);
return v_r_109_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(lean_object* v_m_110_, lean_object* v_a_111_){
_start:
{
lean_object* v_buckets_112_; lean_object* v___x_113_; uint64_t v___x_114_; uint64_t v___x_115_; uint64_t v___x_116_; uint64_t v_fold_117_; uint64_t v___x_118_; uint64_t v___x_119_; uint64_t v___x_120_; size_t v___x_121_; size_t v___x_122_; size_t v___x_123_; size_t v___x_124_; size_t v___x_125_; lean_object* v___x_126_; uint8_t v___x_127_; 
v_buckets_112_ = lean_ctor_get(v_m_110_, 1);
v___x_113_ = lean_array_get_size(v_buckets_112_);
v___x_114_ = l_Lean_instHashableFVarId_hash(v_a_111_);
v___x_115_ = 32ULL;
v___x_116_ = lean_uint64_shift_right(v___x_114_, v___x_115_);
v_fold_117_ = lean_uint64_xor(v___x_114_, v___x_116_);
v___x_118_ = 16ULL;
v___x_119_ = lean_uint64_shift_right(v_fold_117_, v___x_118_);
v___x_120_ = lean_uint64_xor(v_fold_117_, v___x_119_);
v___x_121_ = lean_uint64_to_usize(v___x_120_);
v___x_122_ = lean_usize_of_nat(v___x_113_);
v___x_123_ = ((size_t)1ULL);
v___x_124_ = lean_usize_sub(v___x_122_, v___x_123_);
v___x_125_ = lean_usize_land(v___x_121_, v___x_124_);
v___x_126_ = lean_array_uget_borrowed(v_buckets_112_, v___x_125_);
v___x_127_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(v_a_111_, v___x_126_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg___boxed(lean_object* v_m_128_, lean_object* v_a_129_){
_start:
{
uint8_t v_res_130_; lean_object* v_r_131_; 
v_res_130_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_m_128_, v_a_129_);
lean_dec(v_a_129_);
lean_dec_ref(v_m_128_);
v_r_131_ = lean_box(v_res_130_);
return v_r_131_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3___redArg(lean_object* v_a_132_, lean_object* v_b_133_, lean_object* v_x_134_){
_start:
{
if (!lean_is_scalar(v_x_134_))
{
lean_object* v_key_135_; lean_object* v_value_136_; lean_object* v_tail_137_; lean_object* v___x_139_; uint8_t v_isShared_140_; uint8_t v_isSharedCheck_149_; 
v_key_135_ = lean_ctor_get(v_x_134_, 0);
v_value_136_ = lean_ctor_get(v_x_134_, 1);
v_tail_137_ = lean_ctor_get(v_x_134_, 2);
v_isSharedCheck_149_ = !lean_is_exclusive(v_x_134_);
if (v_isSharedCheck_149_ == 0)
{
v___x_139_ = v_x_134_;
v_isShared_140_ = v_isSharedCheck_149_;
goto v_resetjp_138_;
}
else
{
lean_inc(v_tail_137_);
lean_inc(v_value_136_);
lean_inc(v_key_135_);
lean_dec(v_x_134_);
v___x_139_ = lean_box(0);
v_isShared_140_ = v_isSharedCheck_149_;
goto v_resetjp_138_;
}
v_resetjp_138_:
{
uint8_t v___x_141_; 
v___x_141_ = l_Lean_instBEqFVarId_beq(v_key_135_, v_a_132_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; lean_object* v___x_144_; 
v___x_142_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3___redArg(v_a_132_, v_b_133_, v_tail_137_);
if (v_isShared_140_ == 0)
{
lean_ctor_set(v___x_139_, 2, v___x_142_);
v___x_144_ = v___x_139_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v_key_135_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_value_136_);
lean_ctor_set(v_reuseFailAlloc_145_, 2, v___x_142_);
v___x_144_ = v_reuseFailAlloc_145_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
return v___x_144_;
}
}
else
{
lean_object* v___x_147_; 
lean_dec(v_value_136_);
lean_dec(v_key_135_);
if (v_isShared_140_ == 0)
{
lean_ctor_set(v___x_139_, 1, v_b_133_);
lean_ctor_set(v___x_139_, 0, v_a_132_);
v___x_147_ = v___x_139_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v_a_132_);
lean_ctor_set(v_reuseFailAlloc_148_, 1, v_b_133_);
lean_ctor_set(v_reuseFailAlloc_148_, 2, v_tail_137_);
v___x_147_ = v_reuseFailAlloc_148_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
return v___x_147_;
}
}
}
}
else
{
lean_dec(v_b_133_);
lean_dec(v_a_132_);
return v_x_134_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_150_, lean_object* v_x_151_){
_start:
{
if (!lean_is_scalar(v_x_151_))
{
lean_object* v_key_152_; lean_object* v_value_153_; lean_object* v_tail_154_; lean_object* v___x_156_; uint8_t v_isShared_157_; uint8_t v_isSharedCheck_177_; 
v_key_152_ = lean_ctor_get(v_x_151_, 0);
v_value_153_ = lean_ctor_get(v_x_151_, 1);
v_tail_154_ = lean_ctor_get(v_x_151_, 2);
v_isSharedCheck_177_ = !lean_is_exclusive(v_x_151_);
if (v_isSharedCheck_177_ == 0)
{
v___x_156_ = v_x_151_;
v_isShared_157_ = v_isSharedCheck_177_;
goto v_resetjp_155_;
}
else
{
lean_inc(v_tail_154_);
lean_inc(v_value_153_);
lean_inc(v_key_152_);
lean_dec(v_x_151_);
v___x_156_ = lean_box(0);
v_isShared_157_ = v_isSharedCheck_177_;
goto v_resetjp_155_;
}
v_resetjp_155_:
{
lean_object* v___x_158_; uint64_t v___x_159_; uint64_t v___x_160_; uint64_t v___x_161_; uint64_t v_fold_162_; uint64_t v___x_163_; uint64_t v___x_164_; uint64_t v___x_165_; size_t v___x_166_; size_t v___x_167_; size_t v___x_168_; size_t v___x_169_; size_t v___x_170_; lean_object* v___x_171_; lean_object* v___x_173_; 
v___x_158_ = lean_array_get_size(v_x_150_);
v___x_159_ = l_Lean_instHashableFVarId_hash(v_key_152_);
v___x_160_ = 32ULL;
v___x_161_ = lean_uint64_shift_right(v___x_159_, v___x_160_);
v_fold_162_ = lean_uint64_xor(v___x_159_, v___x_161_);
v___x_163_ = 16ULL;
v___x_164_ = lean_uint64_shift_right(v_fold_162_, v___x_163_);
v___x_165_ = lean_uint64_xor(v_fold_162_, v___x_164_);
v___x_166_ = lean_uint64_to_usize(v___x_165_);
v___x_167_ = lean_usize_of_nat(v___x_158_);
v___x_168_ = ((size_t)1ULL);
v___x_169_ = lean_usize_sub(v___x_167_, v___x_168_);
v___x_170_ = lean_usize_land(v___x_166_, v___x_169_);
v___x_171_ = lean_array_uget_borrowed(v_x_150_, v___x_170_);
lean_inc(v___x_171_);
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 2, v___x_171_);
v___x_173_ = v___x_156_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v_key_152_);
lean_ctor_set(v_reuseFailAlloc_176_, 1, v_value_153_);
lean_ctor_set(v_reuseFailAlloc_176_, 2, v___x_171_);
v___x_173_ = v_reuseFailAlloc_176_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
lean_object* v___x_174_; 
v___x_174_ = lean_array_uset(v_x_150_, v___x_170_, v___x_173_);
v_x_150_ = v___x_174_;
v_x_151_ = v_tail_154_;
goto _start;
}
}
}
else
{
return v_x_150_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3___redArg(lean_object* v_i_178_, lean_object* v_source_179_, lean_object* v_target_180_){
_start:
{
lean_object* v___x_181_; uint8_t v___x_182_; 
v___x_181_ = lean_array_get_size(v_source_179_);
v___x_182_ = lean_nat_dec_lt(v_i_178_, v___x_181_);
if (v___x_182_ == 0)
{
lean_dec_ref(v_source_179_);
lean_dec(v_i_178_);
return v_target_180_;
}
else
{
lean_object* v_xs_183_; lean_object* v_es_184_; lean_object* v___x_185_; lean_object* v_source_186_; lean_object* v_target_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v_xs_183_ = lean_ensure_exclusive_array(v_source_179_);
v_es_184_ = lean_array_fget_borrowed(v_xs_183_, v_i_178_);
v___x_185_ = lean_box(0);
v_source_186_ = lean_array_fset_exclusive_no_dec(v_xs_183_, v_i_178_, v___x_185_);
v_target_187_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4___redArg(v_target_180_, v_es_184_);
v___x_188_ = lean_unsigned_to_nat(1u);
v___x_189_ = lean_nat_add(v_i_178_, v___x_188_);
lean_dec(v_i_178_);
v_i_178_ = v___x_189_;
v_source_179_ = v_source_186_;
v_target_180_ = v_target_187_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2___redArg(lean_object* v_data_191_){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v_nbuckets_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_192_ = lean_array_get_size(v_data_191_);
v___x_193_ = lean_unsigned_to_nat(2u);
v_nbuckets_194_ = lean_nat_mul(v___x_192_, v___x_193_);
v___x_195_ = lean_unsigned_to_nat(0u);
v___x_196_ = lean_box(0);
v___x_197_ = lean_mk_array(v_nbuckets_194_, v___x_196_);
v___x_198_ = lean_array_propagate_mark(v_data_191_, v___x_197_);
v___x_199_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3___redArg(v___x_195_, v_data_191_, v___x_198_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1___redArg(lean_object* v_m_200_, lean_object* v_a_201_, lean_object* v_b_202_){
_start:
{
lean_object* v_size_203_; lean_object* v_buckets_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_247_; 
v_size_203_ = lean_ctor_get(v_m_200_, 0);
v_buckets_204_ = lean_ctor_get(v_m_200_, 1);
v_isSharedCheck_247_ = !lean_is_exclusive(v_m_200_);
if (v_isSharedCheck_247_ == 0)
{
v___x_206_ = v_m_200_;
v_isShared_207_ = v_isSharedCheck_247_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_buckets_204_);
lean_inc(v_size_203_);
lean_dec(v_m_200_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_247_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
lean_object* v___x_208_; uint64_t v___x_209_; uint64_t v___x_210_; uint64_t v___x_211_; uint64_t v_fold_212_; uint64_t v___x_213_; uint64_t v___x_214_; uint64_t v___x_215_; size_t v___x_216_; size_t v___x_217_; size_t v___x_218_; size_t v___x_219_; size_t v___x_220_; lean_object* v_bkt_221_; uint8_t v___x_222_; 
v___x_208_ = lean_array_get_size(v_buckets_204_);
v___x_209_ = l_Lean_instHashableFVarId_hash(v_a_201_);
v___x_210_ = 32ULL;
v___x_211_ = lean_uint64_shift_right(v___x_209_, v___x_210_);
v_fold_212_ = lean_uint64_xor(v___x_209_, v___x_211_);
v___x_213_ = 16ULL;
v___x_214_ = lean_uint64_shift_right(v_fold_212_, v___x_213_);
v___x_215_ = lean_uint64_xor(v_fold_212_, v___x_214_);
v___x_216_ = lean_uint64_to_usize(v___x_215_);
v___x_217_ = lean_usize_of_nat(v___x_208_);
v___x_218_ = ((size_t)1ULL);
v___x_219_ = lean_usize_sub(v___x_217_, v___x_218_);
v___x_220_ = lean_usize_land(v___x_216_, v___x_219_);
v_bkt_221_ = lean_array_uget_borrowed(v_buckets_204_, v___x_220_);
v___x_222_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(v_a_201_, v_bkt_221_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; lean_object* v_size_x27_224_; lean_object* v___x_225_; lean_object* v_buckets_x27_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; uint8_t v___x_232_; 
v___x_223_ = lean_unsigned_to_nat(1u);
v_size_x27_224_ = lean_nat_add(v_size_203_, v___x_223_);
lean_dec(v_size_203_);
lean_inc(v_bkt_221_);
v___x_225_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_225_, 0, v_a_201_);
lean_ctor_set(v___x_225_, 1, v_b_202_);
lean_ctor_set(v___x_225_, 2, v_bkt_221_);
v_buckets_x27_226_ = lean_array_uset(v_buckets_204_, v___x_220_, v___x_225_);
v___x_227_ = lean_unsigned_to_nat(4u);
v___x_228_ = lean_nat_mul(v_size_x27_224_, v___x_227_);
v___x_229_ = lean_unsigned_to_nat(3u);
v___x_230_ = lean_nat_div(v___x_228_, v___x_229_);
lean_dec(v___x_228_);
v___x_231_ = lean_array_get_size(v_buckets_x27_226_);
v___x_232_ = lean_nat_dec_le(v___x_230_, v___x_231_);
lean_dec(v___x_230_);
if (v___x_232_ == 0)
{
lean_object* v_val_233_; lean_object* v___x_235_; 
v_val_233_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2___redArg(v_buckets_x27_226_);
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 1, v_val_233_);
lean_ctor_set(v___x_206_, 0, v_size_x27_224_);
v___x_235_ = v___x_206_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_size_x27_224_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v_val_233_);
v___x_235_ = v_reuseFailAlloc_236_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
return v___x_235_;
}
}
else
{
lean_object* v___x_238_; 
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 1, v_buckets_x27_226_);
lean_ctor_set(v___x_206_, 0, v_size_x27_224_);
v___x_238_ = v___x_206_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v_size_x27_224_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_buckets_x27_226_);
v___x_238_ = v_reuseFailAlloc_239_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
return v___x_238_;
}
}
}
else
{
lean_object* v___x_240_; lean_object* v_buckets_x27_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_245_; 
lean_inc(v_bkt_221_);
v___x_240_ = lean_box(0);
v_buckets_x27_241_ = lean_array_uset(v_buckets_204_, v___x_220_, v___x_240_);
v___x_242_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3___redArg(v_a_201_, v_b_202_, v_bkt_221_);
v___x_243_ = lean_array_uset(v_buckets_x27_241_, v___x_220_, v___x_242_);
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 1, v___x_243_);
v___x_245_ = v___x_206_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v_size_203_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v___x_243_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(lean_object* v_e_254_, lean_object* v_a_255_){
_start:
{
lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_263_ = l_Lean_Expr_cleanupAnnotations(v_e_254_);
v___x_264_ = l_Lean_Expr_isApp(v___x_263_);
if (v___x_264_ == 0)
{
lean_dec_ref(v___x_263_);
goto v___jp_260_;
}
else
{
lean_object* v___x_265_; uint8_t v___x_266_; 
v___x_265_ = l_Lean_Expr_appFnCleanup___redArg(v___x_263_);
lean_dec_ref(v___x_263_);
v___x_266_ = l_Lean_Expr_isApp(v___x_265_);
if (v___x_266_ == 0)
{
lean_dec_ref(v___x_265_);
goto v___jp_260_;
}
else
{
lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_267_ = l_Lean_Expr_appFnCleanup___redArg(v___x_265_);
lean_dec_ref(v___x_265_);
v___x_268_ = l_Lean_Expr_isApp(v___x_267_);
if (v___x_268_ == 0)
{
lean_dec_ref(v___x_267_);
goto v___jp_260_;
}
else
{
lean_object* v___x_269_; uint8_t v___x_270_; 
v___x_269_ = l_Lean_Expr_appFnCleanup___redArg(v___x_267_);
lean_dec_ref(v___x_267_);
v___x_270_ = l_Lean_Expr_isApp(v___x_269_);
if (v___x_270_ == 0)
{
lean_dec_ref(v___x_269_);
goto v___jp_260_;
}
else
{
lean_object* v___x_271_; uint8_t v___x_272_; 
v___x_271_ = l_Lean_Expr_appFnCleanup___redArg(v___x_269_);
v___x_272_ = l_Lean_Expr_isApp(v___x_271_);
if (v___x_272_ == 0)
{
lean_dec_ref(v___x_271_);
lean_dec_ref(v___x_269_);
goto v___jp_260_;
}
else
{
lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v___x_275_; 
v___x_273_ = l_Lean_Expr_appFnCleanup___redArg(v___x_271_);
lean_dec_ref(v___x_271_);
v___x_274_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__1));
v___x_275_ = l_Lean_Expr_isConstOf(v___x_273_, v___x_274_);
lean_dec_ref(v___x_273_);
if (v___x_275_ == 0)
{
lean_dec_ref(v___x_269_);
goto v___jp_260_;
}
else
{
lean_object* v_arg_276_; lean_object* v___x_277_; uint8_t v___x_278_; 
v_arg_276_ = lean_ctor_get(v___x_269_, 1);
lean_inc_ref(v_arg_276_);
lean_dec_ref(v___x_269_);
v___x_277_ = l_Lean_Expr_cleanupAnnotations(v_arg_276_);
lean_dec_ref(v_arg_276_);
v___x_278_ = l_Lean_Expr_isApp(v___x_277_);
if (v___x_278_ == 0)
{
lean_dec_ref(v___x_277_);
goto v___jp_257_;
}
else
{
lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_279_ = l_Lean_Expr_appFnCleanup___redArg(v___x_277_);
v___x_280_ = l_Lean_Expr_isApp(v___x_279_);
if (v___x_280_ == 0)
{
lean_dec_ref(v___x_279_);
lean_dec_ref(v___x_277_);
goto v___jp_257_;
}
else
{
lean_object* v___x_281_; uint8_t v___x_282_; 
v___x_281_ = l_Lean_Expr_appFnCleanup___redArg(v___x_279_);
v___x_282_ = l_Lean_Expr_isApp(v___x_281_);
if (v___x_282_ == 0)
{
lean_dec_ref(v___x_281_);
lean_dec_ref(v___x_279_);
lean_dec_ref(v___x_277_);
goto v___jp_257_;
}
else
{
lean_object* v___x_283_; lean_object* v___x_284_; uint8_t v___x_285_; 
v___x_283_ = l_Lean_Expr_appFnCleanup___redArg(v___x_281_);
lean_dec_ref(v___x_281_);
v___x_284_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_285_ = l_Lean_Expr_isConstOf(v___x_283_, v___x_284_);
lean_dec_ref(v___x_283_);
if (v___x_285_ == 0)
{
lean_dec_ref(v___x_279_);
lean_dec_ref(v___x_277_);
goto v___jp_257_;
}
else
{
lean_object* v_arg_286_; 
v_arg_286_ = lean_ctor_get(v___x_279_, 1);
lean_inc_ref(v_arg_286_);
lean_dec_ref(v___x_279_);
if (lean_ptr_tag(v_arg_286_) == 1)
{
lean_object* v_fvarId_287_; lean_object* v_arg_288_; uint8_t v___x_289_; 
v_fvarId_287_ = lean_ctor_get(v_arg_286_, 0);
lean_inc(v_fvarId_287_);
lean_dec_ref_known(v_arg_286_, 1);
v_arg_288_ = lean_ctor_get(v___x_277_, 1);
lean_inc_ref(v_arg_288_);
lean_dec_ref(v___x_277_);
v___x_289_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(v_arg_288_);
lean_dec_ref(v_arg_288_);
if (v___x_289_ == 0)
{
lean_object* v___x_290_; uint8_t v_tag_291_; 
lean_dec(v_fvarId_287_);
v___x_290_ = lean_box(0);
v_tag_291_ = 0;
struct lean_results_1 _res = {v___x_290_, v_tag_291_};
return _res;
}
else
{
lean_object* v___x_292_; lean_object* v_fst_294_; lean_object* v_snd_295_; lean_object* v___x_298_; uint8_t v___x_299_; 
v___x_292_ = lean_st_ref_take(v_a_255_);
v___x_298_ = lean_box(0);
v___x_299_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v___x_292_, v_fvarId_287_);
if (v___x_299_ == 0)
{
lean_object* v_size_300_; lean_object* v___x_301_; 
v_size_300_ = lean_ctor_get(v___x_292_, 0);
lean_inc(v_size_300_);
v___x_301_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1___redArg(v___x_292_, v_fvarId_287_, v_size_300_);
v_fst_294_ = v___x_298_;
v_snd_295_ = v___x_301_;
goto v___jp_293_;
}
else
{
lean_dec(v_fvarId_287_);
v_fst_294_ = v___x_298_;
v_snd_295_ = v___x_292_;
goto v___jp_293_;
}
v___jp_293_:
{
lean_object* v___x_296_; uint8_t v_tag_297_; 
v___x_296_ = lean_st_ref_put(v_a_255_, v_snd_295_);
v_tag_297_ = 0;
struct lean_results_1 _res = {v_fst_294_, v_tag_297_};
return _res;
}
}
}
else
{
lean_object* v___x_302_; uint8_t v_tag_303_; 
lean_dec_ref(v_arg_286_);
lean_dec_ref(v___x_277_);
v___x_302_ = lean_box(0);
v_tag_303_ = 0;
struct lean_results_1 _res = {v___x_302_, v_tag_303_};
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
v___jp_257_:
{
lean_object* v___x_258_; uint8_t v_tag_259_; 
v___x_258_ = lean_box(0);
v_tag_259_ = 0;
struct lean_results_1 _res = {v___x_258_, v_tag_259_};
return _res;
}
v___jp_260_:
{
lean_object* v___x_261_; uint8_t v_tag_262_; 
v___x_261_ = lean_box(0);
v_tag_262_ = 0;
struct lean_results_1 _res = {v___x_261_, v_tag_262_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___boxed(lean_object* v_e_304_, lean_object* v_a_305_, lean_object* v_a_306_){
_start:
{
lean_object* v_res_307_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(v_e_304_, v_a_305_);
v_res_307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_307_, 0, _res.v0);
}
lean_dec(v_a_305_);
lean_dec_ref(v_e_304_);
return v_res_307_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit(lean_object* v_e_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
return l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(v_e_308_, v_a_309_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___boxed(lean_object* v_e_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_){
_start:
{
lean_object* v_res_324_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit(v_e_317_, v_a_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
v_res_324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_324_, 0, _res.v0);
}
lean_dec(v_a_322_);
lean_dec_ref(v_a_321_);
lean_dec(v_a_320_);
lean_dec_ref(v_a_319_);
lean_dec(v_a_318_);
lean_dec_ref(v_e_317_);
return v_res_324_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0(lean_object* v_00_u03b2_325_, lean_object* v_m_326_, lean_object* v_a_327_){
_start:
{
uint8_t v___x_328_; 
v___x_328_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_m_326_, v_a_327_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___boxed(lean_object* v_00_u03b2_329_, lean_object* v_m_330_, lean_object* v_a_331_){
_start:
{
uint8_t v_res_332_; lean_object* v_r_333_; 
v_res_332_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0(v_00_u03b2_329_, v_m_330_, v_a_331_);
lean_dec(v_a_331_);
lean_dec_ref(v_m_330_);
v_r_333_ = lean_box(v_res_332_);
return v_r_333_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1(lean_object* v_00_u03b2_334_, lean_object* v_m_335_, lean_object* v_a_336_, lean_object* v_b_337_){
_start:
{
lean_object* v___x_338_; 
v___x_338_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1___redArg(v_m_335_, v_a_336_, v_b_337_);
return v___x_338_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0(lean_object* v_00_u03b2_339_, lean_object* v_a_340_, lean_object* v_x_341_){
_start:
{
uint8_t v___x_342_; 
v___x_342_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(v_a_340_, v_x_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_343_, lean_object* v_a_344_, lean_object* v_x_345_){
_start:
{
uint8_t v_res_346_; lean_object* v_r_347_; 
v_res_346_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0(v_00_u03b2_343_, v_a_344_, v_x_345_);
lean_dec(v_x_345_);
lean_dec(v_a_344_);
v_r_347_ = lean_box(v_res_346_);
return v_r_347_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2(lean_object* v_00_u03b2_348_, lean_object* v_data_349_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2___redArg(v_data_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3(lean_object* v_00_u03b2_351_, lean_object* v_a_352_, lean_object* v_b_353_, lean_object* v_x_354_){
_start:
{
lean_object* v___x_355_; 
v___x_355_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3___redArg(v_a_352_, v_b_353_, v_x_354_);
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_356_, lean_object* v_i_357_, lean_object* v_source_358_, lean_object* v_target_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3___redArg(v_i_357_, v_source_358_, v_target_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_361_, lean_object* v_x_362_, lean_object* v_x_363_){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4___redArg(v_x_362_, v_x_363_);
return v___x_364_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0(lean_object* v_e_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
lean_object* v___y_372_; uint8_t v___y_373_; uint8_t v___x_374_; uint8_t v_tag_375_; lean_object* v___x_376_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(v_e_365_, v___y_366_);
v___y_372_ = _res.v0;
v___y_373_ = _res.v1;
}
lean_dec(v___y_372_);
v___x_374_ = 1;
v_tag_375_ = 0;
v___x_376_ = lean_box(v___x_374_);
struct lean_results_1 _res = {v___x_376_, v_tag_375_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0___boxed(lean_object* v_e_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_){
_start:
{
lean_object* v_res_384_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0(v_e_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
v_res_384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_384_, 0, _res.v0);
}
lean_dec(v___y_382_);
lean_dec_ref(v___y_381_);
lean_dec(v___y_380_);
lean_dec_ref(v___y_379_);
lean_dec(v___y_378_);
lean_dec_ref(v_e_377_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(lean_object* v_a_385_, lean_object* v_x_386_){
_start:
{
if (!lean_is_scalar(v_x_386_))
{
lean_object* v_key_388_; lean_object* v_value_389_; lean_object* v_tail_390_; uint8_t v___x_391_; 
v_key_388_ = lean_ctor_get(v_x_386_, 0);
v_value_389_ = lean_ctor_get(v_x_386_, 1);
v_tail_390_ = lean_ctor_get(v_x_386_, 2);
v___x_391_ = lean_expr_eqv(v_key_388_, v_a_385_);
if (v___x_391_ == 0)
{
v_x_386_ = v_tail_390_;
goto _start;
}
else
{
lean_object* v___x_393_; 
lean_inc(v_value_389_);
v___x_393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_393_, 0, v_value_389_);
return v___x_393_;
}
}
else
{
lean_object* v___x_387_; 
v___x_387_ = lean_box(0);
return v___x_387_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_a_394_, lean_object* v_x_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(v_a_394_, v_x_395_);
lean_dec(v_x_395_);
lean_dec_ref(v_a_394_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(lean_object* v_m_397_, lean_object* v_a_398_){
_start:
{
lean_object* v_buckets_399_; lean_object* v___x_400_; uint64_t v___x_401_; uint64_t v___x_402_; uint64_t v___x_403_; uint64_t v_fold_404_; uint64_t v___x_405_; uint64_t v___x_406_; uint64_t v___x_407_; size_t v___x_408_; size_t v___x_409_; size_t v___x_410_; size_t v___x_411_; size_t v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
v_buckets_399_ = lean_ctor_get(v_m_397_, 1);
v___x_400_ = lean_array_get_size(v_buckets_399_);
v___x_401_ = l_Lean_Expr_hash(v_a_398_);
v___x_402_ = 32ULL;
v___x_403_ = lean_uint64_shift_right(v___x_401_, v___x_402_);
v_fold_404_ = lean_uint64_xor(v___x_401_, v___x_403_);
v___x_405_ = 16ULL;
v___x_406_ = lean_uint64_shift_right(v_fold_404_, v___x_405_);
v___x_407_ = lean_uint64_xor(v_fold_404_, v___x_406_);
v___x_408_ = lean_uint64_to_usize(v___x_407_);
v___x_409_ = lean_usize_of_nat(v___x_400_);
v___x_410_ = ((size_t)1ULL);
v___x_411_ = lean_usize_sub(v___x_409_, v___x_410_);
v___x_412_ = lean_usize_land(v___x_408_, v___x_411_);
v___x_413_ = lean_array_uget_borrowed(v_buckets_399_, v___x_412_);
v___x_414_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(v_a_398_, v___x_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg___boxed(lean_object* v_m_415_, lean_object* v_a_416_){
_start:
{
lean_object* v_res_417_; 
v_res_417_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(v_m_415_, v_a_416_);
lean_dec_ref(v_a_416_);
lean_dec_ref(v_m_415_);
return v_res_417_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_x_418_, lean_object* v_x_419_){
_start:
{
if (!lean_is_scalar(v_x_419_))
{
lean_object* v_key_420_; lean_object* v_value_421_; lean_object* v_tail_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_445_; 
v_key_420_ = lean_ctor_get(v_x_419_, 0);
v_value_421_ = lean_ctor_get(v_x_419_, 1);
v_tail_422_ = lean_ctor_get(v_x_419_, 2);
v_isSharedCheck_445_ = !lean_is_exclusive(v_x_419_);
if (v_isSharedCheck_445_ == 0)
{
v___x_424_ = v_x_419_;
v_isShared_425_ = v_isSharedCheck_445_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_tail_422_);
lean_inc(v_value_421_);
lean_inc(v_key_420_);
lean_dec(v_x_419_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_445_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v___x_426_; uint64_t v___x_427_; uint64_t v___x_428_; uint64_t v___x_429_; uint64_t v_fold_430_; uint64_t v___x_431_; uint64_t v___x_432_; uint64_t v___x_433_; size_t v___x_434_; size_t v___x_435_; size_t v___x_436_; size_t v___x_437_; size_t v___x_438_; lean_object* v___x_439_; lean_object* v___x_441_; 
v___x_426_ = lean_array_get_size(v_x_418_);
v___x_427_ = l_Lean_Expr_hash(v_key_420_);
v___x_428_ = 32ULL;
v___x_429_ = lean_uint64_shift_right(v___x_427_, v___x_428_);
v_fold_430_ = lean_uint64_xor(v___x_427_, v___x_429_);
v___x_431_ = 16ULL;
v___x_432_ = lean_uint64_shift_right(v_fold_430_, v___x_431_);
v___x_433_ = lean_uint64_xor(v_fold_430_, v___x_432_);
v___x_434_ = lean_uint64_to_usize(v___x_433_);
v___x_435_ = lean_usize_of_nat(v___x_426_);
v___x_436_ = ((size_t)1ULL);
v___x_437_ = lean_usize_sub(v___x_435_, v___x_436_);
v___x_438_ = lean_usize_land(v___x_434_, v___x_437_);
v___x_439_ = lean_array_uget_borrowed(v_x_418_, v___x_438_);
lean_inc(v___x_439_);
if (v_isShared_425_ == 0)
{
lean_ctor_set(v___x_424_, 2, v___x_439_);
v___x_441_ = v___x_424_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v_key_420_);
lean_ctor_set(v_reuseFailAlloc_444_, 1, v_value_421_);
lean_ctor_set(v_reuseFailAlloc_444_, 2, v___x_439_);
v___x_441_ = v_reuseFailAlloc_444_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
lean_object* v___x_442_; 
v___x_442_ = lean_array_uset(v_x_418_, v___x_438_, v___x_441_);
v_x_418_ = v___x_442_;
v_x_419_ = v_tail_422_;
goto _start;
}
}
}
else
{
return v_x_418_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5___redArg(lean_object* v_i_446_, lean_object* v_source_447_, lean_object* v_target_448_){
_start:
{
lean_object* v___x_449_; uint8_t v___x_450_; 
v___x_449_ = lean_array_get_size(v_source_447_);
v___x_450_ = lean_nat_dec_lt(v_i_446_, v___x_449_);
if (v___x_450_ == 0)
{
lean_dec_ref(v_source_447_);
lean_dec(v_i_446_);
return v_target_448_;
}
else
{
lean_object* v_xs_451_; lean_object* v_es_452_; lean_object* v___x_453_; lean_object* v_source_454_; lean_object* v_target_455_; lean_object* v___x_456_; lean_object* v___x_457_; 
v_xs_451_ = lean_ensure_exclusive_array(v_source_447_);
v_es_452_ = lean_array_fget_borrowed(v_xs_451_, v_i_446_);
v___x_453_ = lean_box(0);
v_source_454_ = lean_array_fset_exclusive_no_dec(v_xs_451_, v_i_446_, v___x_453_);
v_target_455_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(v_target_448_, v_es_452_);
v___x_456_ = lean_unsigned_to_nat(1u);
v___x_457_ = lean_nat_add(v_i_446_, v___x_456_);
lean_dec(v_i_446_);
v_i_446_ = v___x_457_;
v_source_447_ = v_source_454_;
v_target_448_ = v_target_455_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4___redArg(lean_object* v_data_459_){
_start:
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v_nbuckets_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_460_ = lean_array_get_size(v_data_459_);
v___x_461_ = lean_unsigned_to_nat(2u);
v_nbuckets_462_ = lean_nat_mul(v___x_460_, v___x_461_);
v___x_463_ = lean_unsigned_to_nat(0u);
v___x_464_ = lean_box(0);
v___x_465_ = lean_mk_array(v_nbuckets_462_, v___x_464_);
v___x_466_ = lean_array_propagate_mark(v_data_459_, v___x_465_);
v___x_467_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5___redArg(v___x_463_, v_data_459_, v___x_466_);
return v___x_467_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(lean_object* v_a_468_, lean_object* v_x_469_){
_start:
{
if (!lean_is_scalar(v_x_469_))
{
lean_object* v_key_471_; lean_object* v_tail_472_; uint8_t v___x_473_; 
v_key_471_ = lean_ctor_get(v_x_469_, 0);
v_tail_472_ = lean_ctor_get(v_x_469_, 2);
v___x_473_ = lean_expr_eqv(v_key_471_, v_a_468_);
if (v___x_473_ == 0)
{
v_x_469_ = v_tail_472_;
goto _start;
}
else
{
return v___x_473_;
}
}
else
{
uint8_t v___x_470_; 
v___x_470_ = 0;
return v___x_470_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_a_475_, lean_object* v_x_476_){
_start:
{
uint8_t v_res_477_; lean_object* v_r_478_; 
v_res_477_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(v_a_475_, v_x_476_);
lean_dec(v_x_476_);
lean_dec_ref(v_a_475_);
v_r_478_ = lean_box(v_res_477_);
return v_r_478_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(lean_object* v_a_479_, lean_object* v_b_480_, lean_object* v_x_481_){
_start:
{
if (!lean_is_scalar(v_x_481_))
{
lean_object* v_key_482_; lean_object* v_value_483_; lean_object* v_tail_484_; lean_object* v___x_486_; uint8_t v_isShared_487_; uint8_t v_isSharedCheck_496_; 
v_key_482_ = lean_ctor_get(v_x_481_, 0);
v_value_483_ = lean_ctor_get(v_x_481_, 1);
v_tail_484_ = lean_ctor_get(v_x_481_, 2);
v_isSharedCheck_496_ = !lean_is_exclusive(v_x_481_);
if (v_isSharedCheck_496_ == 0)
{
v___x_486_ = v_x_481_;
v_isShared_487_ = v_isSharedCheck_496_;
goto v_resetjp_485_;
}
else
{
lean_inc(v_tail_484_);
lean_inc(v_value_483_);
lean_inc(v_key_482_);
lean_dec(v_x_481_);
v___x_486_ = lean_box(0);
v_isShared_487_ = v_isSharedCheck_496_;
goto v_resetjp_485_;
}
v_resetjp_485_:
{
uint8_t v___x_488_; 
v___x_488_ = lean_expr_eqv(v_key_482_, v_a_479_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; lean_object* v___x_491_; 
v___x_489_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(v_a_479_, v_b_480_, v_tail_484_);
if (v_isShared_487_ == 0)
{
lean_ctor_set(v___x_486_, 2, v___x_489_);
v___x_491_ = v___x_486_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_key_482_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v_value_483_);
lean_ctor_set(v_reuseFailAlloc_492_, 2, v___x_489_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
return v___x_491_;
}
}
else
{
lean_object* v___x_494_; 
lean_dec(v_value_483_);
lean_dec(v_key_482_);
if (v_isShared_487_ == 0)
{
lean_ctor_set(v___x_486_, 1, v_b_480_);
lean_ctor_set(v___x_486_, 0, v_a_479_);
v___x_494_ = v___x_486_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_495_; 
v_reuseFailAlloc_495_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_495_, 0, v_a_479_);
lean_ctor_set(v_reuseFailAlloc_495_, 1, v_b_480_);
lean_ctor_set(v_reuseFailAlloc_495_, 2, v_tail_484_);
v___x_494_ = v_reuseFailAlloc_495_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
return v___x_494_;
}
}
}
}
else
{
lean_dec(v_b_480_);
lean_dec_ref(v_a_479_);
return v_x_481_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1___redArg(lean_object* v_m_497_, lean_object* v_a_498_, lean_object* v_b_499_){
_start:
{
lean_object* v_size_500_; lean_object* v_buckets_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_544_; 
v_size_500_ = lean_ctor_get(v_m_497_, 0);
v_buckets_501_ = lean_ctor_get(v_m_497_, 1);
v_isSharedCheck_544_ = !lean_is_exclusive(v_m_497_);
if (v_isSharedCheck_544_ == 0)
{
v___x_503_ = v_m_497_;
v_isShared_504_ = v_isSharedCheck_544_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_buckets_501_);
lean_inc(v_size_500_);
lean_dec(v_m_497_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_544_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; uint64_t v___x_506_; uint64_t v___x_507_; uint64_t v___x_508_; uint64_t v_fold_509_; uint64_t v___x_510_; uint64_t v___x_511_; uint64_t v___x_512_; size_t v___x_513_; size_t v___x_514_; size_t v___x_515_; size_t v___x_516_; size_t v___x_517_; lean_object* v_bkt_518_; uint8_t v___x_519_; 
v___x_505_ = lean_array_get_size(v_buckets_501_);
v___x_506_ = l_Lean_Expr_hash(v_a_498_);
v___x_507_ = 32ULL;
v___x_508_ = lean_uint64_shift_right(v___x_506_, v___x_507_);
v_fold_509_ = lean_uint64_xor(v___x_506_, v___x_508_);
v___x_510_ = 16ULL;
v___x_511_ = lean_uint64_shift_right(v_fold_509_, v___x_510_);
v___x_512_ = lean_uint64_xor(v_fold_509_, v___x_511_);
v___x_513_ = lean_uint64_to_usize(v___x_512_);
v___x_514_ = lean_usize_of_nat(v___x_505_);
v___x_515_ = ((size_t)1ULL);
v___x_516_ = lean_usize_sub(v___x_514_, v___x_515_);
v___x_517_ = lean_usize_land(v___x_513_, v___x_516_);
v_bkt_518_ = lean_array_uget_borrowed(v_buckets_501_, v___x_517_);
v___x_519_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(v_a_498_, v_bkt_518_);
if (v___x_519_ == 0)
{
lean_object* v___x_520_; lean_object* v_size_x27_521_; lean_object* v___x_522_; lean_object* v_buckets_x27_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; uint8_t v___x_529_; 
v___x_520_ = lean_unsigned_to_nat(1u);
v_size_x27_521_ = lean_nat_add(v_size_500_, v___x_520_);
lean_dec(v_size_500_);
lean_inc(v_bkt_518_);
v___x_522_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_522_, 0, v_a_498_);
lean_ctor_set(v___x_522_, 1, v_b_499_);
lean_ctor_set(v___x_522_, 2, v_bkt_518_);
v_buckets_x27_523_ = lean_array_uset(v_buckets_501_, v___x_517_, v___x_522_);
v___x_524_ = lean_unsigned_to_nat(4u);
v___x_525_ = lean_nat_mul(v_size_x27_521_, v___x_524_);
v___x_526_ = lean_unsigned_to_nat(3u);
v___x_527_ = lean_nat_div(v___x_525_, v___x_526_);
lean_dec(v___x_525_);
v___x_528_ = lean_array_get_size(v_buckets_x27_523_);
v___x_529_ = lean_nat_dec_le(v___x_527_, v___x_528_);
lean_dec(v___x_527_);
if (v___x_529_ == 0)
{
lean_object* v_val_530_; lean_object* v___x_532_; 
v_val_530_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4___redArg(v_buckets_x27_523_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 1, v_val_530_);
lean_ctor_set(v___x_503_, 0, v_size_x27_521_);
v___x_532_ = v___x_503_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v_size_x27_521_);
lean_ctor_set(v_reuseFailAlloc_533_, 1, v_val_530_);
v___x_532_ = v_reuseFailAlloc_533_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
return v___x_532_;
}
}
else
{
lean_object* v___x_535_; 
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 1, v_buckets_x27_523_);
lean_ctor_set(v___x_503_, 0, v_size_x27_521_);
v___x_535_ = v___x_503_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_size_x27_521_);
lean_ctor_set(v_reuseFailAlloc_536_, 1, v_buckets_x27_523_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
else
{
lean_object* v___x_537_; lean_object* v_buckets_x27_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_542_; 
lean_inc(v_bkt_518_);
v___x_537_ = lean_box(0);
v_buckets_x27_538_ = lean_array_uset(v_buckets_501_, v___x_517_, v___x_537_);
v___x_539_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(v_a_498_, v_b_499_, v_bkt_518_);
v___x_540_ = lean_array_uset(v_buckets_x27_538_, v___x_517_, v___x_539_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 1, v___x_540_);
v___x_542_ = v___x_503_;
goto v_reusejp_541_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v_size_500_);
lean_ctor_set(v_reuseFailAlloc_543_, 1, v___x_540_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(lean_object* v_g_545_, lean_object* v_e_546_, lean_object* v_a_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_){
_start:
{
lean_object* v_a_555_; lean_object* v___y_561_; lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = lean_st_ref_get(v_a_547_);
v___x_564_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(v___x_563_, v_e_546_);
lean_dec(v___x_563_);
if (!lean_is_scalar(v___x_564_))
{
lean_object* v_val_600_; uint8_t v_tag_601_; 
lean_dec_ref(v_e_546_);
lean_dec_ref(v_g_545_);
v_val_600_ = lean_ctor_get(v___x_564_, 0);
lean_inc(v_val_600_);
lean_dec_ref_known(v___x_564_, 1);
v_tag_601_ = 0;
struct lean_results_1 _res = {v_val_600_, v_tag_601_};
return _res;
}
else
{
lean_object* v___x_565_; 
lean_inc_ref(v_g_545_);
lean_inc(v___y_552_);
lean_inc_ref(v___y_551_);
lean_inc(v___y_550_);
lean_inc_ref(v___y_549_);
lean_inc(v___y_548_);
lean_inc_ref(v_e_546_);
v___x_565_ = lean_apply_7(v_g_545_, v_e_546_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, lean_box(0));
if (lean_ptr_tag(v___x_565_) == 0)
{
lean_object* v_a_566_; lean_object* v_d_568_; lean_object* v_b_569_; lean_object* v___y_570_; uint8_t v___x_574_; 
v_a_566_ = lean_ctor_get(v___x_565_, 0);
lean_inc(v_a_566_);
lean_dec_ref_known(v___x_565_, 1);
v___x_574_ = lean_unbox(v_a_566_);
lean_dec(v_a_566_);
if (v___x_574_ == 0)
{
lean_object* v___x_575_; 
lean_dec_ref(v_g_545_);
v___x_575_ = lean_box(0);
v_a_555_ = v___x_575_;
goto v___jp_554_;
}
else
{
switch(lean_ptr_tag(v_e_546_))
{
case 7:
{
lean_object* v_binderType_576_; lean_object* v_body_577_; 
v_binderType_576_ = lean_ctor_get(v_e_546_, 1);
v_body_577_ = lean_ctor_get(v_e_546_, 2);
lean_inc_ref(v_body_577_);
lean_inc_ref(v_binderType_576_);
v_d_568_ = v_binderType_576_;
v_b_569_ = v_body_577_;
v___y_570_ = v_a_547_;
goto v___jp_567_;
}
case 6:
{
lean_object* v_binderType_578_; lean_object* v_body_579_; 
v_binderType_578_ = lean_ctor_get(v_e_546_, 1);
v_body_579_ = lean_ctor_get(v_e_546_, 2);
lean_inc_ref(v_body_579_);
lean_inc_ref(v_binderType_578_);
v_d_568_ = v_binderType_578_;
v_b_569_ = v_body_579_;
v___y_570_ = v_a_547_;
goto v___jp_567_;
}
case 8:
{
lean_object* v_type_580_; lean_object* v_value_581_; lean_object* v_body_582_; lean_object* v___y_583_; uint8_t v___y_584_; 
v_type_580_ = lean_ctor_get(v_e_546_, 1);
v_value_581_ = lean_ctor_get(v_e_546_, 2);
v_body_582_ = lean_ctor_get(v_e_546_, 3);
lean_inc_ref(v_type_580_);
lean_inc_ref(v_g_545_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_545_, v_type_580_, v_a_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
lean_object* v___y_585_; uint8_t v___y_586_; 
lean_dec(v___y_583_);
lean_inc_ref(v_value_581_);
lean_inc_ref(v_g_545_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_545_, v_value_581_, v_a_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_);
v___y_585_ = _res.v0;
v___y_586_ = _res.v1;
}
if (v___y_586_ == 0)
{
lean_object* v___x_587_; 
lean_dec(v___y_585_);
lean_inc_ref(v_body_582_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_545_, v_body_582_, v_a_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_);
v___x_587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_587_, 0, _res.v0);
}
v___y_561_ = v___x_587_;
goto v___jp_560_;
}
else
{
lean_dec_ref_known(v_e_546_, 4);
lean_dec_ref(v_g_545_);
struct lean_results_1 _res = {v___y_585_, v___y_586_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_546_, 4);
lean_dec_ref(v_g_545_);
struct lean_results_1 _res = {v___y_583_, v___y_584_};
return _res;
}
}
case 5:
{
lean_object* v_fn_588_; lean_object* v_arg_589_; lean_object* v___y_590_; uint8_t v___y_591_; 
v_fn_588_ = lean_ctor_get(v_e_546_, 0);
v_arg_589_ = lean_ctor_get(v_e_546_, 1);
lean_inc_ref(v_fn_588_);
lean_inc_ref(v_g_545_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_545_, v_fn_588_, v_a_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_);
v___y_590_ = _res.v0;
v___y_591_ = _res.v1;
}
if (v___y_591_ == 0)
{
lean_object* v___x_592_; 
lean_dec(v___y_590_);
lean_inc_ref(v_arg_589_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_545_, v_arg_589_, v_a_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_);
v___x_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_592_, 0, _res.v0);
}
v___y_561_ = v___x_592_;
goto v___jp_560_;
}
else
{
lean_dec_ref_known(v_e_546_, 2);
lean_dec_ref(v_g_545_);
struct lean_results_1 _res = {v___y_590_, v___y_591_};
return _res;
}
}
case 10:
{
lean_object* v_expr_593_; lean_object* v___x_594_; 
v_expr_593_ = lean_ctor_get(v_e_546_, 1);
lean_inc_ref(v_expr_593_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_545_, v_expr_593_, v_a_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_);
v___x_594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_594_, 0, _res.v0);
}
v___y_561_ = v___x_594_;
goto v___jp_560_;
}
case 11:
{
lean_object* v_struct_595_; lean_object* v___x_596_; 
v_struct_595_ = lean_ctor_get(v_e_546_, 2);
lean_inc_ref(v_struct_595_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_545_, v_struct_595_, v_a_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_);
v___x_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_596_, 0, _res.v0);
}
v___y_561_ = v___x_596_;
goto v___jp_560_;
}
default: 
{
lean_object* v___x_597_; 
lean_dec_ref(v_g_545_);
v___x_597_ = lean_box(0);
v_a_555_ = v___x_597_;
goto v___jp_554_;
}
}
}
v___jp_567_:
{
lean_object* v___y_571_; uint8_t v___y_572_; 
lean_inc_ref(v_g_545_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_545_, v_d_568_, v___y_570_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_);
v___y_571_ = _res.v0;
v___y_572_ = _res.v1;
}
if (v___y_572_ == 0)
{
lean_object* v___x_573_; 
lean_dec(v___y_571_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_545_, v_b_569_, v___y_570_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_);
v___x_573_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_573_, 0, _res.v0);
}
v___y_561_ = v___x_573_;
goto v___jp_560_;
}
else
{
lean_dec_ref(v_b_569_);
lean_dec_ref(v_e_546_);
lean_dec_ref(v_g_545_);
struct lean_results_1 _res = {v___y_571_, v___y_572_};
return _res;
}
}
}
else
{
lean_object* v_a_598_; uint8_t v_tag_599_; 
lean_dec_ref(v_e_546_);
lean_dec_ref(v_g_545_);
v_a_598_ = lean_ctor_get(v___x_565_, 0);
lean_inc(v_a_598_);
lean_dec_ref_known(v___x_565_, 1);
v_tag_599_ = 1;
struct lean_results_1 _res = {v_a_598_, v_tag_599_};
return _res;
}
}
v___jp_554_:
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; uint8_t v_tag_559_; 
v___x_556_ = lean_st_ref_take(v_a_547_);
v___x_557_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1___redArg(v___x_556_, v_e_546_, v_a_555_);
v___x_558_ = lean_st_ref_put(v_a_547_, v___x_557_);
v_tag_559_ = 0;
struct lean_results_1 _res = {v_a_555_, v_tag_559_};
return _res;
}
v___jp_560_:
{
if (lean_ptr_tag(v___y_561_) == 0)
{
lean_object* v_a_562_; 
v_a_562_ = lean_ctor_get(v___y_561_, 0);
lean_inc(v_a_562_);
lean_dec_ref_known(v___y_561_, 1);
v_a_555_ = v_a_562_;
goto v___jp_554_;
}
else
{
lean_dec_ref(v_e_546_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_561_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_561_);
lean_dec_ref(v___y_561_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0___boxed(lean_object* v_g_602_, lean_object* v_e_603_, lean_object* v_a_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
lean_object* v_res_611_; 
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_602_, v_e_603_, v_a_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_);
v_res_611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_611_, 0, _res.v0);
}
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec(v_a_604_);
return v_res_611_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1(void){
_start:
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_613_ = lean_box(0);
v___x_614_ = lean_unsigned_to_nat(16u);
v___x_615_ = lean_mk_array(v___x_614_, v___x_613_);
return v___x_615_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2(void){
_start:
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_616_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1);
v___x_617_ = lean_unsigned_to_nat(0u);
v___x_618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_618_, 0, v___x_617_);
lean_ctor_set(v___x_618_, 1, v___x_616_);
return v___x_618_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(lean_object* v_tree_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_){
_start:
{
lean_object* v___f_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___y_629_; uint8_t v___y_630_; 
v___f_625_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__0));
v___x_626_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2);
v___x_627_ = lean_st_mk_ref(v___x_626_);
v___x_628_ = lean_st_mk_ref(v___x_626_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v___f_625_, v_tree_619_, v___x_628_, v___x_627_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
v___y_629_ = _res.v0;
v___y_630_ = _res.v1;
}
if (v___y_630_ == 0)
{
lean_object* v___x_631_; lean_object* v___x_632_; uint8_t v_tag_633_; 
lean_dec(v___y_629_);
v___x_631_ = lean_st_ref_get(v___x_628_);
lean_dec(v___x_628_);
lean_dec(v___x_631_);
v___x_632_ = lean_st_ref_get(v___x_627_);
lean_dec(v___x_627_);
v_tag_633_ = 0;
struct lean_results_1 _res = {v___x_632_, v_tag_633_};
return _res;
}
else
{
uint8_t v_tag_634_; 
lean_dec(v___x_628_);
lean_dec(v___x_627_);
v_tag_634_ = 1;
struct lean_results_1 _res = {v___y_629_, v_tag_634_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___boxed(lean_object* v_tree_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_){
_start:
{
lean_object* v_res_641_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(v_tree_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_);
v_res_641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_641_, 0, _res.v0);
}
lean_dec(v_a_639_);
lean_dec_ref(v_a_638_);
lean_dec(v_a_637_);
lean_dec_ref(v_a_636_);
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0(lean_object* v_00_u03b2_642_, lean_object* v_m_643_, lean_object* v_a_644_){
_start:
{
lean_object* v___x_645_; 
v___x_645_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(v_m_643_, v_a_644_);
return v___x_645_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___boxed(lean_object* v_00_u03b2_646_, lean_object* v_m_647_, lean_object* v_a_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0(v_00_u03b2_646_, v_m_647_, v_a_648_);
lean_dec_ref(v_a_648_);
lean_dec_ref(v_m_647_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1(lean_object* v_00_u03b2_650_, lean_object* v_m_651_, lean_object* v_a_652_, lean_object* v_b_653_){
_start:
{
lean_object* v___x_654_; 
v___x_654_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1___redArg(v_m_651_, v_a_652_, v_b_653_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_655_, lean_object* v_a_656_, lean_object* v_x_657_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(v_a_656_, v_x_657_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_659_, lean_object* v_a_660_, lean_object* v_x_661_){
_start:
{
lean_object* v_res_662_; 
v_res_662_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1(v_00_u03b2_659_, v_a_660_, v_x_661_);
lean_dec(v_x_661_);
lean_dec_ref(v_a_660_);
return v_res_662_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_663_, lean_object* v_a_664_, lean_object* v_x_665_){
_start:
{
uint8_t v___x_666_; 
v___x_666_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(v_a_664_, v_x_665_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_667_, lean_object* v_a_668_, lean_object* v_x_669_){
_start:
{
uint8_t v_res_670_; lean_object* v_r_671_; 
v_res_670_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3(v_00_u03b2_667_, v_a_668_, v_x_669_);
lean_dec(v_x_669_);
lean_dec_ref(v_a_668_);
v_r_671_ = lean_box(v_res_670_);
return v_r_671_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_672_, lean_object* v_data_673_){
_start:
{
lean_object* v___x_674_; 
v___x_674_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4___redArg(v_data_673_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_675_, lean_object* v_a_676_, lean_object* v_b_677_, lean_object* v_x_678_){
_start:
{
lean_object* v___x_679_; 
v___x_679_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(v_a_676_, v_b_677_, v_x_678_);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5(lean_object* v_00_u03b2_680_, lean_object* v_i_681_, lean_object* v_source_682_, lean_object* v_target_683_){
_start:
{
lean_object* v___x_684_; 
v___x_684_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5___redArg(v_i_681_, v_source_682_, v_target_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_685_, lean_object* v_x_686_, lean_object* v_x_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(v_x_686_, v_x_687_);
return v___x_688_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(lean_object* v_varPos_691_, lean_object* v_lhs_692_, lean_object* v_rhs_693_, lean_object* v_tests_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_){
_start:
{
lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v___y_712_; 
if (lean_ptr_tag(v_lhs_692_) == 1)
{
lean_object* v_fvarId_720_; uint8_t v___x_721_; 
v_fvarId_720_ = lean_ctor_get(v_lhs_692_, 0);
lean_inc(v_fvarId_720_);
lean_dec_ref_known(v_lhs_692_, 1);
v___x_721_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_varPos_691_, v_fvarId_720_);
if (v___x_721_ == 0)
{
uint8_t v_tag_722_; 
lean_dec(v_fvarId_720_);
lean_dec_ref(v_rhs_693_);
v_tag_722_ = 0;
struct lean_results_1 _res = {v_tests_694_, v_tag_722_};
return _res;
}
else
{
uint8_t v___x_723_; 
v___x_723_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(v_rhs_693_);
if (v___x_723_ == 0)
{
uint8_t v_tag_724_; 
lean_dec(v_fvarId_720_);
lean_dec_ref(v_rhs_693_);
v_tag_724_ = 0;
struct lean_results_1 _res = {v_tests_694_, v_tag_724_};
return _res;
}
else
{
lean_object* v___y_725_; uint8_t v___y_726_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(v_fvarId_720_, v_rhs_693_, v_a_695_, v_a_696_, v_a_697_, v_a_698_);
v___y_725_ = _res.v0;
v___y_726_ = _res.v1;
}
if (v___y_726_ == 0)
{
lean_object* v___x_727_; uint8_t v_tag_728_; 
v___x_727_ = lean_array_push(v_tests_694_, v___y_725_);
v_tag_728_ = 0;
struct lean_results_1 _res = {v___x_727_, v_tag_728_};
return _res;
}
else
{
uint8_t v_tag_729_; 
lean_dec_ref(v_tests_694_);
v_tag_729_ = 1;
struct lean_results_1 _res = {v___y_725_, v_tag_729_};
return _res;
}
}
}
}
else
{
lean_object* v___x_730_; 
v___x_730_ = l_Lean_Expr_getAppFn(v_lhs_692_);
if (lean_ptr_tag(v___x_730_) == 4)
{
lean_object* v_declName_731_; lean_object* v___x_732_; 
v_declName_731_ = lean_ctor_get(v___x_730_, 0);
lean_inc(v_declName_731_);
lean_dec_ref_known(v___x_730_, 2);
v___x_732_ = l_Lean_Expr_getAppFn(v_rhs_693_);
if (lean_ptr_tag(v___x_732_) == 4)
{
lean_object* v_declName_733_; uint8_t v___x_734_; 
v_declName_733_ = lean_ctor_get(v___x_732_, 0);
lean_inc(v_declName_733_);
lean_dec_ref_known(v___x_732_, 2);
v___x_734_ = lean_name_eq(v_declName_731_, v_declName_733_);
lean_dec(v_declName_733_);
lean_dec(v_declName_731_);
if (v___x_734_ == 0)
{
uint8_t v_tag_735_; 
lean_dec_ref(v_rhs_693_);
lean_dec_ref(v_lhs_692_);
v_tag_735_ = 0;
struct lean_results_1 _res = {v_tests_694_, v_tag_735_};
return _res;
}
else
{
lean_object* v___x_736_; lean_object* v___x_737_; uint8_t v___x_738_; 
v___x_736_ = l_Lean_Expr_getAppNumArgs(v_lhs_692_);
v___x_737_ = l_Lean_Expr_getAppNumArgs(v_rhs_693_);
v___x_738_ = lean_nat_dec_eq(v___x_736_, v___x_737_);
lean_dec(v___x_736_);
if (v___x_738_ == 0)
{
uint8_t v_tag_739_; 
lean_dec(v___x_737_);
lean_dec_ref(v_rhs_693_);
lean_dec_ref(v_lhs_692_);
v_tag_739_ = 0;
struct lean_results_1 _res = {v_tests_694_, v_tag_739_};
return _res;
}
else
{
uint8_t v___x_740_; 
v___x_740_ = l_Lean_Expr_isApp(v_rhs_693_);
if (v___x_740_ == 0)
{
lean_object* v___x_741_; 
lean_dec(v___x_737_);
lean_dec_ref(v_rhs_693_);
v___x_741_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___closed__0));
v___y_712_ = v___x_741_;
goto v___jp_711_;
}
else
{
lean_object* v___x_742_; 
v___x_742_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_737_, v_rhs_693_);
lean_dec_ref(v_rhs_693_);
lean_dec(v___x_737_);
v___y_712_ = v___x_742_;
goto v___jp_711_;
}
}
}
}
else
{
uint8_t v_tag_743_; 
lean_dec_ref(v___x_732_);
lean_dec(v_declName_731_);
lean_dec_ref(v_rhs_693_);
lean_dec_ref(v_lhs_692_);
v_tag_743_ = 0;
struct lean_results_1 _res = {v_tests_694_, v_tag_743_};
return _res;
}
}
else
{
uint8_t v_tag_744_; 
lean_dec_ref(v___x_730_);
lean_dec_ref(v_rhs_693_);
lean_dec_ref(v_lhs_692_);
v_tag_744_ = 0;
struct lean_results_1 _res = {v_tests_694_, v_tag_744_};
return _res;
}
}
v___jp_700_:
{
lean_object* v___x_703_; size_t v_sz_704_; size_t v___x_705_; lean_object* v___y_706_; uint8_t v___y_707_; 
v___x_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_703_, 0, v_tests_694_);
lean_ctor_set(v___x_703_, 1, v___y_701_);
v_sz_704_ = lean_array_size(v___y_702_);
v___x_705_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0(v_varPos_691_, v___y_702_, v_sz_704_, v___x_705_, v___x_703_, v_a_695_, v_a_696_, v_a_697_, v_a_698_);
v___y_706_ = _res.v0;
v___y_707_ = _res.v1;
}
lean_dec_ref(v___y_702_);
if (v___y_707_ == 0)
{
lean_object* v_fst_708_; uint8_t v_tag_709_; 
v_fst_708_ = lean_ctor_get(v___y_706_, 0);
lean_inc(v_fst_708_);
lean_dec(v___y_706_);
v_tag_709_ = 0;
struct lean_results_1 _res = {v_fst_708_, v_tag_709_};
return _res;
}
else
{
uint8_t v_tag_710_; 
v_tag_710_ = 1;
struct lean_results_1 _res = {v___y_706_, v_tag_710_};
return _res;
}
}
v___jp_711_:
{
lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; uint8_t v___x_716_; 
v___x_713_ = lean_unsigned_to_nat(0u);
v___x_714_ = lean_array_get_size(v___y_712_);
v___x_715_ = l_Array_toSubarray___redArg(v___y_712_, v___x_713_, v___x_714_);
v___x_716_ = l_Lean_Expr_isApp(v_lhs_692_);
if (v___x_716_ == 0)
{
lean_object* v___x_717_; 
lean_dec_ref(v_lhs_692_);
v___x_717_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___closed__0));
v___y_701_ = v___x_715_;
v___y_702_ = v___x_717_;
goto v___jp_700_;
}
else
{
lean_object* v___x_718_; lean_object* v___x_719_; 
v___x_718_ = l_Lean_Expr_getAppNumArgs(v_lhs_692_);
v___x_719_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_718_, v_lhs_692_);
lean_dec_ref(v_lhs_692_);
lean_dec(v___x_718_);
v___y_701_ = v___x_715_;
v___y_702_ = v___x_719_;
goto v___jp_700_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0(lean_object* v_varPos_745_, lean_object* v_as_746_, size_t v_sz_747_, size_t v_i_748_, lean_object* v_b_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_){
_start:
{
uint8_t v___x_755_; 
v___x_755_ = lean_usize_dec_lt(v_i_748_, v_sz_747_);
if (v___x_755_ == 0)
{
uint8_t v_tag_756_; 
v_tag_756_ = 0;
struct lean_results_1 _res = {v_b_749_, v_tag_756_};
return _res;
}
else
{
lean_object* v_snd_757_; lean_object* v_fst_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_794_; 
v_snd_757_ = lean_ctor_get(v_b_749_, 1);
v_fst_758_ = lean_ctor_get(v_b_749_, 0);
v_isSharedCheck_794_ = !lean_is_exclusive(v_b_749_);
if (v_isSharedCheck_794_ == 0)
{
v___x_760_ = v_b_749_;
v_isShared_761_ = v_isSharedCheck_794_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_snd_757_);
lean_inc(v_fst_758_);
lean_dec(v_b_749_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_794_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
lean_object* v_array_762_; lean_object* v_start_763_; lean_object* v_stop_764_; uint8_t v___x_765_; 
v_array_762_ = lean_ctor_get(v_snd_757_, 0);
v_start_763_ = lean_ctor_get(v_snd_757_, 1);
v_stop_764_ = lean_ctor_get(v_snd_757_, 2);
v___x_765_ = lean_nat_dec_lt(v_start_763_, v_stop_764_);
if (v___x_765_ == 0)
{
lean_object* v___x_767_; 
if (v_isShared_761_ == 0)
{
v___x_767_ = v___x_760_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_fst_758_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v_snd_757_);
v___x_767_ = v_reuseFailAlloc_769_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
uint8_t v_tag_768_; 
v_tag_768_ = 0;
struct lean_results_1 _res = {v___x_767_, v_tag_768_};
return _res;
}
}
else
{
lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_790_; 
lean_inc(v_stop_764_);
lean_inc(v_start_763_);
lean_inc_ref(v_array_762_);
v_isSharedCheck_790_ = !lean_is_exclusive(v_snd_757_);
if (v_isSharedCheck_790_ == 0)
{
lean_object* v_unused_791_; lean_object* v_unused_792_; lean_object* v_unused_793_; 
v_unused_791_ = lean_ctor_get(v_snd_757_, 2);
lean_dec(v_unused_791_);
v_unused_792_ = lean_ctor_get(v_snd_757_, 1);
lean_dec(v_unused_792_);
v_unused_793_ = lean_ctor_get(v_snd_757_, 0);
lean_dec(v_unused_793_);
v___x_771_ = v_snd_757_;
v_isShared_772_ = v_isSharedCheck_790_;
goto v_resetjp_770_;
}
else
{
lean_dec(v_snd_757_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_790_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v_a_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_778_; 
v_a_773_ = lean_array_uget_borrowed(v_as_746_, v_i_748_);
v___x_774_ = lean_array_fget(v_array_762_, v_start_763_);
v___x_775_ = lean_unsigned_to_nat(1u);
v___x_776_ = lean_nat_add(v_start_763_, v___x_775_);
lean_dec(v_start_763_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 1, v___x_776_);
v___x_778_ = v___x_771_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v_array_762_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v___x_776_);
lean_ctor_set(v_reuseFailAlloc_789_, 2, v_stop_764_);
v___x_778_ = v_reuseFailAlloc_789_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
lean_object* v___y_779_; uint8_t v___y_780_; 
lean_inc(v_a_773_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(v_varPos_745_, v_a_773_, v___x_774_, v_fst_758_, v___y_750_, v___y_751_, v___y_752_, v___y_753_);
v___y_779_ = _res.v0;
v___y_780_ = _res.v1;
}
if (v___y_780_ == 0)
{
lean_object* v___x_782_; 
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 1, v___x_778_);
lean_ctor_set(v___x_760_, 0, v___y_779_);
v___x_782_ = v___x_760_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v___y_779_);
lean_ctor_set(v_reuseFailAlloc_787_, 1, v___x_778_);
v___x_782_ = v_reuseFailAlloc_787_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
size_t v___x_783_; size_t v___x_784_; 
v___x_783_ = ((size_t)1ULL);
v___x_784_ = lean_usize_add(v_i_748_, v___x_783_);
v_i_748_ = v___x_784_;
v_b_749_ = v___x_782_;
goto _start;
}
}
else
{
uint8_t v_tag_788_; 
lean_dec_ref(v___x_778_);
lean_del_object(v___x_760_);
v_tag_788_ = 1;
struct lean_results_1 _res = {v___y_779_, v_tag_788_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0___boxed(lean_object* v_varPos_795_, lean_object* v_as_796_, lean_object* v_sz_797_, lean_object* v_i_798_, lean_object* v_b_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_){
_start:
{
size_t v_sz_boxed_805_; size_t v_i_boxed_806_; lean_object* v_res_807_; 
v_sz_boxed_805_ = lean_unbox_usize(v_sz_797_);
lean_dec(v_sz_797_);
v_i_boxed_806_ = lean_unbox_usize(v_i_798_);
lean_dec(v_i_798_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0(v_varPos_795_, v_as_796_, v_sz_boxed_805_, v_i_boxed_806_, v_b_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
v_res_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_807_, 0, _res.v0);
}
lean_dec(v___y_803_);
lean_dec_ref(v___y_802_);
lean_dec(v___y_801_);
lean_dec_ref(v___y_800_);
lean_dec_ref(v_as_796_);
lean_dec_ref(v_varPos_795_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___boxed(lean_object* v_varPos_808_, lean_object* v_lhs_809_, lean_object* v_rhs_810_, lean_object* v_tests_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_){
_start:
{
lean_object* v_res_817_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(v_varPos_808_, v_lhs_809_, v_rhs_810_, v_tests_811_, v_a_812_, v_a_813_, v_a_814_, v_a_815_);
v_res_817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_817_, 0, _res.v0);
}
lean_dec(v_a_815_);
lean_dec_ref(v_a_814_);
lean_dec(v_a_813_);
lean_dec_ref(v_a_812_);
lean_dec_ref(v_varPos_808_);
return v_res_817_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go(lean_object* v_varPos_818_, lean_object* v_type_819_, lean_object* v_tests_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_){
_start:
{
if (lean_ptr_tag(v_type_819_) == 7)
{
lean_object* v_binderType_826_; lean_object* v_body_827_; lean_object* v___x_828_; lean_object* v___x_829_; uint8_t v___x_830_; 
v_binderType_826_ = lean_ctor_get(v_type_819_, 1);
v_body_827_ = lean_ctor_get(v_type_819_, 2);
v___x_828_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_829_ = lean_unsigned_to_nat(3u);
v___x_830_ = l_Lean_Expr_isAppOfArity(v_binderType_826_, v___x_828_, v___x_829_);
if (v___x_830_ == 0)
{
v_type_819_ = v_body_827_;
goto _start;
}
else
{
lean_object* v___x_833_; uint8_t v___x_834_; 
v___x_833_ = lean_unsigned_to_nat(0u);
v___x_834_ = lean_expr_has_loose_bvar(v_body_827_, v___x_833_);
if (v___x_834_ == 0)
{
lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___y_838_; uint8_t v___y_839_; 
v___x_835_ = l_Lean_Expr_appFn_x21(v_binderType_826_);
v___x_836_ = l_Lean_Expr_appArg_x21(v___x_835_);
lean_dec_ref(v___x_835_);
v___x_837_ = l_Lean_Expr_appArg_x21(v_binderType_826_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(v_varPos_818_, v___x_836_, v___x_837_, v_tests_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
v___y_838_ = _res.v0;
v___y_839_ = _res.v1;
}
if (v___y_839_ == 0)
{
v_type_819_ = v_body_827_;
v_tests_820_ = v___y_838_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_838_, v___y_839_};
return _res;
}
}
else
{
v_type_819_ = v_body_827_;
goto _start;
}
}
}
else
{
uint8_t v_tag_844_; 
v_tag_844_ = 0;
struct lean_results_1 _res = {v_tests_820_, v_tag_844_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go___boxed(lean_object* v_varPos_845_, lean_object* v_type_846_, lean_object* v_tests_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_){
_start:
{
lean_object* v_res_853_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go(v_varPos_845_, v_type_846_, v_tests_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_);
v_res_853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_853_, 0, _res.v0);
}
lean_dec(v_a_851_);
lean_dec_ref(v_a_850_);
lean_dec(v_a_849_);
lean_dec_ref(v_a_848_);
lean_dec_ref(v_type_846_);
lean_dec_ref(v_varPos_845_);
return v_res_853_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(lean_object* v_varPos_856_, lean_object* v_type_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_){
_start:
{
lean_object* v___x_863_; 
v___x_863_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0));
return l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go(v_varPos_856_, v_type_857_, v___x_863_, v_a_858_, v_a_859_, v_a_860_, v_a_861_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___boxed(lean_object* v_varPos_866_, lean_object* v_type_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_){
_start:
{
lean_object* v_res_873_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_866_, v_type_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_);
v_res_873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_873_, 0, _res.v0);
}
lean_dec(v_a_871_);
lean_dec_ref(v_a_870_);
lean_dec(v_a_869_);
lean_dec_ref(v_a_868_);
lean_dec_ref(v_type_867_);
lean_dec_ref(v_varPos_866_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0_spec__1(lean_object* v_msg_874_){
_start:
{
lean_object* v___x_875_; lean_object* v___x_876_; 
v___x_875_ = lean_unsigned_to_nat(0u);
v___x_876_ = lean_panic_fn_borrowed(v___x_875_, v_msg_874_);
return v___x_876_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v___x_880_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__2));
v___x_881_ = lean_unsigned_to_nat(11u);
v___x_882_ = lean_unsigned_to_nat(163u);
v___x_883_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__1));
v___x_884_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__0));
v___x_885_ = l_mkPanicMessageWithDecl(v___x_884_, v___x_883_, v___x_882_, v___x_881_, v___x_880_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0(lean_object* v_a_886_, lean_object* v_x_887_){
_start:
{
if (!lean_is_scalar(v_x_887_))
{
lean_object* v_key_890_; lean_object* v_value_891_; lean_object* v_tail_892_; uint8_t v___x_893_; 
v_key_890_ = lean_ctor_get(v_x_887_, 0);
v_value_891_ = lean_ctor_get(v_x_887_, 1);
v_tail_892_ = lean_ctor_get(v_x_887_, 2);
v___x_893_ = l_Lean_instBEqFVarId_beq(v_key_890_, v_a_886_);
if (v___x_893_ == 0)
{
v_x_887_ = v_tail_892_;
goto _start;
}
else
{
lean_inc(v_value_891_);
return v_value_891_;
}
}
else
{
lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_888_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3);
v___x_889_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0_spec__1(v___x_888_);
return v___x_889_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___boxed(lean_object* v_a_895_, lean_object* v_x_896_){
_start:
{
lean_object* v_res_897_; 
v_res_897_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0(v_a_895_, v_x_896_);
lean_dec(v_x_896_);
lean_dec(v_a_895_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(lean_object* v_m_898_, lean_object* v_a_899_){
_start:
{
lean_object* v_buckets_900_; lean_object* v___x_901_; uint64_t v___x_902_; uint64_t v___x_903_; uint64_t v___x_904_; uint64_t v_fold_905_; uint64_t v___x_906_; uint64_t v___x_907_; uint64_t v___x_908_; size_t v___x_909_; size_t v___x_910_; size_t v___x_911_; size_t v___x_912_; size_t v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v_buckets_900_ = lean_ctor_get(v_m_898_, 1);
v___x_901_ = lean_array_get_size(v_buckets_900_);
v___x_902_ = l_Lean_instHashableFVarId_hash(v_a_899_);
v___x_903_ = 32ULL;
v___x_904_ = lean_uint64_shift_right(v___x_902_, v___x_903_);
v_fold_905_ = lean_uint64_xor(v___x_902_, v___x_904_);
v___x_906_ = 16ULL;
v___x_907_ = lean_uint64_shift_right(v_fold_905_, v___x_906_);
v___x_908_ = lean_uint64_xor(v_fold_905_, v___x_907_);
v___x_909_ = lean_uint64_to_usize(v___x_908_);
v___x_910_ = lean_usize_of_nat(v___x_901_);
v___x_911_ = ((size_t)1ULL);
v___x_912_ = lean_usize_sub(v___x_910_, v___x_911_);
v___x_913_ = lean_usize_land(v___x_909_, v___x_912_);
v___x_914_ = lean_array_uget_borrowed(v_buckets_900_, v___x_913_);
v___x_915_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0(v_a_899_, v___x_914_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0___boxed(lean_object* v_m_916_, lean_object* v_a_917_){
_start:
{
lean_object* v_res_918_; 
v_res_918_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_m_916_, v_a_917_);
lean_dec(v_a_917_);
lean_dec_ref(v_m_916_);
return v_res_918_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(lean_object* v_index_919_, lean_object* v_x_920_, lean_object* v_x_921_){
_start:
{
lean_object* v_fst_922_; lean_object* v_fst_923_; lean_object* v_varPos_924_; lean_object* v___x_925_; lean_object* v___x_926_; uint8_t v___x_927_; 
v_fst_922_ = lean_ctor_get(v_x_920_, 0);
v_fst_923_ = lean_ctor_get(v_x_921_, 0);
v_varPos_924_ = lean_ctor_get(v_index_919_, 0);
v___x_925_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_924_, v_fst_922_);
v___x_926_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_924_, v_fst_923_);
v___x_927_ = lean_nat_dec_lt(v___x_925_, v___x_926_);
lean_dec(v___x_926_);
lean_dec(v___x_925_);
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0___boxed(lean_object* v_index_928_, lean_object* v_x_929_, lean_object* v_x_930_){
_start:
{
uint8_t v_res_931_; lean_object* v_r_932_; 
v_res_931_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(v_index_928_, v_x_929_, v_x_930_);
lean_dec_ref(v_x_930_);
lean_dec_ref(v_x_929_);
lean_dec_ref(v_index_928_);
v_r_932_ = lean_box(v_res_931_);
return v_r_932_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(lean_object* v_index_933_, lean_object* v_as_934_, size_t v_lo_935_, size_t v_hi_936_, size_t v_i_937_, size_t v_k_938_){
_start:
{
uint8_t v___x_939_; 
v___x_939_ = lean_usize_dec_lt(v_k_938_, v_hi_936_);
if (v___x_939_ == 0)
{
uint8_t v___x_940_; 
v___x_940_ = lean_usize_dec_eq(v_lo_935_, v_hi_936_);
if (v___x_940_ == 0)
{
lean_object* v_as_941_; uint8_t v___x_942_; 
v_as_941_ = lean_array_uswap(v_as_934_, v_i_937_, v_hi_936_);
v___x_942_ = lean_usize_dec_le(v_hi_936_, v_i_937_);
if (v___x_942_ == 0)
{
lean_object* v___x_943_; size_t v___x_944_; size_t v___x_945_; 
v___x_943_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_933_, v_as_941_, v_lo_935_, v_i_937_, v_lo_935_, v_lo_935_);
v___x_944_ = ((size_t)1ULL);
v___x_945_ = lean_usize_add(v_i_937_, v___x_944_);
v_as_934_ = v___x_943_;
v_lo_935_ = v___x_945_;
v_i_937_ = v___x_945_;
v_k_938_ = v___x_945_;
goto _start;
}
else
{
return v_as_941_;
}
}
else
{
return v_as_934_;
}
}
else
{
lean_object* v___y_948_; uint8_t v___x_960_; 
v___x_960_ = lean_usize_dec_eq(v_k_938_, v_lo_935_);
if (v___x_960_ == 0)
{
v___y_948_ = v_as_934_;
goto v___jp_947_;
}
else
{
size_t v___x_961_; size_t v___x_962_; size_t v___x_963_; size_t v_mid_964_; lean_object* v___y_966_; lean_object* v___y_972_; lean_object* v___x_977_; lean_object* v___x_978_; uint8_t v___x_979_; 
v___x_961_ = lean_usize_sub(v_hi_936_, v_lo_935_);
v___x_962_ = ((size_t)1ULL);
v___x_963_ = lean_usize_shift_right(v___x_961_, v___x_962_);
v_mid_964_ = lean_usize_add(v_lo_935_, v___x_963_);
v___x_977_ = lean_array_uget_borrowed(v_as_934_, v_mid_964_);
v___x_978_ = lean_array_uget_borrowed(v_as_934_, v_lo_935_);
v___x_979_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(v_index_933_, v___x_977_, v___x_978_);
if (v___x_979_ == 0)
{
v___y_972_ = v_as_934_;
goto v___jp_971_;
}
else
{
lean_object* v___x_980_; 
v___x_980_ = lean_array_uswap(v_as_934_, v_lo_935_, v_mid_964_);
v___y_972_ = v___x_980_;
goto v___jp_971_;
}
v___jp_965_:
{
lean_object* v___x_967_; lean_object* v___x_968_; uint8_t v___x_969_; 
v___x_967_ = lean_array_uget_borrowed(v___y_966_, v_mid_964_);
v___x_968_ = lean_array_uget_borrowed(v___y_966_, v_hi_936_);
v___x_969_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(v_index_933_, v___x_967_, v___x_968_);
if (v___x_969_ == 0)
{
v___y_948_ = v___y_966_;
goto v___jp_947_;
}
else
{
lean_object* v___x_970_; 
v___x_970_ = lean_array_uswap(v___y_966_, v_mid_964_, v_hi_936_);
v___y_948_ = v___x_970_;
goto v___jp_947_;
}
}
v___jp_971_:
{
lean_object* v___x_973_; lean_object* v___x_974_; uint8_t v___x_975_; 
v___x_973_ = lean_array_uget_borrowed(v___y_972_, v_hi_936_);
v___x_974_ = lean_array_uget_borrowed(v___y_972_, v_lo_935_);
v___x_975_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(v_index_933_, v___x_973_, v___x_974_);
if (v___x_975_ == 0)
{
v___y_966_ = v___y_972_;
goto v___jp_965_;
}
else
{
lean_object* v___x_976_; 
v___x_976_ = lean_array_uswap(v___y_972_, v_lo_935_, v_hi_936_);
v___y_966_ = v___x_976_;
goto v___jp_965_;
}
}
}
v___jp_947_:
{
lean_object* v___x_949_; lean_object* v___x_950_; uint8_t v___x_951_; 
v___x_949_ = lean_array_uget_borrowed(v___y_948_, v_k_938_);
v___x_950_ = lean_array_uget_borrowed(v___y_948_, v_hi_936_);
v___x_951_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(v_index_933_, v___x_949_, v___x_950_);
if (v___x_951_ == 0)
{
size_t v___x_952_; size_t v___x_953_; 
v___x_952_ = ((size_t)1ULL);
v___x_953_ = lean_usize_add(v_k_938_, v___x_952_);
v_as_934_ = v___y_948_;
v_k_938_ = v___x_953_;
goto _start;
}
else
{
lean_object* v___x_955_; size_t v___x_956_; size_t v___x_957_; size_t v___x_958_; 
v___x_955_ = lean_array_uswap(v___y_948_, v_i_937_, v_k_938_);
v___x_956_ = ((size_t)1ULL);
v___x_957_ = lean_usize_add(v_i_937_, v___x_956_);
v___x_958_ = lean_usize_add(v_k_938_, v___x_956_);
v_as_934_ = v___x_955_;
v_i_937_ = v___x_957_;
v_k_938_ = v___x_958_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___boxed(lean_object* v_index_981_, lean_object* v_as_982_, lean_object* v_lo_983_, lean_object* v_hi_984_, lean_object* v_i_985_, lean_object* v_k_986_){
_start:
{
size_t v_lo_boxed_987_; size_t v_hi_boxed_988_; size_t v_i_boxed_989_; size_t v_k_boxed_990_; lean_object* v_res_991_; 
v_lo_boxed_987_ = lean_unbox_usize(v_lo_983_);
lean_dec(v_lo_983_);
v_hi_boxed_988_ = lean_unbox_usize(v_hi_984_);
lean_dec(v_hi_984_);
v_i_boxed_989_ = lean_unbox_usize(v_i_985_);
lean_dec(v_i_985_);
v_k_boxed_990_ = lean_unbox_usize(v_k_986_);
lean_dec(v_k_986_);
v_res_991_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_981_, v_as_982_, v_lo_boxed_987_, v_hi_boxed_988_, v_i_boxed_989_, v_k_boxed_990_);
lean_dec_ref(v_index_981_);
return v_res_991_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(lean_object* v_index_992_, lean_object* v_tests_993_){
_start:
{
lean_object* v___x_994_; lean_object* v___x_995_; uint8_t v___x_996_; 
v___x_994_ = lean_array_get_size(v_tests_993_);
v___x_995_ = lean_unsigned_to_nat(0u);
v___x_996_ = lean_nat_dec_eq(v___x_994_, v___x_995_);
if (v___x_996_ == 0)
{
lean_object* v___f_997_; lean_object* v___y_999_; lean_object* v___y_1000_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___y_1011_; uint8_t v___x_1013_; 
lean_inc_ref(v_index_992_);
v___f_997_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0___boxed), 3, 1);
lean_closure_set(v___f_997_, 0, v_index_992_);
v___x_1008_ = lean_unsigned_to_nat(1u);
v___x_1009_ = lean_nat_sub(v___x_994_, v___x_1008_);
v___x_1013_ = lean_nat_dec_le(v___x_995_, v___x_1009_);
if (v___x_1013_ == 0)
{
lean_inc(v___x_1009_);
v___y_1011_ = v___x_1009_;
goto v___jp_1010_;
}
else
{
v___y_1011_ = v___x_995_;
goto v___jp_1010_;
}
v___jp_998_:
{
size_t v___x_1001_; lean_object* v___x_1002_; uint8_t v___x_1003_; 
v___x_1001_ = lean_usize_of_nat(v___x_994_);
v___x_1002_ = lean_usize_to_nat(v___x_1001_);
v___x_1003_ = lean_nat_dec_eq(v___x_1002_, v___x_994_);
lean_dec(v___x_1002_);
if (v___x_1003_ == 0)
{
lean_object* v___x_1004_; 
lean_dec_ref(v_index_992_);
v___x_1004_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_997_, v___x_994_, v_tests_993_, v___y_999_, v___y_1000_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1000_);
return v___x_1004_;
}
else
{
size_t v_lo_1005_; size_t v_hi_1006_; lean_object* v___x_1007_; 
lean_dec_ref(v___f_997_);
v_lo_1005_ = lean_usize_of_nat(v___y_999_);
lean_dec(v___y_999_);
v_hi_1006_ = lean_usize_of_nat(v___y_1000_);
lean_dec(v___y_1000_);
v___x_1007_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_992_, v_tests_993_, v_lo_1005_, v_hi_1006_, v_lo_1005_, v_lo_1005_);
lean_dec_ref(v_index_992_);
return v___x_1007_;
}
}
v___jp_1010_:
{
uint8_t v___x_1012_; 
v___x_1012_ = lean_nat_dec_le(v___y_1011_, v___x_1009_);
if (v___x_1012_ == 0)
{
lean_dec(v___x_1009_);
lean_inc(v___y_1011_);
v___y_999_ = v___y_1011_;
v___y_1000_ = v___y_1011_;
goto v___jp_998_;
}
else
{
v___y_999_ = v___y_1011_;
v___y_1000_ = v___x_1009_;
goto v___jp_998_;
}
}
}
else
{
lean_dec_ref(v_index_992_);
return v_tests_993_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1(lean_object* v_index_1014_, lean_object* v_n_1015_, lean_object* v_as_1016_, size_t v_lo_1017_, size_t v_hi_1018_, size_t v_i_1019_, size_t v_k_1020_, lean_object* v_hli_1021_, lean_object* v_hik_1022_, lean_object* v_hkh_1023_, lean_object* v_hhn_1024_){
_start:
{
lean_object* v___x_1025_; 
v___x_1025_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1014_, v_as_1016_, v_lo_1017_, v_hi_1018_, v_i_1019_, v_k_1020_);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___boxed(lean_object* v_index_1026_, lean_object* v_n_1027_, lean_object* v_as_1028_, lean_object* v_lo_1029_, lean_object* v_hi_1030_, lean_object* v_i_1031_, lean_object* v_k_1032_, lean_object* v_hli_1033_, lean_object* v_hik_1034_, lean_object* v_hkh_1035_, lean_object* v_hhn_1036_){
_start:
{
size_t v_lo_boxed_1037_; size_t v_hi_boxed_1038_; size_t v_i_boxed_1039_; size_t v_k_boxed_1040_; lean_object* v_res_1041_; 
v_lo_boxed_1037_ = lean_unbox_usize(v_lo_1029_);
lean_dec(v_lo_1029_);
v_hi_boxed_1038_ = lean_unbox_usize(v_hi_1030_);
lean_dec(v_hi_1030_);
v_i_boxed_1039_ = lean_unbox_usize(v_i_1031_);
lean_dec(v_i_1031_);
v_k_boxed_1040_ = lean_unbox_usize(v_k_1032_);
lean_dec(v_k_1032_);
v_res_1041_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1(v_index_1026_, v_n_1027_, v_as_1028_, v_lo_boxed_1037_, v_hi_boxed_1038_, v_i_boxed_1039_, v_k_boxed_1040_, v_hli_1033_, v_hik_1034_, v_hkh_1035_, v_hhn_1036_);
lean_dec(v_n_1027_);
lean_dec_ref(v_index_1026_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(lean_object* v_a_1042_, lean_object* v_b_1043_, lean_object* v_x_1044_){
_start:
{
if (!lean_is_scalar(v_x_1044_))
{
lean_object* v_key_1045_; lean_object* v_value_1046_; lean_object* v_tail_1047_; lean_object* v___x_1049_; uint8_t v_isShared_1050_; uint8_t v_isSharedCheck_1063_; 
v_key_1045_ = lean_ctor_get(v_x_1044_, 0);
v_value_1046_ = lean_ctor_get(v_x_1044_, 1);
v_tail_1047_ = lean_ctor_get(v_x_1044_, 2);
v_isSharedCheck_1063_ = !lean_is_exclusive(v_x_1044_);
if (v_isSharedCheck_1063_ == 0)
{
v___x_1049_ = v_x_1044_;
v_isShared_1050_ = v_isSharedCheck_1063_;
goto v_resetjp_1048_;
}
else
{
lean_inc(v_tail_1047_);
lean_inc(v_value_1046_);
lean_inc(v_key_1045_);
lean_dec(v_x_1044_);
v___x_1049_ = lean_box(0);
v_isShared_1050_ = v_isSharedCheck_1063_;
goto v_resetjp_1048_;
}
v_resetjp_1048_:
{
lean_object* v_fst_1056_; lean_object* v_snd_1057_; lean_object* v_fst_1058_; lean_object* v_snd_1059_; uint8_t v___x_1060_; 
v_fst_1056_ = lean_ctor_get(v_key_1045_, 0);
v_snd_1057_ = lean_ctor_get(v_key_1045_, 1);
v_fst_1058_ = lean_ctor_get(v_a_1042_, 0);
v_snd_1059_ = lean_ctor_get(v_a_1042_, 1);
v___x_1060_ = l_Lean_instBEqFVarId_beq(v_fst_1056_, v_fst_1058_);
if (v___x_1060_ == 0)
{
goto v___jp_1051_;
}
else
{
uint8_t v___x_1061_; 
v___x_1061_ = lean_expr_eqv(v_snd_1057_, v_snd_1059_);
if (v___x_1061_ == 0)
{
goto v___jp_1051_;
}
else
{
lean_object* v___x_1062_; 
lean_del_object(v___x_1049_);
lean_dec(v_value_1046_);
lean_dec(v_key_1045_);
v___x_1062_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1062_, 0, v_a_1042_);
lean_ctor_set(v___x_1062_, 1, v_b_1043_);
lean_ctor_set(v___x_1062_, 2, v_tail_1047_);
return v___x_1062_;
}
}
v___jp_1051_:
{
lean_object* v___x_1052_; lean_object* v___x_1054_; 
v___x_1052_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1042_, v_b_1043_, v_tail_1047_);
if (v_isShared_1050_ == 0)
{
lean_ctor_set(v___x_1049_, 2, v___x_1052_);
v___x_1054_ = v___x_1049_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_key_1045_);
lean_ctor_set(v_reuseFailAlloc_1055_, 1, v_value_1046_);
lean_ctor_set(v_reuseFailAlloc_1055_, 2, v___x_1052_);
v___x_1054_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
return v___x_1054_;
}
}
}
}
else
{
lean_dec(v_b_1043_);
lean_dec_ref(v_a_1042_);
return v_x_1044_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(lean_object* v_x_1064_, lean_object* v_x_1065_){
_start:
{
if (!lean_is_scalar(v_x_1065_))
{
lean_object* v_key_1066_; lean_object* v_value_1067_; lean_object* v_tail_1068_; lean_object* v___x_1070_; uint8_t v_isShared_1071_; uint8_t v_isSharedCheck_1095_; 
v_key_1066_ = lean_ctor_get(v_x_1065_, 0);
v_value_1067_ = lean_ctor_get(v_x_1065_, 1);
v_tail_1068_ = lean_ctor_get(v_x_1065_, 2);
v_isSharedCheck_1095_ = !lean_is_exclusive(v_x_1065_);
if (v_isSharedCheck_1095_ == 0)
{
v___x_1070_ = v_x_1065_;
v_isShared_1071_ = v_isSharedCheck_1095_;
goto v_resetjp_1069_;
}
else
{
lean_inc(v_tail_1068_);
lean_inc(v_value_1067_);
lean_inc(v_key_1066_);
lean_dec(v_x_1065_);
v___x_1070_ = lean_box(0);
v_isShared_1071_ = v_isSharedCheck_1095_;
goto v_resetjp_1069_;
}
v_resetjp_1069_:
{
lean_object* v_fst_1072_; lean_object* v_snd_1073_; lean_object* v___x_1074_; uint64_t v___x_1075_; uint64_t v___x_1076_; uint64_t v___x_1077_; uint64_t v___x_1078_; uint64_t v___x_1079_; uint64_t v_fold_1080_; uint64_t v___x_1081_; uint64_t v___x_1082_; uint64_t v___x_1083_; size_t v___x_1084_; size_t v___x_1085_; size_t v___x_1086_; size_t v___x_1087_; size_t v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1091_; 
v_fst_1072_ = lean_ctor_get(v_key_1066_, 0);
v_snd_1073_ = lean_ctor_get(v_key_1066_, 1);
v___x_1074_ = lean_array_get_size(v_x_1064_);
v___x_1075_ = l_Lean_instHashableFVarId_hash(v_fst_1072_);
v___x_1076_ = l_Lean_Expr_hash(v_snd_1073_);
v___x_1077_ = lean_uint64_mix_hash(v___x_1075_, v___x_1076_);
v___x_1078_ = 32ULL;
v___x_1079_ = lean_uint64_shift_right(v___x_1077_, v___x_1078_);
v_fold_1080_ = lean_uint64_xor(v___x_1077_, v___x_1079_);
v___x_1081_ = 16ULL;
v___x_1082_ = lean_uint64_shift_right(v_fold_1080_, v___x_1081_);
v___x_1083_ = lean_uint64_xor(v_fold_1080_, v___x_1082_);
v___x_1084_ = lean_uint64_to_usize(v___x_1083_);
v___x_1085_ = lean_usize_of_nat(v___x_1074_);
v___x_1086_ = ((size_t)1ULL);
v___x_1087_ = lean_usize_sub(v___x_1085_, v___x_1086_);
v___x_1088_ = lean_usize_land(v___x_1084_, v___x_1087_);
v___x_1089_ = lean_array_uget_borrowed(v_x_1064_, v___x_1088_);
lean_inc(v___x_1089_);
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 2, v___x_1089_);
v___x_1091_ = v___x_1070_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v_key_1066_);
lean_ctor_set(v_reuseFailAlloc_1094_, 1, v_value_1067_);
lean_ctor_set(v_reuseFailAlloc_1094_, 2, v___x_1089_);
v___x_1091_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
lean_object* v___x_1092_; 
v___x_1092_ = lean_array_uset(v_x_1064_, v___x_1088_, v___x_1091_);
v_x_1064_ = v___x_1092_;
v_x_1065_ = v_tail_1068_;
goto _start;
}
}
}
else
{
return v_x_1064_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(lean_object* v_i_1096_, lean_object* v_source_1097_, lean_object* v_target_1098_){
_start:
{
lean_object* v___x_1099_; uint8_t v___x_1100_; 
v___x_1099_ = lean_array_get_size(v_source_1097_);
v___x_1100_ = lean_nat_dec_lt(v_i_1096_, v___x_1099_);
if (v___x_1100_ == 0)
{
lean_dec_ref(v_source_1097_);
lean_dec(v_i_1096_);
return v_target_1098_;
}
else
{
lean_object* v_xs_1101_; lean_object* v_es_1102_; lean_object* v___x_1103_; lean_object* v_source_1104_; lean_object* v_target_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; 
v_xs_1101_ = lean_ensure_exclusive_array(v_source_1097_);
v_es_1102_ = lean_array_fget_borrowed(v_xs_1101_, v_i_1096_);
v___x_1103_ = lean_box(0);
v_source_1104_ = lean_array_fset_exclusive_no_dec(v_xs_1101_, v_i_1096_, v___x_1103_);
v_target_1105_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(v_target_1098_, v_es_1102_);
v___x_1106_ = lean_unsigned_to_nat(1u);
v___x_1107_ = lean_nat_add(v_i_1096_, v___x_1106_);
lean_dec(v_i_1096_);
v_i_1096_ = v___x_1107_;
v_source_1097_ = v_source_1104_;
v_target_1098_ = v_target_1105_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(lean_object* v_data_1109_){
_start:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v_nbuckets_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1110_ = lean_array_get_size(v_data_1109_);
v___x_1111_ = lean_unsigned_to_nat(2u);
v_nbuckets_1112_ = lean_nat_mul(v___x_1110_, v___x_1111_);
v___x_1113_ = lean_unsigned_to_nat(0u);
v___x_1114_ = lean_box(0);
v___x_1115_ = lean_mk_array(v_nbuckets_1112_, v___x_1114_);
v___x_1116_ = lean_array_propagate_mark(v_data_1109_, v___x_1115_);
v___x_1117_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(v___x_1113_, v_data_1109_, v___x_1116_);
return v___x_1117_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(lean_object* v_a_1118_, lean_object* v_x_1119_){
_start:
{
if (!lean_is_scalar(v_x_1119_))
{
lean_object* v_key_1121_; lean_object* v_tail_1122_; lean_object* v_fst_1123_; lean_object* v_snd_1124_; lean_object* v_fst_1125_; lean_object* v_snd_1126_; uint8_t v___x_1127_; 
v_key_1121_ = lean_ctor_get(v_x_1119_, 0);
v_tail_1122_ = lean_ctor_get(v_x_1119_, 2);
v_fst_1123_ = lean_ctor_get(v_key_1121_, 0);
v_snd_1124_ = lean_ctor_get(v_key_1121_, 1);
v_fst_1125_ = lean_ctor_get(v_a_1118_, 0);
v_snd_1126_ = lean_ctor_get(v_a_1118_, 1);
v___x_1127_ = l_Lean_instBEqFVarId_beq(v_fst_1123_, v_fst_1125_);
if (v___x_1127_ == 0)
{
v_x_1119_ = v_tail_1122_;
goto _start;
}
else
{
uint8_t v___x_1129_; 
v___x_1129_ = lean_expr_eqv(v_snd_1124_, v_snd_1126_);
if (v___x_1129_ == 0)
{
v_x_1119_ = v_tail_1122_;
goto _start;
}
else
{
return v___x_1129_;
}
}
}
else
{
uint8_t v___x_1120_; 
v___x_1120_ = 0;
return v___x_1120_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg___boxed(lean_object* v_a_1131_, lean_object* v_x_1132_){
_start:
{
uint8_t v_res_1133_; lean_object* v_r_1134_; 
v_res_1133_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1131_, v_x_1132_);
lean_dec(v_x_1132_);
lean_dec_ref(v_a_1131_);
v_r_1134_ = lean_box(v_res_1133_);
return v_r_1134_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(lean_object* v_m_1135_, lean_object* v_a_1136_, lean_object* v_b_1137_){
_start:
{
lean_object* v_size_1138_; lean_object* v_buckets_1139_; lean_object* v___x_1141_; uint8_t v_isShared_1142_; uint8_t v_isSharedCheck_1186_; 
v_size_1138_ = lean_ctor_get(v_m_1135_, 0);
v_buckets_1139_ = lean_ctor_get(v_m_1135_, 1);
v_isSharedCheck_1186_ = !lean_is_exclusive(v_m_1135_);
if (v_isSharedCheck_1186_ == 0)
{
v___x_1141_ = v_m_1135_;
v_isShared_1142_ = v_isSharedCheck_1186_;
goto v_resetjp_1140_;
}
else
{
lean_inc(v_buckets_1139_);
lean_inc(v_size_1138_);
lean_dec(v_m_1135_);
v___x_1141_ = lean_box(0);
v_isShared_1142_ = v_isSharedCheck_1186_;
goto v_resetjp_1140_;
}
v_resetjp_1140_:
{
lean_object* v_fst_1143_; lean_object* v_snd_1144_; lean_object* v___x_1145_; uint64_t v___x_1146_; uint64_t v___x_1147_; uint64_t v___x_1148_; uint64_t v___x_1149_; uint64_t v___x_1150_; uint64_t v_fold_1151_; uint64_t v___x_1152_; uint64_t v___x_1153_; uint64_t v___x_1154_; size_t v___x_1155_; size_t v___x_1156_; size_t v___x_1157_; size_t v___x_1158_; size_t v___x_1159_; lean_object* v_bkt_1160_; uint8_t v___x_1161_; 
v_fst_1143_ = lean_ctor_get(v_a_1136_, 0);
v_snd_1144_ = lean_ctor_get(v_a_1136_, 1);
v___x_1145_ = lean_array_get_size(v_buckets_1139_);
v___x_1146_ = l_Lean_instHashableFVarId_hash(v_fst_1143_);
v___x_1147_ = l_Lean_Expr_hash(v_snd_1144_);
v___x_1148_ = lean_uint64_mix_hash(v___x_1146_, v___x_1147_);
v___x_1149_ = 32ULL;
v___x_1150_ = lean_uint64_shift_right(v___x_1148_, v___x_1149_);
v_fold_1151_ = lean_uint64_xor(v___x_1148_, v___x_1150_);
v___x_1152_ = 16ULL;
v___x_1153_ = lean_uint64_shift_right(v_fold_1151_, v___x_1152_);
v___x_1154_ = lean_uint64_xor(v_fold_1151_, v___x_1153_);
v___x_1155_ = lean_uint64_to_usize(v___x_1154_);
v___x_1156_ = lean_usize_of_nat(v___x_1145_);
v___x_1157_ = ((size_t)1ULL);
v___x_1158_ = lean_usize_sub(v___x_1156_, v___x_1157_);
v___x_1159_ = lean_usize_land(v___x_1155_, v___x_1158_);
v_bkt_1160_ = lean_array_uget_borrowed(v_buckets_1139_, v___x_1159_);
v___x_1161_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1136_, v_bkt_1160_);
if (v___x_1161_ == 0)
{
lean_object* v___x_1162_; lean_object* v_size_x27_1163_; lean_object* v___x_1164_; lean_object* v_buckets_x27_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; uint8_t v___x_1171_; 
v___x_1162_ = lean_unsigned_to_nat(1u);
v_size_x27_1163_ = lean_nat_add(v_size_1138_, v___x_1162_);
lean_dec(v_size_1138_);
lean_inc(v_bkt_1160_);
v___x_1164_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1164_, 0, v_a_1136_);
lean_ctor_set(v___x_1164_, 1, v_b_1137_);
lean_ctor_set(v___x_1164_, 2, v_bkt_1160_);
v_buckets_x27_1165_ = lean_array_uset(v_buckets_1139_, v___x_1159_, v___x_1164_);
v___x_1166_ = lean_unsigned_to_nat(4u);
v___x_1167_ = lean_nat_mul(v_size_x27_1163_, v___x_1166_);
v___x_1168_ = lean_unsigned_to_nat(3u);
v___x_1169_ = lean_nat_div(v___x_1167_, v___x_1168_);
lean_dec(v___x_1167_);
v___x_1170_ = lean_array_get_size(v_buckets_x27_1165_);
v___x_1171_ = lean_nat_dec_le(v___x_1169_, v___x_1170_);
lean_dec(v___x_1169_);
if (v___x_1171_ == 0)
{
lean_object* v_val_1172_; lean_object* v___x_1174_; 
v_val_1172_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(v_buckets_x27_1165_);
if (v_isShared_1142_ == 0)
{
lean_ctor_set(v___x_1141_, 1, v_val_1172_);
lean_ctor_set(v___x_1141_, 0, v_size_x27_1163_);
v___x_1174_ = v___x_1141_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1175_; 
v_reuseFailAlloc_1175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1175_, 0, v_size_x27_1163_);
lean_ctor_set(v_reuseFailAlloc_1175_, 1, v_val_1172_);
v___x_1174_ = v_reuseFailAlloc_1175_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
return v___x_1174_;
}
}
else
{
lean_object* v___x_1177_; 
if (v_isShared_1142_ == 0)
{
lean_ctor_set(v___x_1141_, 1, v_buckets_x27_1165_);
lean_ctor_set(v___x_1141_, 0, v_size_x27_1163_);
v___x_1177_ = v___x_1141_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v_size_x27_1163_);
lean_ctor_set(v_reuseFailAlloc_1178_, 1, v_buckets_x27_1165_);
v___x_1177_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
return v___x_1177_;
}
}
}
else
{
lean_object* v___x_1179_; lean_object* v_buckets_x27_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1184_; 
lean_inc(v_bkt_1160_);
v___x_1179_ = lean_box(0);
v_buckets_x27_1180_ = lean_array_uset(v_buckets_1139_, v___x_1159_, v___x_1179_);
v___x_1181_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1136_, v_b_1137_, v_bkt_1160_);
v___x_1182_ = lean_array_uset(v_buckets_x27_1180_, v___x_1159_, v___x_1181_);
if (v_isShared_1142_ == 0)
{
lean_ctor_set(v___x_1141_, 1, v___x_1182_);
v___x_1184_ = v___x_1141_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v_size_1138_);
lean_ctor_set(v_reuseFailAlloc_1185_, 1, v___x_1182_);
v___x_1184_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
return v___x_1184_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(lean_object* v_a_1187_, lean_object* v_x_1188_){
_start:
{
if (!lean_is_scalar(v_x_1188_))
{
lean_object* v_key_1190_; lean_object* v_value_1191_; lean_object* v_tail_1192_; lean_object* v_fst_1193_; lean_object* v_snd_1194_; lean_object* v_fst_1195_; lean_object* v_snd_1196_; uint8_t v___x_1197_; 
v_key_1190_ = lean_ctor_get(v_x_1188_, 0);
v_value_1191_ = lean_ctor_get(v_x_1188_, 1);
v_tail_1192_ = lean_ctor_get(v_x_1188_, 2);
v_fst_1193_ = lean_ctor_get(v_key_1190_, 0);
v_snd_1194_ = lean_ctor_get(v_key_1190_, 1);
v_fst_1195_ = lean_ctor_get(v_a_1187_, 0);
v_snd_1196_ = lean_ctor_get(v_a_1187_, 1);
v___x_1197_ = l_Lean_instBEqFVarId_beq(v_fst_1193_, v_fst_1195_);
if (v___x_1197_ == 0)
{
v_x_1188_ = v_tail_1192_;
goto _start;
}
else
{
uint8_t v___x_1199_; 
v___x_1199_ = lean_expr_eqv(v_snd_1194_, v_snd_1196_);
if (v___x_1199_ == 0)
{
v_x_1188_ = v_tail_1192_;
goto _start;
}
else
{
lean_object* v___x_1201_; 
lean_inc(v_value_1191_);
v___x_1201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1201_, 0, v_value_1191_);
return v___x_1201_;
}
}
}
else
{
lean_object* v___x_1189_; 
v___x_1189_ = lean_box(0);
return v___x_1189_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg___boxed(lean_object* v_a_1202_, lean_object* v_x_1203_){
_start:
{
lean_object* v_res_1204_; 
v_res_1204_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1202_, v_x_1203_);
lean_dec(v_x_1203_);
lean_dec_ref(v_a_1202_);
return v_res_1204_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(lean_object* v_m_1205_, lean_object* v_a_1206_){
_start:
{
lean_object* v_buckets_1207_; lean_object* v_fst_1208_; lean_object* v_snd_1209_; lean_object* v___x_1210_; uint64_t v___x_1211_; uint64_t v___x_1212_; uint64_t v___x_1213_; uint64_t v___x_1214_; uint64_t v___x_1215_; uint64_t v_fold_1216_; uint64_t v___x_1217_; uint64_t v___x_1218_; uint64_t v___x_1219_; size_t v___x_1220_; size_t v___x_1221_; size_t v___x_1222_; size_t v___x_1223_; size_t v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; 
v_buckets_1207_ = lean_ctor_get(v_m_1205_, 1);
v_fst_1208_ = lean_ctor_get(v_a_1206_, 0);
v_snd_1209_ = lean_ctor_get(v_a_1206_, 1);
v___x_1210_ = lean_array_get_size(v_buckets_1207_);
v___x_1211_ = l_Lean_instHashableFVarId_hash(v_fst_1208_);
v___x_1212_ = l_Lean_Expr_hash(v_snd_1209_);
v___x_1213_ = lean_uint64_mix_hash(v___x_1211_, v___x_1212_);
v___x_1214_ = 32ULL;
v___x_1215_ = lean_uint64_shift_right(v___x_1213_, v___x_1214_);
v_fold_1216_ = lean_uint64_xor(v___x_1213_, v___x_1215_);
v___x_1217_ = 16ULL;
v___x_1218_ = lean_uint64_shift_right(v_fold_1216_, v___x_1217_);
v___x_1219_ = lean_uint64_xor(v_fold_1216_, v___x_1218_);
v___x_1220_ = lean_uint64_to_usize(v___x_1219_);
v___x_1221_ = lean_usize_of_nat(v___x_1210_);
v___x_1222_ = ((size_t)1ULL);
v___x_1223_ = lean_usize_sub(v___x_1221_, v___x_1222_);
v___x_1224_ = lean_usize_land(v___x_1220_, v___x_1223_);
v___x_1225_ = lean_array_uget_borrowed(v_buckets_1207_, v___x_1224_);
v___x_1226_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1206_, v___x_1225_);
return v___x_1226_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg___boxed(lean_object* v_m_1227_, lean_object* v_a_1228_){
_start:
{
lean_object* v_res_1229_; 
v_res_1229_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_m_1227_, v_a_1228_);
lean_dec_ref(v_a_1228_);
lean_dec_ref(v_m_1227_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(lean_object* v_as_1230_, size_t v_sz_1231_, size_t v_i_1232_, lean_object* v_b_1233_){
_start:
{
lean_object* v_a_1235_; uint8_t v___x_1239_; 
v___x_1239_ = lean_usize_dec_lt(v_i_1232_, v_sz_1231_);
if (v___x_1239_ == 0)
{
return v_b_1233_;
}
else
{
lean_object* v_fst_1240_; lean_object* v_snd_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1277_; 
v_fst_1240_ = lean_ctor_get(v_b_1233_, 0);
v_snd_1241_ = lean_ctor_get(v_b_1233_, 1);
v_isSharedCheck_1277_ = !lean_is_exclusive(v_b_1233_);
if (v_isSharedCheck_1277_ == 0)
{
v___x_1243_ = v_b_1233_;
v_isShared_1244_ = v_isSharedCheck_1277_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_snd_1241_);
lean_inc(v_fst_1240_);
lean_dec(v_b_1233_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1277_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v_children_1247_; lean_object* v_a_1248_; lean_object* v___x_1249_; 
v___x_1245_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_1246_ = lean_array_get_borrowed(v___x_1245_, v_fst_1240_, v_snd_1241_);
v_children_1247_ = lean_ctor_get(v___x_1246_, 1);
v_a_1248_ = lean_array_uget_borrowed(v_as_1230_, v_i_1232_);
v___x_1249_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_children_1247_, v_a_1248_);
if (lean_obj_tag(v___x_1249_) == 1)
{
lean_object* v_val_1250_; lean_object* v___x_1252_; 
lean_dec(v_snd_1241_);
v_val_1250_ = lean_ctor_get(v___x_1249_, 0);
lean_inc(v_val_1250_);
lean_dec_ref_known(v___x_1249_, 1);
if (v_isShared_1244_ == 0)
{
lean_ctor_set(v___x_1243_, 1, v_val_1250_);
v___x_1252_ = v___x_1243_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_fst_1240_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v_val_1250_);
v___x_1252_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
v_a_1235_ = v___x_1252_;
goto v___jp_1234_;
}
}
else
{
lean_object* v___x_1254_; lean_object* v___y_1256_; uint8_t v___x_1262_; 
lean_dec(v___x_1249_);
v___x_1254_ = lean_array_get_size(v_fst_1240_);
v___x_1262_ = lean_nat_dec_lt(v_snd_1241_, v___x_1254_);
if (v___x_1262_ == 0)
{
lean_dec(v_snd_1241_);
v___y_1256_ = v_fst_1240_;
goto v___jp_1255_;
}
else
{
lean_object* v_v_1263_; lean_object* v_hyps_1264_; lean_object* v_children_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1276_; 
v_v_1263_ = lean_array_fget(v_fst_1240_, v_snd_1241_);
v_hyps_1264_ = lean_ctor_get(v_v_1263_, 0);
v_children_1265_ = lean_ctor_get(v_v_1263_, 1);
v_isSharedCheck_1276_ = !lean_is_exclusive(v_v_1263_);
if (v_isSharedCheck_1276_ == 0)
{
v___x_1267_ = v_v_1263_;
v_isShared_1268_ = v_isSharedCheck_1276_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_children_1265_);
lean_inc(v_hyps_1264_);
lean_dec(v_v_1263_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1276_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v___x_1269_; lean_object* v_xs_x27_1270_; lean_object* v___x_1271_; lean_object* v___x_1273_; 
v___x_1269_ = lean_box(0);
v_xs_x27_1270_ = lean_array_fset(v_fst_1240_, v_snd_1241_, v___x_1269_);
lean_inc(v_a_1248_);
v___x_1271_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(v_children_1265_, v_a_1248_, v___x_1254_);
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 1, v___x_1271_);
v___x_1273_ = v___x_1267_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v_hyps_1264_);
lean_ctor_set(v_reuseFailAlloc_1275_, 1, v___x_1271_);
v___x_1273_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
lean_object* v___x_1274_; 
v___x_1274_ = lean_array_fset(v_xs_x27_1270_, v_snd_1241_, v___x_1273_);
lean_dec(v_snd_1241_);
v___y_1256_ = v___x_1274_;
goto v___jp_1255_;
}
}
}
v___jp_1255_:
{
lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1260_; 
v___x_1257_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3);
v___x_1258_ = lean_array_push(v___y_1256_, v___x_1257_);
if (v_isShared_1244_ == 0)
{
lean_ctor_set(v___x_1243_, 1, v___x_1254_);
lean_ctor_set(v___x_1243_, 0, v___x_1258_);
v___x_1260_ = v___x_1243_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v___x_1258_);
lean_ctor_set(v_reuseFailAlloc_1261_, 1, v___x_1254_);
v___x_1260_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
v_a_1235_ = v___x_1260_;
goto v___jp_1234_;
}
}
}
}
}
v___jp_1234_:
{
size_t v___x_1236_; size_t v___x_1237_; 
v___x_1236_ = ((size_t)1ULL);
v___x_1237_ = lean_usize_add(v_i_1232_, v___x_1236_);
v_i_1232_ = v___x_1237_;
v_b_1233_ = v_a_1235_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2___boxed(lean_object* v_as_1278_, lean_object* v_sz_1279_, lean_object* v_i_1280_, lean_object* v_b_1281_){
_start:
{
size_t v_sz_boxed_1282_; size_t v_i_boxed_1283_; lean_object* v_res_1284_; 
v_sz_boxed_1282_ = lean_unbox_usize(v_sz_1279_);
lean_dec(v_sz_1279_);
v_i_boxed_1283_ = lean_unbox_usize(v_i_1280_);
lean_dec(v_i_1280_);
v_res_1284_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(v_as_1278_, v_sz_boxed_1282_, v_i_boxed_1283_, v_b_1281_);
lean_dec_ref(v_as_1278_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(lean_object* v_index_1285_, lean_object* v_fvarId_1286_, lean_object* v_tests_1287_){
_start:
{
lean_object* v_varPos_1288_; lean_object* v_nodes_1289_; lean_object* v_tests_1290_; lean_object* v_i_1291_; lean_object* v___x_1292_; size_t v_sz_1293_; size_t v___x_1294_; lean_object* v___x_1295_; lean_object* v_fst_1296_; lean_object* v_snd_1297_; lean_object* v___x_1299_; uint8_t v_isShared_1300_; uint8_t v_isSharedCheck_1323_; 
v_varPos_1288_ = lean_ctor_get(v_index_1285_, 0);
lean_inc_ref(v_varPos_1288_);
v_nodes_1289_ = lean_ctor_get(v_index_1285_, 1);
lean_inc_ref(v_nodes_1289_);
v_tests_1290_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(v_index_1285_, v_tests_1287_);
v_i_1291_ = lean_unsigned_to_nat(0u);
v___x_1292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1292_, 0, v_nodes_1289_);
lean_ctor_set(v___x_1292_, 1, v_i_1291_);
v_sz_1293_ = lean_array_size(v_tests_1290_);
v___x_1294_ = ((size_t)0ULL);
v___x_1295_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(v_tests_1290_, v_sz_1293_, v___x_1294_, v___x_1292_);
lean_dec_ref(v_tests_1290_);
v_fst_1296_ = lean_ctor_get(v___x_1295_, 0);
v_snd_1297_ = lean_ctor_get(v___x_1295_, 1);
v_isSharedCheck_1323_ = !lean_is_exclusive(v___x_1295_);
if (v_isSharedCheck_1323_ == 0)
{
v___x_1299_ = v___x_1295_;
v_isShared_1300_ = v_isSharedCheck_1323_;
goto v_resetjp_1298_;
}
else
{
lean_inc(v_snd_1297_);
lean_inc(v_fst_1296_);
lean_dec(v___x_1295_);
v___x_1299_ = lean_box(0);
v_isShared_1300_ = v_isSharedCheck_1323_;
goto v_resetjp_1298_;
}
v_resetjp_1298_:
{
lean_object* v___x_1301_; uint8_t v___x_1302_; 
v___x_1301_ = lean_array_get_size(v_fst_1296_);
v___x_1302_ = lean_nat_dec_lt(v_snd_1297_, v___x_1301_);
if (v___x_1302_ == 0)
{
lean_object* v___x_1304_; 
lean_dec(v_snd_1297_);
lean_dec(v_fvarId_1286_);
if (v_isShared_1300_ == 0)
{
lean_ctor_set(v___x_1299_, 1, v_fst_1296_);
lean_ctor_set(v___x_1299_, 0, v_varPos_1288_);
v___x_1304_ = v___x_1299_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v_varPos_1288_);
lean_ctor_set(v_reuseFailAlloc_1305_, 1, v_fst_1296_);
v___x_1304_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
return v___x_1304_;
}
}
else
{
lean_object* v_v_1306_; lean_object* v_hyps_1307_; lean_object* v_children_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1322_; 
v_v_1306_ = lean_array_fget(v_fst_1296_, v_snd_1297_);
v_hyps_1307_ = lean_ctor_get(v_v_1306_, 0);
v_children_1308_ = lean_ctor_get(v_v_1306_, 1);
v_isSharedCheck_1322_ = !lean_is_exclusive(v_v_1306_);
if (v_isSharedCheck_1322_ == 0)
{
v___x_1310_ = v_v_1306_;
v_isShared_1311_ = v_isSharedCheck_1322_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_children_1308_);
lean_inc(v_hyps_1307_);
lean_dec(v_v_1306_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1322_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v___x_1312_; lean_object* v_xs_x27_1313_; lean_object* v___x_1314_; lean_object* v___x_1316_; 
v___x_1312_ = lean_box(0);
v_xs_x27_1313_ = lean_array_fset(v_fst_1296_, v_snd_1297_, v___x_1312_);
v___x_1314_ = lean_array_push(v_hyps_1307_, v_fvarId_1286_);
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 0, v___x_1314_);
v___x_1316_ = v___x_1310_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v___x_1314_);
lean_ctor_set(v_reuseFailAlloc_1321_, 1, v_children_1308_);
v___x_1316_ = v_reuseFailAlloc_1321_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
lean_object* v___x_1317_; lean_object* v___x_1319_; 
v___x_1317_ = lean_array_fset(v_xs_x27_1313_, v_snd_1297_, v___x_1316_);
lean_dec(v_snd_1297_);
if (v_isShared_1300_ == 0)
{
lean_ctor_set(v___x_1299_, 1, v___x_1317_);
lean_ctor_set(v___x_1299_, 0, v_varPos_1288_);
v___x_1319_ = v___x_1299_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_varPos_1288_);
lean_ctor_set(v_reuseFailAlloc_1320_, 1, v___x_1317_);
v___x_1319_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
return v___x_1319_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0(lean_object* v_00_u03b2_1324_, lean_object* v_m_1325_, lean_object* v_a_1326_){
_start:
{
lean_object* v___x_1327_; 
v___x_1327_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_m_1325_, v_a_1326_);
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___boxed(lean_object* v_00_u03b2_1328_, lean_object* v_m_1329_, lean_object* v_a_1330_){
_start:
{
lean_object* v_res_1331_; 
v_res_1331_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0(v_00_u03b2_1328_, v_m_1329_, v_a_1330_);
lean_dec_ref(v_a_1330_);
lean_dec_ref(v_m_1329_);
return v_res_1331_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1(lean_object* v_00_u03b2_1332_, lean_object* v_m_1333_, lean_object* v_a_1334_, lean_object* v_b_1335_){
_start:
{
lean_object* v___x_1336_; 
v___x_1336_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(v_m_1333_, v_a_1334_, v_b_1335_);
return v___x_1336_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0(lean_object* v_00_u03b2_1337_, lean_object* v_a_1338_, lean_object* v_x_1339_){
_start:
{
lean_object* v___x_1340_; 
v___x_1340_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1338_, v_x_1339_);
return v___x_1340_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1341_, lean_object* v_a_1342_, lean_object* v_x_1343_){
_start:
{
lean_object* v_res_1344_; 
v_res_1344_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0(v_00_u03b2_1341_, v_a_1342_, v_x_1343_);
lean_dec(v_x_1343_);
lean_dec_ref(v_a_1342_);
return v_res_1344_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2(lean_object* v_00_u03b2_1345_, lean_object* v_a_1346_, lean_object* v_x_1347_){
_start:
{
uint8_t v___x_1348_; 
v___x_1348_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1346_, v_x_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1349_, lean_object* v_a_1350_, lean_object* v_x_1351_){
_start:
{
uint8_t v_res_1352_; lean_object* v_r_1353_; 
v_res_1352_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2(v_00_u03b2_1349_, v_a_1350_, v_x_1351_);
lean_dec(v_x_1351_);
lean_dec_ref(v_a_1350_);
v_r_1353_ = lean_box(v_res_1352_);
return v_r_1353_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3(lean_object* v_00_u03b2_1354_, lean_object* v_data_1355_){
_start:
{
lean_object* v___x_1356_; 
v___x_1356_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(v_data_1355_);
return v___x_1356_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4(lean_object* v_00_u03b2_1357_, lean_object* v_a_1358_, lean_object* v_b_1359_, lean_object* v_x_1360_){
_start:
{
lean_object* v___x_1361_; 
v___x_1361_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1358_, v_b_1359_, v_x_1360_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_1362_, lean_object* v_i_1363_, lean_object* v_source_1364_, lean_object* v_target_1365_){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(v_i_1363_, v_source_1364_, v_target_1365_);
return v___x_1366_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_1367_, lean_object* v_x_1368_, lean_object* v_x_1369_){
_start:
{
lean_object* v___x_1370_; 
v___x_1370_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(v_x_1368_, v_x_1369_);
return v___x_1370_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(lean_object* v_e_1371_, lean_object* v___y_1372_){
_start:
{
uint8_t v___x_1374_; 
v___x_1374_ = l_Lean_Expr_hasMVar(v_e_1371_);
if (v___x_1374_ == 0)
{
uint8_t v_tag_1375_; 
v_tag_1375_ = 0;
struct lean_results_1 _res = {v_e_1371_, v_tag_1375_};
return _res;
}
else
{
lean_object* v___x_1376_; lean_object* v_mctx_1377_; lean_object* v___x_1378_; lean_object* v_fst_1379_; lean_object* v_snd_1380_; lean_object* v___x_1381_; lean_object* v_cache_1382_; lean_object* v_zetaDeltaFVarIds_1383_; lean_object* v_postponed_1384_; lean_object* v_diag_1385_; lean_object* v___x_1387_; uint8_t v_isShared_1388_; uint8_t v_isSharedCheck_1394_; 
v___x_1376_ = lean_st_ref_get(v___y_1372_);
v_mctx_1377_ = lean_ctor_get(v___x_1376_, 0);
lean_inc_ref(v_mctx_1377_);
lean_dec(v___x_1376_);
v___x_1378_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1371_, v_mctx_1377_);
v_fst_1379_ = lean_ctor_get(v___x_1378_, 0);
lean_inc(v_fst_1379_);
v_snd_1380_ = lean_ctor_get(v___x_1378_, 1);
lean_inc(v_snd_1380_);
lean_dec_ref(v___x_1378_);
v___x_1381_ = lean_st_ref_take(v___y_1372_);
v_cache_1382_ = lean_ctor_get(v___x_1381_, 1);
v_zetaDeltaFVarIds_1383_ = lean_ctor_get(v___x_1381_, 2);
v_postponed_1384_ = lean_ctor_get(v___x_1381_, 3);
v_diag_1385_ = lean_ctor_get(v___x_1381_, 4);
v_isSharedCheck_1394_ = !lean_is_exclusive(v___x_1381_);
if (v_isSharedCheck_1394_ == 0)
{
lean_object* v_unused_1395_; 
v_unused_1395_ = lean_ctor_get(v___x_1381_, 0);
lean_dec(v_unused_1395_);
v___x_1387_ = v___x_1381_;
v_isShared_1388_ = v_isSharedCheck_1394_;
goto v_resetjp_1386_;
}
else
{
lean_inc(v_diag_1385_);
lean_inc(v_postponed_1384_);
lean_inc(v_zetaDeltaFVarIds_1383_);
lean_inc(v_cache_1382_);
lean_dec(v___x_1381_);
v___x_1387_ = lean_box(0);
v_isShared_1388_ = v_isSharedCheck_1394_;
goto v_resetjp_1386_;
}
v_resetjp_1386_:
{
lean_object* v___x_1390_; 
if (v_isShared_1388_ == 0)
{
lean_ctor_set(v___x_1387_, 0, v_snd_1380_);
v___x_1390_ = v___x_1387_;
goto v_reusejp_1389_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v_snd_1380_);
lean_ctor_set(v_reuseFailAlloc_1393_, 1, v_cache_1382_);
lean_ctor_set(v_reuseFailAlloc_1393_, 2, v_zetaDeltaFVarIds_1383_);
lean_ctor_set(v_reuseFailAlloc_1393_, 3, v_postponed_1384_);
lean_ctor_set(v_reuseFailAlloc_1393_, 4, v_diag_1385_);
v___x_1390_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1389_;
}
v_reusejp_1389_:
{
lean_object* v___x_1391_; uint8_t v_tag_1392_; 
v___x_1391_ = lean_st_ref_put(v___y_1372_, v___x_1390_);
v_tag_1392_ = 0;
struct lean_results_1 _res = {v_fst_1379_, v_tag_1392_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg___boxed(lean_object* v_e_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_){
_start:
{
lean_object* v_res_1399_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v_e_1396_, v___y_1397_);
v_res_1399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1399_, 0, _res.v0);
}
lean_dec(v___y_1397_);
return v_res_1399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0(lean_object* v_e_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v_e_1400_, v___y_1402_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___boxed(lean_object* v_e_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_){
_start:
{
lean_object* v_res_1414_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0(v_e_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_);
v_res_1414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1414_, 0, _res.v0);
}
lean_dec(v___y_1412_);
lean_dec_ref(v___y_1411_);
lean_dec(v___y_1410_);
lean_dec_ref(v___y_1409_);
return v_res_1414_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(lean_object* v_as_1415_, size_t v_sz_1416_, size_t v_i_1417_, lean_object* v_b_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
uint8_t v___x_1424_; 
v___x_1424_ = lean_usize_dec_lt(v_i_1417_, v_sz_1416_);
if (v___x_1424_ == 0)
{
uint8_t v_tag_1425_; 
v_tag_1425_ = 0;
struct lean_results_1 _res = {v_b_1418_, v_tag_1425_};
return _res;
}
else
{
lean_object* v_snd_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1457_; 
v_snd_1426_ = lean_ctor_get(v_b_1418_, 1);
v_isSharedCheck_1457_ = !lean_is_exclusive(v_b_1418_);
if (v_isSharedCheck_1457_ == 0)
{
lean_object* v_unused_1458_; 
v_unused_1458_ = lean_ctor_get(v_b_1418_, 0);
lean_dec(v_unused_1458_);
v___x_1428_ = v_b_1418_;
v_isShared_1429_ = v_isSharedCheck_1457_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_snd_1426_);
lean_dec(v_b_1418_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1457_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v___x_1430_; lean_object* v_a_1432_; lean_object* v_a_1440_; 
v___x_1430_ = lean_box(0);
v_a_1440_ = lean_array_uget_borrowed(v_as_1415_, v_i_1417_);
if (!lean_is_scalar(v_a_1440_))
{
lean_object* v_val_1441_; uint8_t v___x_1442_; 
v_val_1441_ = lean_ctor_get(v_a_1440_, 0);
v___x_1442_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1441_);
if (v___x_1442_ == 0)
{
lean_object* v___x_1443_; lean_object* v___y_1444_; uint8_t v___y_1445_; 
v___x_1443_ = l_Lean_LocalDecl_type(v_val_1441_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1443_, v___y_1420_);
v___y_1444_ = _res.v0;
v___y_1445_ = _res.v1;
}
if (v___y_1445_ == 0)
{
uint8_t v___x_1446_; 
v___x_1446_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___y_1444_);
if (v___x_1446_ == 0)
{
lean_dec(v___y_1444_);
v_a_1432_ = v_snd_1426_;
goto v___jp_1431_;
}
else
{
lean_object* v_varPos_1447_; lean_object* v___y_1448_; uint8_t v___y_1449_; 
v_varPos_1447_ = lean_ctor_get(v_snd_1426_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1447_, v___y_1444_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_);
v___y_1448_ = _res.v0;
v___y_1449_ = _res.v1;
}
lean_dec(v___y_1444_);
if (v___y_1449_ == 0)
{
lean_object* v___x_1450_; lean_object* v___x_1451_; uint8_t v___x_1452_; 
v___x_1450_ = lean_array_get_size(v___y_1448_);
v___x_1451_ = lean_unsigned_to_nat(0u);
v___x_1452_ = lean_nat_dec_eq(v___x_1450_, v___x_1451_);
if (v___x_1452_ == 0)
{
lean_object* v___x_1453_; lean_object* v___x_1454_; 
v___x_1453_ = l_Lean_LocalDecl_fvarId(v_val_1441_);
v___x_1454_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1426_, v___x_1453_, v___y_1448_);
v_a_1432_ = v___x_1454_;
goto v___jp_1431_;
}
else
{
lean_dec(v___y_1448_);
v_a_1432_ = v_snd_1426_;
goto v___jp_1431_;
}
}
else
{
uint8_t v_tag_1455_; 
lean_del_object(v___x_1428_);
lean_dec(v_snd_1426_);
v_tag_1455_ = 1;
struct lean_results_1 _res = {v___y_1448_, v_tag_1455_};
return _res;
}
}
}
else
{
uint8_t v_tag_1456_; 
lean_del_object(v___x_1428_);
lean_dec(v_snd_1426_);
v_tag_1456_ = 1;
struct lean_results_1 _res = {v___y_1444_, v_tag_1456_};
return _res;
}
}
else
{
v_a_1432_ = v_snd_1426_;
goto v___jp_1431_;
}
}
else
{
v_a_1432_ = v_snd_1426_;
goto v___jp_1431_;
}
v___jp_1431_:
{
lean_object* v___x_1434_; 
if (v_isShared_1429_ == 0)
{
lean_ctor_set(v___x_1428_, 1, v_a_1432_);
lean_ctor_set(v___x_1428_, 0, v___x_1430_);
v___x_1434_ = v___x_1428_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v___x_1430_);
lean_ctor_set(v_reuseFailAlloc_1439_, 1, v_a_1432_);
v___x_1434_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
size_t v___x_1435_; size_t v___x_1436_; 
v___x_1435_ = ((size_t)1ULL);
v___x_1436_ = lean_usize_add(v_i_1417_, v___x_1435_);
v_i_1417_ = v___x_1436_;
v_b_1418_ = v___x_1434_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4___boxed(lean_object* v_as_1459_, lean_object* v_sz_1460_, lean_object* v_i_1461_, lean_object* v_b_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_){
_start:
{
size_t v_sz_boxed_1468_; size_t v_i_boxed_1469_; lean_object* v_res_1470_; 
v_sz_boxed_1468_ = lean_unbox_usize(v_sz_1460_);
lean_dec(v_sz_1460_);
v_i_boxed_1469_ = lean_unbox_usize(v_i_1461_);
lean_dec(v_i_1461_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(v_as_1459_, v_sz_boxed_1468_, v_i_boxed_1469_, v_b_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
v_res_1470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1470_, 0, _res.v0);
}
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
lean_dec(v___y_1464_);
lean_dec_ref(v___y_1463_);
lean_dec_ref(v_as_1459_);
return v_res_1470_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(lean_object* v_as_1471_, size_t v_sz_1472_, size_t v_i_1473_, lean_object* v_b_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_){
_start:
{
uint8_t v___x_1480_; 
v___x_1480_ = lean_usize_dec_lt(v_i_1473_, v_sz_1472_);
if (v___x_1480_ == 0)
{
uint8_t v_tag_1481_; 
v_tag_1481_ = 0;
struct lean_results_1 _res = {v_b_1474_, v_tag_1481_};
return _res;
}
else
{
lean_object* v_snd_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1513_; 
v_snd_1482_ = lean_ctor_get(v_b_1474_, 1);
v_isSharedCheck_1513_ = !lean_is_exclusive(v_b_1474_);
if (v_isSharedCheck_1513_ == 0)
{
lean_object* v_unused_1514_; 
v_unused_1514_ = lean_ctor_get(v_b_1474_, 0);
lean_dec(v_unused_1514_);
v___x_1484_ = v_b_1474_;
v_isShared_1485_ = v_isSharedCheck_1513_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_snd_1482_);
lean_dec(v_b_1474_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1513_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v___x_1486_; lean_object* v_a_1488_; lean_object* v_a_1496_; 
v___x_1486_ = lean_box(0);
v_a_1496_ = lean_array_uget_borrowed(v_as_1471_, v_i_1473_);
if (!lean_is_scalar(v_a_1496_))
{
lean_object* v_val_1497_; uint8_t v___x_1498_; 
v_val_1497_ = lean_ctor_get(v_a_1496_, 0);
v___x_1498_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1497_);
if (v___x_1498_ == 0)
{
lean_object* v___x_1499_; lean_object* v___y_1500_; uint8_t v___y_1501_; 
v___x_1499_ = l_Lean_LocalDecl_type(v_val_1497_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1499_, v___y_1476_);
v___y_1500_ = _res.v0;
v___y_1501_ = _res.v1;
}
if (v___y_1501_ == 0)
{
uint8_t v___x_1502_; 
v___x_1502_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___y_1500_);
if (v___x_1502_ == 0)
{
lean_dec(v___y_1500_);
v_a_1488_ = v_snd_1482_;
goto v___jp_1487_;
}
else
{
lean_object* v_varPos_1503_; lean_object* v___y_1504_; uint8_t v___y_1505_; 
v_varPos_1503_ = lean_ctor_get(v_snd_1482_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1503_, v___y_1500_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
v___y_1504_ = _res.v0;
v___y_1505_ = _res.v1;
}
lean_dec(v___y_1500_);
if (v___y_1505_ == 0)
{
lean_object* v___x_1506_; lean_object* v___x_1507_; uint8_t v___x_1508_; 
v___x_1506_ = lean_array_get_size(v___y_1504_);
v___x_1507_ = lean_unsigned_to_nat(0u);
v___x_1508_ = lean_nat_dec_eq(v___x_1506_, v___x_1507_);
if (v___x_1508_ == 0)
{
lean_object* v___x_1509_; lean_object* v___x_1510_; 
v___x_1509_ = l_Lean_LocalDecl_fvarId(v_val_1497_);
v___x_1510_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1482_, v___x_1509_, v___y_1504_);
v_a_1488_ = v___x_1510_;
goto v___jp_1487_;
}
else
{
lean_dec(v___y_1504_);
v_a_1488_ = v_snd_1482_;
goto v___jp_1487_;
}
}
else
{
uint8_t v_tag_1511_; 
lean_del_object(v___x_1484_);
lean_dec(v_snd_1482_);
v_tag_1511_ = 1;
struct lean_results_1 _res = {v___y_1504_, v_tag_1511_};
return _res;
}
}
}
else
{
uint8_t v_tag_1512_; 
lean_del_object(v___x_1484_);
lean_dec(v_snd_1482_);
v_tag_1512_ = 1;
struct lean_results_1 _res = {v___y_1500_, v_tag_1512_};
return _res;
}
}
else
{
v_a_1488_ = v_snd_1482_;
goto v___jp_1487_;
}
}
else
{
v_a_1488_ = v_snd_1482_;
goto v___jp_1487_;
}
v___jp_1487_:
{
lean_object* v___x_1490_; 
if (v_isShared_1485_ == 0)
{
lean_ctor_set(v___x_1484_, 1, v_a_1488_);
lean_ctor_set(v___x_1484_, 0, v___x_1486_);
v___x_1490_ = v___x_1484_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1495_; 
v_reuseFailAlloc_1495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1495_, 0, v___x_1486_);
lean_ctor_set(v_reuseFailAlloc_1495_, 1, v_a_1488_);
v___x_1490_ = v_reuseFailAlloc_1495_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
size_t v___x_1491_; size_t v___x_1492_; 
v___x_1491_ = ((size_t)1ULL);
v___x_1492_ = lean_usize_add(v_i_1473_, v___x_1491_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(v_as_1471_, v_sz_1472_, v___x_1492_, v___x_1490_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3___boxed(lean_object* v_as_1515_, lean_object* v_sz_1516_, lean_object* v_i_1517_, lean_object* v_b_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_){
_start:
{
size_t v_sz_boxed_1524_; size_t v_i_boxed_1525_; lean_object* v_res_1526_; 
v_sz_boxed_1524_ = lean_unbox_usize(v_sz_1516_);
lean_dec(v_sz_1516_);
v_i_boxed_1525_ = lean_unbox_usize(v_i_1517_);
lean_dec(v_i_1517_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(v_as_1515_, v_sz_boxed_1524_, v_i_boxed_1525_, v_b_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_);
v_res_1526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1526_, 0, _res.v0);
}
lean_dec(v___y_1522_);
lean_dec_ref(v___y_1521_);
lean_dec(v___y_1520_);
lean_dec_ref(v___y_1519_);
lean_dec_ref(v_as_1515_);
return v_res_1526_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(lean_object* v_init_1527_, lean_object* v_n_1528_, lean_object* v_b_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_){
_start:
{
if (lean_ptr_tag(v_n_1528_) == 0)
{
lean_object* v_cs_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; size_t v_sz_1538_; size_t v___x_1539_; lean_object* v___y_1540_; uint8_t v___y_1541_; 
v_cs_1535_ = lean_ctor_get(v_n_1528_, 0);
v___x_1536_ = lean_box(0);
v___x_1537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1537_, 0, v___x_1536_);
lean_ctor_set(v___x_1537_, 1, v_b_1529_);
v_sz_1538_ = lean_array_size(v_cs_1535_);
v___x_1539_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(v_init_1527_, v_cs_1535_, v_sz_1538_, v___x_1539_, v___x_1537_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
if (v___y_1541_ == 0)
{
lean_object* v_fst_1542_; 
v_fst_1542_ = lean_ctor_get(v___y_1540_, 0);
if (!lean_is_scalar(v_fst_1542_))
{
lean_object* v_val_1546_; uint8_t v_tag_1547_; 
lean_inc_ref(v_fst_1542_);
lean_dec(v___y_1540_);
v_val_1546_ = lean_ctor_get(v_fst_1542_, 0);
lean_inc(v_val_1546_);
lean_dec_ref_known(v_fst_1542_, 1);
v_tag_1547_ = 0;
struct lean_results_1 _res = {v_val_1546_, v_tag_1547_};
return _res;
}
else
{
lean_object* v_snd_1543_; lean_object* v___x_1544_; uint8_t v_tag_1545_; 
v_snd_1543_ = lean_ctor_get(v___y_1540_, 1);
lean_inc(v_snd_1543_);
lean_dec(v___y_1540_);
v___x_1544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1544_, 0, v_snd_1543_);
v_tag_1545_ = 0;
struct lean_results_1 _res = {v___x_1544_, v_tag_1545_};
return _res;
}
}
else
{
uint8_t v_tag_1548_; 
v_tag_1548_ = 1;
struct lean_results_1 _res = {v___y_1540_, v_tag_1548_};
return _res;
}
}
else
{
lean_object* v_vs_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; size_t v_sz_1552_; size_t v___x_1553_; lean_object* v___y_1554_; uint8_t v___y_1555_; 
v_vs_1549_ = lean_ctor_get(v_n_1528_, 0);
v___x_1550_ = lean_box(0);
v___x_1551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1550_);
lean_ctor_set(v___x_1551_, 1, v_b_1529_);
v_sz_1552_ = lean_array_size(v_vs_1549_);
v___x_1553_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(v_vs_1549_, v_sz_1552_, v___x_1553_, v___x_1551_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_);
v___y_1554_ = _res.v0;
v___y_1555_ = _res.v1;
}
if (v___y_1555_ == 0)
{
lean_object* v_fst_1556_; 
v_fst_1556_ = lean_ctor_get(v___y_1554_, 0);
if (!lean_is_scalar(v_fst_1556_))
{
lean_object* v_val_1560_; uint8_t v_tag_1561_; 
lean_inc_ref(v_fst_1556_);
lean_dec(v___y_1554_);
v_val_1560_ = lean_ctor_get(v_fst_1556_, 0);
lean_inc(v_val_1560_);
lean_dec_ref_known(v_fst_1556_, 1);
v_tag_1561_ = 0;
struct lean_results_1 _res = {v_val_1560_, v_tag_1561_};
return _res;
}
else
{
lean_object* v_snd_1557_; lean_object* v___x_1558_; uint8_t v_tag_1559_; 
v_snd_1557_ = lean_ctor_get(v___y_1554_, 1);
lean_inc(v_snd_1557_);
lean_dec(v___y_1554_);
v___x_1558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1558_, 0, v_snd_1557_);
v_tag_1559_ = 0;
struct lean_results_1 _res = {v___x_1558_, v_tag_1559_};
return _res;
}
}
else
{
uint8_t v_tag_1562_; 
v_tag_1562_ = 1;
struct lean_results_1 _res = {v___y_1554_, v_tag_1562_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(lean_object* v_init_1563_, lean_object* v_as_1564_, size_t v_sz_1565_, size_t v_i_1566_, lean_object* v_b_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_){
_start:
{
uint8_t v___x_1573_; 
v___x_1573_ = lean_usize_dec_lt(v_i_1566_, v_sz_1565_);
if (v___x_1573_ == 0)
{
uint8_t v_tag_1574_; 
v_tag_1574_ = 0;
struct lean_results_1 _res = {v_b_1567_, v_tag_1574_};
return _res;
}
else
{
lean_object* v_snd_1575_; lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1597_; 
v_snd_1575_ = lean_ctor_get(v_b_1567_, 1);
v_isSharedCheck_1597_ = !lean_is_exclusive(v_b_1567_);
if (v_isSharedCheck_1597_ == 0)
{
lean_object* v_unused_1598_; 
v_unused_1598_ = lean_ctor_get(v_b_1567_, 0);
lean_dec(v_unused_1598_);
v___x_1577_ = v_b_1567_;
v_isShared_1578_ = v_isSharedCheck_1597_;
goto v_resetjp_1576_;
}
else
{
lean_inc(v_snd_1575_);
lean_dec(v_b_1567_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1597_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v___x_1579_; lean_object* v_a_1580_; lean_object* v___y_1581_; uint8_t v___y_1582_; 
v___x_1579_ = lean_box(0);
v_a_1580_ = lean_array_uget_borrowed(v_as_1564_, v_i_1566_);
lean_inc(v_snd_1575_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1563_, v_a_1580_, v_snd_1575_, v___y_1568_, v___y_1569_, v___y_1570_, v___y_1571_);
v___y_1581_ = _res.v0;
v___y_1582_ = _res.v1;
}
if (v___y_1582_ == 0)
{
if (lean_obj_tag(v___y_1581_) == 0)
{
lean_object* v___x_1583_; lean_object* v___x_1585_; 
v___x_1583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1583_, 0, v___y_1581_);
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 0, v___x_1583_);
v___x_1585_ = v___x_1577_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v___x_1583_);
lean_ctor_set(v_reuseFailAlloc_1587_, 1, v_snd_1575_);
v___x_1585_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
uint8_t v_tag_1586_; 
v_tag_1586_ = 0;
struct lean_results_1 _res = {v___x_1585_, v_tag_1586_};
return _res;
}
}
else
{
lean_object* v_a_1588_; lean_object* v___x_1590_; 
lean_dec(v_snd_1575_);
v_a_1588_ = lean_ctor_get(v___y_1581_, 0);
lean_inc(v_a_1588_);
lean_dec_ref_known(v___y_1581_, 1);
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 1, v_a_1588_);
lean_ctor_set(v___x_1577_, 0, v___x_1579_);
v___x_1590_ = v___x_1577_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v___x_1579_);
lean_ctor_set(v_reuseFailAlloc_1595_, 1, v_a_1588_);
v___x_1590_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
size_t v___x_1591_; size_t v___x_1592_; 
v___x_1591_ = ((size_t)1ULL);
v___x_1592_ = lean_usize_add(v_i_1566_, v___x_1591_);
v_i_1566_ = v___x_1592_;
v_b_1567_ = v___x_1590_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1596_; 
lean_del_object(v___x_1577_);
lean_dec(v_snd_1575_);
v_tag_1596_ = 1;
struct lean_results_1 _res = {v___y_1581_, v_tag_1596_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2___boxed(lean_object* v_init_1599_, lean_object* v_as_1600_, lean_object* v_sz_1601_, lean_object* v_i_1602_, lean_object* v_b_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_){
_start:
{
size_t v_sz_boxed_1609_; size_t v_i_boxed_1610_; lean_object* v_res_1611_; 
v_sz_boxed_1609_ = lean_unbox_usize(v_sz_1601_);
lean_dec(v_sz_1601_);
v_i_boxed_1610_ = lean_unbox_usize(v_i_1602_);
lean_dec(v_i_1602_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(v_init_1599_, v_as_1600_, v_sz_boxed_1609_, v_i_boxed_1610_, v_b_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_);
v_res_1611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1611_, 0, _res.v0);
}
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v___y_1604_);
lean_dec_ref(v_as_1600_);
lean_dec_ref(v_init_1599_);
return v_res_1611_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1___boxed(lean_object* v_init_1612_, lean_object* v_n_1613_, lean_object* v_b_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_){
_start:
{
lean_object* v_res_1620_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1612_, v_n_1613_, v_b_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
v_res_1620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1620_, 0, _res.v0);
}
lean_dec(v___y_1618_);
lean_dec_ref(v___y_1617_);
lean_dec(v___y_1616_);
lean_dec_ref(v___y_1615_);
lean_dec_ref(v_n_1613_);
lean_dec_ref(v_init_1612_);
return v_res_1620_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(lean_object* v_as_1621_, size_t v_sz_1622_, size_t v_i_1623_, lean_object* v_b_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_){
_start:
{
uint8_t v___x_1630_; 
v___x_1630_ = lean_usize_dec_lt(v_i_1623_, v_sz_1622_);
if (v___x_1630_ == 0)
{
uint8_t v_tag_1631_; 
v_tag_1631_ = 0;
struct lean_results_1 _res = {v_b_1624_, v_tag_1631_};
return _res;
}
else
{
lean_object* v_snd_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1663_; 
v_snd_1632_ = lean_ctor_get(v_b_1624_, 1);
v_isSharedCheck_1663_ = !lean_is_exclusive(v_b_1624_);
if (v_isSharedCheck_1663_ == 0)
{
lean_object* v_unused_1664_; 
v_unused_1664_ = lean_ctor_get(v_b_1624_, 0);
lean_dec(v_unused_1664_);
v___x_1634_ = v_b_1624_;
v_isShared_1635_ = v_isSharedCheck_1663_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_snd_1632_);
lean_dec(v_b_1624_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1663_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1636_; lean_object* v_a_1638_; lean_object* v_a_1646_; 
v___x_1636_ = lean_box(0);
v_a_1646_ = lean_array_uget_borrowed(v_as_1621_, v_i_1623_);
if (!lean_is_scalar(v_a_1646_))
{
lean_object* v_val_1647_; uint8_t v___x_1648_; 
v_val_1647_ = lean_ctor_get(v_a_1646_, 0);
v___x_1648_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1647_);
if (v___x_1648_ == 0)
{
lean_object* v___x_1649_; lean_object* v___y_1650_; uint8_t v___y_1651_; 
v___x_1649_ = l_Lean_LocalDecl_type(v_val_1647_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1649_, v___y_1626_);
v___y_1650_ = _res.v0;
v___y_1651_ = _res.v1;
}
if (v___y_1651_ == 0)
{
uint8_t v___x_1652_; 
v___x_1652_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___y_1650_);
if (v___x_1652_ == 0)
{
lean_dec(v___y_1650_);
v_a_1638_ = v_snd_1632_;
goto v___jp_1637_;
}
else
{
lean_object* v_varPos_1653_; lean_object* v___y_1654_; uint8_t v___y_1655_; 
v_varPos_1653_ = lean_ctor_get(v_snd_1632_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1653_, v___y_1650_, v___y_1625_, v___y_1626_, v___y_1627_, v___y_1628_);
v___y_1654_ = _res.v0;
v___y_1655_ = _res.v1;
}
lean_dec(v___y_1650_);
if (v___y_1655_ == 0)
{
lean_object* v___x_1656_; lean_object* v___x_1657_; uint8_t v___x_1658_; 
v___x_1656_ = lean_array_get_size(v___y_1654_);
v___x_1657_ = lean_unsigned_to_nat(0u);
v___x_1658_ = lean_nat_dec_eq(v___x_1656_, v___x_1657_);
if (v___x_1658_ == 0)
{
lean_object* v___x_1659_; lean_object* v___x_1660_; 
v___x_1659_ = l_Lean_LocalDecl_fvarId(v_val_1647_);
v___x_1660_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1632_, v___x_1659_, v___y_1654_);
v_a_1638_ = v___x_1660_;
goto v___jp_1637_;
}
else
{
lean_dec(v___y_1654_);
v_a_1638_ = v_snd_1632_;
goto v___jp_1637_;
}
}
else
{
uint8_t v_tag_1661_; 
lean_del_object(v___x_1634_);
lean_dec(v_snd_1632_);
v_tag_1661_ = 1;
struct lean_results_1 _res = {v___y_1654_, v_tag_1661_};
return _res;
}
}
}
else
{
uint8_t v_tag_1662_; 
lean_del_object(v___x_1634_);
lean_dec(v_snd_1632_);
v_tag_1662_ = 1;
struct lean_results_1 _res = {v___y_1650_, v_tag_1662_};
return _res;
}
}
else
{
v_a_1638_ = v_snd_1632_;
goto v___jp_1637_;
}
}
else
{
v_a_1638_ = v_snd_1632_;
goto v___jp_1637_;
}
v___jp_1637_:
{
lean_object* v___x_1640_; 
if (v_isShared_1635_ == 0)
{
lean_ctor_set(v___x_1634_, 1, v_a_1638_);
lean_ctor_set(v___x_1634_, 0, v___x_1636_);
v___x_1640_ = v___x_1634_;
goto v_reusejp_1639_;
}
else
{
lean_object* v_reuseFailAlloc_1645_; 
v_reuseFailAlloc_1645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1645_, 0, v___x_1636_);
lean_ctor_set(v_reuseFailAlloc_1645_, 1, v_a_1638_);
v___x_1640_ = v_reuseFailAlloc_1645_;
goto v_reusejp_1639_;
}
v_reusejp_1639_:
{
size_t v___x_1641_; size_t v___x_1642_; 
v___x_1641_ = ((size_t)1ULL);
v___x_1642_ = lean_usize_add(v_i_1623_, v___x_1641_);
v_i_1623_ = v___x_1642_;
v_b_1624_ = v___x_1640_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5___boxed(lean_object* v_as_1665_, lean_object* v_sz_1666_, lean_object* v_i_1667_, lean_object* v_b_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_){
_start:
{
size_t v_sz_boxed_1674_; size_t v_i_boxed_1675_; lean_object* v_res_1676_; 
v_sz_boxed_1674_ = lean_unbox_usize(v_sz_1666_);
lean_dec(v_sz_1666_);
v_i_boxed_1675_ = lean_unbox_usize(v_i_1667_);
lean_dec(v_i_1667_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(v_as_1665_, v_sz_boxed_1674_, v_i_boxed_1675_, v_b_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
v_res_1676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1676_, 0, _res.v0);
}
lean_dec(v___y_1672_);
lean_dec_ref(v___y_1671_);
lean_dec(v___y_1670_);
lean_dec_ref(v___y_1669_);
lean_dec_ref(v_as_1665_);
return v_res_1676_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(lean_object* v_as_1677_, size_t v_sz_1678_, size_t v_i_1679_, lean_object* v_b_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_){
_start:
{
uint8_t v___x_1686_; 
v___x_1686_ = lean_usize_dec_lt(v_i_1679_, v_sz_1678_);
if (v___x_1686_ == 0)
{
uint8_t v_tag_1687_; 
v_tag_1687_ = 0;
struct lean_results_1 _res = {v_b_1680_, v_tag_1687_};
return _res;
}
else
{
lean_object* v_snd_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1719_; 
v_snd_1688_ = lean_ctor_get(v_b_1680_, 1);
v_isSharedCheck_1719_ = !lean_is_exclusive(v_b_1680_);
if (v_isSharedCheck_1719_ == 0)
{
lean_object* v_unused_1720_; 
v_unused_1720_ = lean_ctor_get(v_b_1680_, 0);
lean_dec(v_unused_1720_);
v___x_1690_ = v_b_1680_;
v_isShared_1691_ = v_isSharedCheck_1719_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_snd_1688_);
lean_dec(v_b_1680_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1719_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1692_; lean_object* v_a_1694_; lean_object* v_a_1702_; 
v___x_1692_ = lean_box(0);
v_a_1702_ = lean_array_uget_borrowed(v_as_1677_, v_i_1679_);
if (!lean_is_scalar(v_a_1702_))
{
lean_object* v_val_1703_; uint8_t v___x_1704_; 
v_val_1703_ = lean_ctor_get(v_a_1702_, 0);
v___x_1704_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1703_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; lean_object* v___y_1706_; uint8_t v___y_1707_; 
v___x_1705_ = l_Lean_LocalDecl_type(v_val_1703_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1705_, v___y_1682_);
v___y_1706_ = _res.v0;
v___y_1707_ = _res.v1;
}
if (v___y_1707_ == 0)
{
uint8_t v___x_1708_; 
v___x_1708_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___y_1706_);
if (v___x_1708_ == 0)
{
lean_dec(v___y_1706_);
v_a_1694_ = v_snd_1688_;
goto v___jp_1693_;
}
else
{
lean_object* v_varPos_1709_; lean_object* v___y_1710_; uint8_t v___y_1711_; 
v_varPos_1709_ = lean_ctor_get(v_snd_1688_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1709_, v___y_1706_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_);
v___y_1710_ = _res.v0;
v___y_1711_ = _res.v1;
}
lean_dec(v___y_1706_);
if (v___y_1711_ == 0)
{
lean_object* v___x_1712_; lean_object* v___x_1713_; uint8_t v___x_1714_; 
v___x_1712_ = lean_array_get_size(v___y_1710_);
v___x_1713_ = lean_unsigned_to_nat(0u);
v___x_1714_ = lean_nat_dec_eq(v___x_1712_, v___x_1713_);
if (v___x_1714_ == 0)
{
lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1715_ = l_Lean_LocalDecl_fvarId(v_val_1703_);
v___x_1716_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1688_, v___x_1715_, v___y_1710_);
v_a_1694_ = v___x_1716_;
goto v___jp_1693_;
}
else
{
lean_dec(v___y_1710_);
v_a_1694_ = v_snd_1688_;
goto v___jp_1693_;
}
}
else
{
uint8_t v_tag_1717_; 
lean_del_object(v___x_1690_);
lean_dec(v_snd_1688_);
v_tag_1717_ = 1;
struct lean_results_1 _res = {v___y_1710_, v_tag_1717_};
return _res;
}
}
}
else
{
uint8_t v_tag_1718_; 
lean_del_object(v___x_1690_);
lean_dec(v_snd_1688_);
v_tag_1718_ = 1;
struct lean_results_1 _res = {v___y_1706_, v_tag_1718_};
return _res;
}
}
else
{
v_a_1694_ = v_snd_1688_;
goto v___jp_1693_;
}
}
else
{
v_a_1694_ = v_snd_1688_;
goto v___jp_1693_;
}
v___jp_1693_:
{
lean_object* v___x_1696_; 
if (v_isShared_1691_ == 0)
{
lean_ctor_set(v___x_1690_, 1, v_a_1694_);
lean_ctor_set(v___x_1690_, 0, v___x_1692_);
v___x_1696_ = v___x_1690_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v___x_1692_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v_a_1694_);
v___x_1696_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
size_t v___x_1697_; size_t v___x_1698_; 
v___x_1697_ = ((size_t)1ULL);
v___x_1698_ = lean_usize_add(v_i_1679_, v___x_1697_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(v_as_1677_, v_sz_1678_, v___x_1698_, v___x_1696_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2___boxed(lean_object* v_as_1721_, lean_object* v_sz_1722_, lean_object* v_i_1723_, lean_object* v_b_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_){
_start:
{
size_t v_sz_boxed_1730_; size_t v_i_boxed_1731_; lean_object* v_res_1732_; 
v_sz_boxed_1730_ = lean_unbox_usize(v_sz_1722_);
lean_dec(v_sz_1722_);
v_i_boxed_1731_ = lean_unbox_usize(v_i_1723_);
lean_dec(v_i_1723_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(v_as_1721_, v_sz_boxed_1730_, v_i_boxed_1731_, v_b_1724_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_);
v_res_1732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1732_, 0, _res.v0);
}
lean_dec(v___y_1728_);
lean_dec_ref(v___y_1727_);
lean_dec(v___y_1726_);
lean_dec_ref(v___y_1725_);
lean_dec_ref(v_as_1721_);
return v_res_1732_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(lean_object* v_t_1733_, lean_object* v_init_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_){
_start:
{
lean_object* v_root_1740_; lean_object* v_tail_1741_; lean_object* v___y_1742_; uint8_t v___y_1743_; 
v_root_1740_ = lean_ctor_get(v_t_1733_, 0);
v_tail_1741_ = lean_ctor_get(v_t_1733_, 1);
lean_inc_ref(v_init_1734_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1734_, v_root_1740_, v_init_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_);
v___y_1742_ = _res.v0;
v___y_1743_ = _res.v1;
}
lean_dec_ref(v_init_1734_);
if (v___y_1743_ == 0)
{
if (lean_obj_tag(v___y_1742_) == 0)
{
lean_object* v_a_1744_; uint8_t v_tag_1745_; 
v_a_1744_ = lean_ctor_get(v___y_1742_, 0);
lean_inc(v_a_1744_);
lean_dec_ref_known(v___y_1742_, 1);
v_tag_1745_ = 0;
struct lean_results_1 _res = {v_a_1744_, v_tag_1745_};
return _res;
}
else
{
lean_object* v_a_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; size_t v_sz_1749_; size_t v___x_1750_; lean_object* v___y_1751_; uint8_t v___y_1752_; 
v_a_1746_ = lean_ctor_get(v___y_1742_, 0);
lean_inc(v_a_1746_);
lean_dec_ref_known(v___y_1742_, 1);
v___x_1747_ = lean_box(0);
v___x_1748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1747_);
lean_ctor_set(v___x_1748_, 1, v_a_1746_);
v_sz_1749_ = lean_array_size(v_tail_1741_);
v___x_1750_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(v_tail_1741_, v_sz_1749_, v___x_1750_, v___x_1748_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_);
v___y_1751_ = _res.v0;
v___y_1752_ = _res.v1;
}
if (v___y_1752_ == 0)
{
lean_object* v_fst_1753_; 
v_fst_1753_ = lean_ctor_get(v___y_1751_, 0);
if (!lean_is_scalar(v_fst_1753_))
{
lean_object* v_val_1756_; uint8_t v_tag_1757_; 
lean_inc_ref(v_fst_1753_);
lean_dec(v___y_1751_);
v_val_1756_ = lean_ctor_get(v_fst_1753_, 0);
lean_inc(v_val_1756_);
lean_dec_ref_known(v_fst_1753_, 1);
v_tag_1757_ = 0;
struct lean_results_1 _res = {v_val_1756_, v_tag_1757_};
return _res;
}
else
{
lean_object* v_snd_1754_; uint8_t v_tag_1755_; 
v_snd_1754_ = lean_ctor_get(v___y_1751_, 1);
lean_inc(v_snd_1754_);
lean_dec(v___y_1751_);
v_tag_1755_ = 0;
struct lean_results_1 _res = {v_snd_1754_, v_tag_1755_};
return _res;
}
}
else
{
uint8_t v_tag_1758_; 
v_tag_1758_ = 1;
struct lean_results_1 _res = {v___y_1751_, v_tag_1758_};
return _res;
}
}
}
else
{
uint8_t v_tag_1759_; 
v_tag_1759_ = 1;
struct lean_results_1 _res = {v___y_1742_, v_tag_1759_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1___boxed(lean_object* v_t_1760_, lean_object* v_init_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_){
_start:
{
lean_object* v_res_1767_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(v_t_1760_, v_init_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
v_res_1767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1767_, 0, _res.v0);
}
lean_dec(v___y_1765_);
lean_dec_ref(v___y_1764_);
lean_dec(v___y_1763_);
lean_dec_ref(v___y_1762_);
lean_dec_ref(v_t_1760_);
return v_res_1767_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0(void){
_start:
{
lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; 
v___x_1768_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3);
v___x_1769_ = lean_unsigned_to_nat(1u);
v___x_1770_ = lean_mk_empty_array_with_capacity(v___x_1769_);
v___x_1771_ = lean_array_push(v___x_1770_, v___x_1768_);
return v___x_1771_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(lean_object* v_tree_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_){
_start:
{
lean_object* v___y_1778_; uint8_t v___y_1779_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(v_tree_1772_, v_a_1773_, v_a_1774_, v_a_1775_, v_a_1776_);
v___y_1778_ = _res.v0;
v___y_1779_ = _res.v1;
}
if (v___y_1779_ == 0)
{
lean_object* v_lctx_1780_; lean_object* v_decls_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; 
v_lctx_1780_ = lean_ctor_get(v_a_1773_, 2);
v_decls_1781_ = lean_ctor_get(v_lctx_1780_, 1);
v___x_1782_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0);
v___x_1783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1783_, 0, v___y_1778_);
lean_ctor_set(v___x_1783_, 1, v___x_1782_);
return l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(v_decls_1781_, v___x_1783_, v_a_1773_, v_a_1774_, v_a_1775_, v_a_1776_);
}
else
{
uint8_t v_tag_1786_; 
v_tag_1786_ = 1;
struct lean_results_1 _res = {v___y_1778_, v_tag_1786_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___boxed(lean_object* v_tree_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_){
_start:
{
lean_object* v_res_1793_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(v_tree_1787_, v_a_1788_, v_a_1789_, v_a_1790_, v_a_1791_);
v_res_1793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1793_, 0, _res.v0);
}
lean_dec(v_a_1791_);
lean_dec_ref(v_a_1790_);
lean_dec(v_a_1789_);
lean_dec_ref(v_a_1788_);
return v_res_1793_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(lean_object* v_index_1794_, lean_object* v_as_1795_, size_t v_sz_1796_, size_t v_i_1797_, lean_object* v_b_1798_){
_start:
{
lean_object* v_a_1800_; uint8_t v___x_1804_; 
v___x_1804_ = lean_usize_dec_lt(v_i_1797_, v_sz_1796_);
if (v___x_1804_ == 0)
{
return v_b_1798_;
}
else
{
lean_object* v_a_1805_; lean_object* v_snd_1806_; uint8_t v___x_1807_; 
v_a_1805_ = lean_array_uget_borrowed(v_as_1795_, v_i_1797_);
v_snd_1806_ = lean_ctor_get(v_a_1805_, 1);
v___x_1807_ = lean_unbox(v_snd_1806_);
if (v___x_1807_ == 0)
{
v_a_1800_ = v_b_1798_;
goto v___jp_1799_;
}
else
{
lean_object* v_fst_1808_; lean_object* v_nodes_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v_hyps_1812_; lean_object* v___x_1813_; 
v_fst_1808_ = lean_ctor_get(v_a_1805_, 0);
v_nodes_1809_ = lean_ctor_get(v_index_1794_, 1);
v___x_1810_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_1811_ = lean_array_get_borrowed(v___x_1810_, v_nodes_1809_, v_fst_1808_);
v_hyps_1812_ = lean_ctor_get(v___x_1811_, 0);
v___x_1813_ = l_Array_append___redArg(v_b_1798_, v_hyps_1812_);
v_a_1800_ = v___x_1813_;
goto v___jp_1799_;
}
}
v___jp_1799_:
{
size_t v___x_1801_; size_t v___x_1802_; 
v___x_1801_ = ((size_t)1ULL);
v___x_1802_ = lean_usize_add(v_i_1797_, v___x_1801_);
v_i_1797_ = v___x_1802_;
v_b_1798_ = v_a_1800_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3___boxed(lean_object* v_index_1814_, lean_object* v_as_1815_, lean_object* v_sz_1816_, lean_object* v_i_1817_, lean_object* v_b_1818_){
_start:
{
size_t v_sz_boxed_1819_; size_t v_i_boxed_1820_; lean_object* v_res_1821_; 
v_sz_boxed_1819_ = lean_unbox_usize(v_sz_1816_);
lean_dec(v_sz_1816_);
v_i_boxed_1820_ = lean_unbox_usize(v_i_1817_);
lean_dec(v_i_1817_);
v_res_1821_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(v_index_1814_, v_as_1815_, v_sz_boxed_1819_, v_i_boxed_1820_, v_b_1818_);
lean_dec_ref(v_as_1815_);
lean_dec_ref(v_index_1814_);
return v_res_1821_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(lean_object* v_index_1822_, lean_object* v_a_1823_, uint8_t v___y_1824_, lean_object* v_as_1825_, size_t v_sz_1826_, size_t v_i_1827_, lean_object* v_b_1828_){
_start:
{
lean_object* v_a_1830_; uint8_t v___x_1834_; 
v___x_1834_ = lean_usize_dec_lt(v_i_1827_, v_sz_1826_);
if (v___x_1834_ == 0)
{
return v_b_1828_;
}
else
{
lean_object* v_a_1835_; lean_object* v_fst_1836_; lean_object* v_snd_1837_; lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_1856_; 
v_a_1835_ = lean_array_uget(v_as_1825_, v_i_1827_);
v_fst_1836_ = lean_ctor_get(v_a_1835_, 0);
v_snd_1837_ = lean_ctor_get(v_a_1835_, 1);
v_isSharedCheck_1856_ = !lean_is_exclusive(v_a_1835_);
if (v_isSharedCheck_1856_ == 0)
{
v___x_1839_ = v_a_1835_;
v_isShared_1840_ = v_isSharedCheck_1856_;
goto v_resetjp_1838_;
}
else
{
lean_inc(v_snd_1837_);
lean_inc(v_fst_1836_);
lean_dec(v_a_1835_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_1856_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v_nodes_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v_children_1844_; lean_object* v___x_1845_; 
v_nodes_1841_ = lean_ctor_get(v_index_1822_, 1);
v___x_1842_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_1843_ = lean_array_get_borrowed(v___x_1842_, v_nodes_1841_, v_fst_1836_);
lean_dec(v_fst_1836_);
v_children_1844_ = lean_ctor_get(v___x_1843_, 1);
v___x_1845_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_children_1844_, v_a_1823_);
if (lean_obj_tag(v___x_1845_) == 1)
{
lean_object* v_val_1846_; uint8_t v___y_1848_; uint8_t v___x_1854_; 
v_val_1846_ = lean_ctor_get(v___x_1845_, 0);
lean_inc(v_val_1846_);
lean_dec_ref_known(v___x_1845_, 1);
v___x_1854_ = lean_unbox(v_snd_1837_);
if (v___x_1854_ == 0)
{
lean_dec(v_snd_1837_);
v___y_1848_ = v___y_1824_;
goto v___jp_1847_;
}
else
{
uint8_t v___x_1855_; 
v___x_1855_ = lean_unbox(v_snd_1837_);
lean_dec(v_snd_1837_);
v___y_1848_ = v___x_1855_;
goto v___jp_1847_;
}
v___jp_1847_:
{
lean_object* v___x_1849_; lean_object* v___x_1851_; 
v___x_1849_ = lean_box(v___y_1848_);
if (v_isShared_1840_ == 0)
{
lean_ctor_set(v___x_1839_, 1, v___x_1849_);
lean_ctor_set(v___x_1839_, 0, v_val_1846_);
v___x_1851_ = v___x_1839_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_val_1846_);
lean_ctor_set(v_reuseFailAlloc_1853_, 1, v___x_1849_);
v___x_1851_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
lean_object* v___x_1852_; 
v___x_1852_ = lean_array_push(v_b_1828_, v___x_1851_);
v_a_1830_ = v___x_1852_;
goto v___jp_1829_;
}
}
}
else
{
lean_dec(v___x_1845_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
v_a_1830_ = v_b_1828_;
goto v___jp_1829_;
}
}
}
v___jp_1829_:
{
size_t v___x_1831_; size_t v___x_1832_; 
v___x_1831_ = ((size_t)1ULL);
v___x_1832_ = lean_usize_add(v_i_1827_, v___x_1831_);
v_i_1827_ = v___x_1832_;
v_b_1828_ = v_a_1830_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0___boxed(lean_object* v_index_1857_, lean_object* v_a_1858_, lean_object* v___y_1859_, lean_object* v_as_1860_, lean_object* v_sz_1861_, lean_object* v_i_1862_, lean_object* v_b_1863_){
_start:
{
uint8_t v___y_1061__boxed_1864_; size_t v_sz_boxed_1865_; size_t v_i_boxed_1866_; lean_object* v_res_1867_; 
v___y_1061__boxed_1864_ = lean_unbox(v___y_1859_);
v_sz_boxed_1865_ = lean_unbox_usize(v_sz_1861_);
lean_dec(v_sz_1861_);
v_i_boxed_1866_ = lean_unbox_usize(v_i_1862_);
lean_dec(v_i_1862_);
v_res_1867_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(v_index_1857_, v_a_1858_, v___y_1061__boxed_1864_, v_as_1860_, v_sz_boxed_1865_, v_i_boxed_1866_, v_b_1863_);
lean_dec_ref(v_as_1860_);
lean_dec_ref(v_a_1858_);
lean_dec_ref(v_index_1857_);
return v_res_1867_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(lean_object* v_index_1868_, lean_object* v_test_1869_, lean_object* v_as_1870_, size_t v_sz_1871_, size_t v_i_1872_, lean_object* v_b_1873_){
_start:
{
uint8_t v___x_1874_; 
v___x_1874_ = lean_usize_dec_lt(v_i_1872_, v_sz_1871_);
if (v___x_1874_ == 0)
{
return v_b_1873_;
}
else
{
lean_object* v_a_1875_; uint8_t v___y_1877_; lean_object* v_fst_1884_; lean_object* v_snd_1885_; lean_object* v_fst_1886_; lean_object* v_snd_1887_; uint8_t v___x_1888_; 
v_a_1875_ = lean_array_uget_borrowed(v_as_1870_, v_i_1872_);
v_fst_1884_ = lean_ctor_get(v_a_1875_, 0);
v_snd_1885_ = lean_ctor_get(v_a_1875_, 1);
v_fst_1886_ = lean_ctor_get(v_test_1869_, 0);
v_snd_1887_ = lean_ctor_get(v_test_1869_, 1);
v___x_1888_ = l_Lean_instBEqFVarId_beq(v_fst_1884_, v_fst_1886_);
if (v___x_1888_ == 0)
{
v___y_1877_ = v___x_1888_;
goto v___jp_1876_;
}
else
{
uint8_t v___x_1889_; 
v___x_1889_ = lean_expr_eqv(v_snd_1885_, v_snd_1887_);
v___y_1877_ = v___x_1889_;
goto v___jp_1876_;
}
v___jp_1876_:
{
size_t v_sz_1878_; size_t v___x_1879_; lean_object* v___x_1880_; size_t v___x_1881_; size_t v___x_1882_; 
v_sz_1878_ = lean_array_size(v_b_1873_);
v___x_1879_ = ((size_t)0ULL);
lean_inc_ref(v_b_1873_);
v___x_1880_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(v_index_1868_, v_a_1875_, v___y_1877_, v_b_1873_, v_sz_1878_, v___x_1879_, v_b_1873_);
lean_dec_ref(v_b_1873_);
v___x_1881_ = ((size_t)1ULL);
v___x_1882_ = lean_usize_add(v_i_1872_, v___x_1881_);
v_i_1872_ = v___x_1882_;
v_b_1873_ = v___x_1880_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2___boxed(lean_object* v_index_1890_, lean_object* v_test_1891_, lean_object* v_as_1892_, lean_object* v_sz_1893_, lean_object* v_i_1894_, lean_object* v_b_1895_){
_start:
{
size_t v_sz_boxed_1896_; size_t v_i_boxed_1897_; lean_object* v_res_1898_; 
v_sz_boxed_1896_ = lean_unbox_usize(v_sz_1893_);
lean_dec(v_sz_1893_);
v_i_boxed_1897_ = lean_unbox_usize(v_i_1894_);
lean_dec(v_i_1894_);
v_res_1898_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(v_index_1890_, v_test_1891_, v_as_1892_, v_sz_boxed_1896_, v_i_boxed_1897_, v_b_1895_);
lean_dec_ref(v_as_1892_);
lean_dec_ref(v_test_1891_);
lean_dec_ref(v_index_1890_);
return v_res_1898_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(lean_object* v_index_1899_, lean_object* v_as_1900_, size_t v_i_1901_, size_t v_stop_1902_, lean_object* v_b_1903_){
_start:
{
lean_object* v___y_1905_; uint8_t v___x_1909_; 
v___x_1909_ = lean_usize_dec_eq(v_i_1901_, v_stop_1902_);
if (v___x_1909_ == 0)
{
lean_object* v___x_1910_; lean_object* v_test_1911_; lean_object* v_varPos_1912_; lean_object* v_fst_1913_; uint8_t v___x_1914_; 
v___x_1910_ = lean_array_uget_borrowed(v_as_1900_, v_i_1901_);
v_test_1911_ = lean_ctor_get(v___x_1910_, 0);
v_varPos_1912_ = lean_ctor_get(v_index_1899_, 0);
v_fst_1913_ = lean_ctor_get(v_test_1911_, 0);
v___x_1914_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_varPos_1912_, v_fst_1913_);
if (v___x_1914_ == 0)
{
v___y_1905_ = v_b_1903_;
goto v___jp_1904_;
}
else
{
lean_object* v___x_1915_; 
lean_inc_ref(v_test_1911_);
v___x_1915_ = lean_array_push(v_b_1903_, v_test_1911_);
v___y_1905_ = v___x_1915_;
goto v___jp_1904_;
}
}
else
{
return v_b_1903_;
}
v___jp_1904_:
{
size_t v___x_1906_; size_t v___x_1907_; 
v___x_1906_ = ((size_t)1ULL);
v___x_1907_ = lean_usize_add(v_i_1901_, v___x_1906_);
v_i_1901_ = v___x_1907_;
v_b_1903_ = v___y_1905_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1___boxed(lean_object* v_index_1916_, lean_object* v_as_1917_, lean_object* v_i_1918_, lean_object* v_stop_1919_, lean_object* v_b_1920_){
_start:
{
size_t v_i_boxed_1921_; size_t v_stop_boxed_1922_; lean_object* v_res_1923_; 
v_i_boxed_1921_ = lean_unbox_usize(v_i_1918_);
lean_dec(v_i_1918_);
v_stop_boxed_1922_ = lean_unbox_usize(v_stop_1919_);
lean_dec(v_stop_1919_);
v_res_1923_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_1916_, v_as_1917_, v_i_boxed_1921_, v_stop_boxed_1922_, v_b_1920_);
lean_dec_ref(v_as_1917_);
lean_dec_ref(v_index_1916_);
return v_res_1923_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(lean_object* v_index_1924_, lean_object* v_as_1925_, lean_object* v_start_1926_, lean_object* v_stop_1927_){
_start:
{
lean_object* v___x_1928_; uint8_t v___x_1929_; 
v___x_1928_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0));
v___x_1929_ = lean_nat_dec_lt(v_start_1926_, v_stop_1927_);
if (v___x_1929_ == 0)
{
return v___x_1928_;
}
else
{
lean_object* v___x_1930_; uint8_t v___x_1931_; 
v___x_1930_ = lean_array_get_size(v_as_1925_);
v___x_1931_ = lean_nat_dec_le(v_stop_1927_, v___x_1930_);
if (v___x_1931_ == 0)
{
uint8_t v___x_1932_; 
v___x_1932_ = lean_nat_dec_lt(v_start_1926_, v___x_1930_);
if (v___x_1932_ == 0)
{
return v___x_1928_;
}
else
{
size_t v___x_1933_; size_t v___x_1934_; lean_object* v___x_1935_; 
v___x_1933_ = lean_usize_of_nat(v_start_1926_);
v___x_1934_ = lean_usize_of_nat(v___x_1930_);
v___x_1935_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_1924_, v_as_1925_, v___x_1933_, v___x_1934_, v___x_1928_);
return v___x_1935_;
}
}
else
{
size_t v___x_1936_; size_t v___x_1937_; lean_object* v___x_1938_; 
v___x_1936_ = lean_usize_of_nat(v_start_1926_);
v___x_1937_ = lean_usize_of_nat(v_stop_1927_);
v___x_1938_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_1924_, v_as_1925_, v___x_1936_, v___x_1937_, v___x_1928_);
return v___x_1938_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1___boxed(lean_object* v_index_1939_, lean_object* v_as_1940_, lean_object* v_start_1941_, lean_object* v_stop_1942_){
_start:
{
lean_object* v_res_1943_; 
v_res_1943_ = l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(v_index_1939_, v_as_1940_, v_start_1941_, v_stop_1942_);
lean_dec(v_stop_1942_);
lean_dec(v_start_1941_);
lean_dec_ref(v_as_1940_);
lean_dec_ref(v_index_1939_);
return v_res_1943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(lean_object* v_index_1952_, lean_object* v_kept_1953_, lean_object* v_test_1954_){
_start:
{
lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v_tests_1957_; lean_object* v_active_1958_; lean_object* v___x_1959_; size_t v_sz_1960_; size_t v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; size_t v_sz_1964_; lean_object* v___x_1965_; 
v___x_1955_ = lean_unsigned_to_nat(0u);
v___x_1956_ = lean_array_get_size(v_kept_1953_);
v_tests_1957_ = l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(v_index_1952_, v_kept_1953_, v___x_1955_, v___x_1956_);
v_active_1958_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___closed__1));
lean_inc_ref(v_index_1952_);
v___x_1959_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(v_index_1952_, v_tests_1957_);
v_sz_1960_ = lean_array_size(v___x_1959_);
v___x_1961_ = ((size_t)0ULL);
v___x_1962_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(v_index_1952_, v_test_1954_, v___x_1959_, v_sz_1960_, v___x_1961_, v_active_1958_);
lean_dec_ref(v___x_1959_);
v___x_1963_ = ((lean_object*)(l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__0));
v_sz_1964_ = lean_array_size(v___x_1962_);
v___x_1965_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(v_index_1952_, v___x_1962_, v_sz_1964_, v___x_1961_, v___x_1963_);
lean_dec_ref(v___x_1962_);
lean_dec_ref(v_index_1952_);
return v___x_1965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___boxed(lean_object* v_index_1966_, lean_object* v_kept_1967_, lean_object* v_test_1968_){
_start:
{
lean_object* v_res_1969_; 
v_res_1969_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(v_index_1966_, v_kept_1967_, v_test_1968_);
lean_dec_ref(v_test_1968_);
lean_dec_ref(v_kept_1967_);
return v_res_1969_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(lean_object* v_mvarId_1970_, lean_object* v_x_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_){
_start:
{
lean_object* v___y_1977_; uint8_t v___y_1978_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1970_, v_x_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_1977_ = _res.v0;
v___y_1978_ = _res.v1;
}
if (v___y_1978_ == 0)
{
uint8_t v_tag_1979_; 
v_tag_1979_ = 0;
struct lean_results_1 _res = {v___y_1977_, v_tag_1979_};
return _res;
}
else
{
uint8_t v_tag_1980_; 
v_tag_1980_ = 1;
struct lean_results_1 _res = {v___y_1977_, v_tag_1980_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg___boxed(lean_object* v_mvarId_1981_, lean_object* v_x_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_){
_start:
{
lean_object* v_res_1988_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_1981_, v_x_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
v_res_1988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1988_, 0, _res.v0);
}
lean_dec(v___y_1986_);
lean_dec_ref(v___y_1985_);
lean_dec(v___y_1984_);
lean_dec_ref(v___y_1983_);
return v_res_1988_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2(lean_object* v_00_u03b1_1989_, lean_object* v_mvarId_1990_, lean_object* v_x_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_1990_, v_x_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___boxed(lean_object* v_00_u03b1_1999_, lean_object* v_mvarId_2000_, lean_object* v_x_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_){
_start:
{
lean_object* v_res_2007_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2(v_00_u03b1_1999_, v_mvarId_2000_, v_x_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_);
v_res_2007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2007_, 0, _res.v0);
}
lean_dec(v___y_2005_);
lean_dec_ref(v___y_2004_);
lean_dec(v___y_2003_);
lean_dec_ref(v___y_2002_);
return v_res_2007_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_2008_, lean_object* v_x_2009_, lean_object* v_x_2010_, lean_object* v_x_2011_){
_start:
{
lean_object* v_ks_2012_; lean_object* v_vs_2013_; lean_object* v___x_2015_; uint8_t v_isShared_2016_; uint8_t v_isSharedCheck_2037_; 
v_ks_2012_ = lean_ctor_get(v_x_2008_, 0);
v_vs_2013_ = lean_ctor_get(v_x_2008_, 1);
v_isSharedCheck_2037_ = !lean_is_exclusive(v_x_2008_);
if (v_isSharedCheck_2037_ == 0)
{
v___x_2015_ = v_x_2008_;
v_isShared_2016_ = v_isSharedCheck_2037_;
goto v_resetjp_2014_;
}
else
{
lean_inc(v_vs_2013_);
lean_inc(v_ks_2012_);
lean_dec(v_x_2008_);
v___x_2015_ = lean_box(0);
v_isShared_2016_ = v_isSharedCheck_2037_;
goto v_resetjp_2014_;
}
v_resetjp_2014_:
{
lean_object* v___x_2017_; uint8_t v___x_2018_; 
v___x_2017_ = lean_array_get_size(v_ks_2012_);
v___x_2018_ = lean_nat_dec_lt(v_x_2009_, v___x_2017_);
if (v___x_2018_ == 0)
{
lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2022_; 
lean_dec(v_x_2009_);
v___x_2019_ = lean_array_push(v_ks_2012_, v_x_2010_);
v___x_2020_ = lean_array_push(v_vs_2013_, v_x_2011_);
if (v_isShared_2016_ == 0)
{
lean_ctor_set(v___x_2015_, 1, v___x_2020_);
lean_ctor_set(v___x_2015_, 0, v___x_2019_);
v___x_2022_ = v___x_2015_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v___x_2019_);
lean_ctor_set(v_reuseFailAlloc_2023_, 1, v___x_2020_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
else
{
lean_object* v_k_x27_2024_; uint8_t v___x_2025_; 
v_k_x27_2024_ = lean_array_fget_borrowed(v_ks_2012_, v_x_2009_);
v___x_2025_ = l_Lean_instBEqMVarId_beq(v_x_2010_, v_k_x27_2024_);
if (v___x_2025_ == 0)
{
lean_object* v___x_2027_; 
if (v_isShared_2016_ == 0)
{
v___x_2027_ = v___x_2015_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2031_; 
v_reuseFailAlloc_2031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v_ks_2012_);
lean_ctor_set(v_reuseFailAlloc_2031_, 1, v_vs_2013_);
v___x_2027_ = v_reuseFailAlloc_2031_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
lean_object* v___x_2028_; lean_object* v___x_2029_; 
v___x_2028_ = lean_unsigned_to_nat(1u);
v___x_2029_ = lean_nat_add(v_x_2009_, v___x_2028_);
lean_dec(v_x_2009_);
v_x_2008_ = v___x_2027_;
v_x_2009_ = v___x_2029_;
goto _start;
}
}
else
{
lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2035_; 
v___x_2032_ = lean_array_fset(v_ks_2012_, v_x_2009_, v_x_2010_);
v___x_2033_ = lean_array_fset(v_vs_2013_, v_x_2009_, v_x_2011_);
lean_dec(v_x_2009_);
if (v_isShared_2016_ == 0)
{
lean_ctor_set(v___x_2015_, 1, v___x_2033_);
lean_ctor_set(v___x_2015_, 0, v___x_2032_);
v___x_2035_ = v___x_2015_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2036_; 
v_reuseFailAlloc_2036_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2036_, 0, v___x_2032_);
lean_ctor_set(v_reuseFailAlloc_2036_, 1, v___x_2033_);
v___x_2035_ = v_reuseFailAlloc_2036_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
return v___x_2035_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(lean_object* v_n_2038_, lean_object* v_k_2039_, lean_object* v_v_2040_){
_start:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; 
v___x_2041_ = lean_unsigned_to_nat(0u);
v___x_2042_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_n_2038_, v___x_2041_, v_k_2039_, v_v_2040_);
return v___x_2042_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2043_; 
v___x_2043_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2043_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(lean_object* v_x_2044_, size_t v_x_2045_, size_t v_x_2046_, lean_object* v_x_2047_, lean_object* v_x_2048_){
_start:
{
if (lean_ptr_tag(v_x_2044_) == 0)
{
lean_object* v_es_2049_; size_t v___x_2050_; size_t v___x_2051_; lean_object* v_j_2052_; lean_object* v___x_2053_; uint8_t v___x_2054_; 
v_es_2049_ = lean_ctor_get(v_x_2044_, 0);
v___x_2050_ = ((size_t)31ULL);
v___x_2051_ = lean_usize_land(v_x_2045_, v___x_2050_);
v_j_2052_ = lean_usize_to_nat(v___x_2051_);
v___x_2053_ = lean_array_get_size(v_es_2049_);
v___x_2054_ = lean_nat_dec_lt(v_j_2052_, v___x_2053_);
if (v___x_2054_ == 0)
{
lean_dec(v_j_2052_);
lean_dec(v_x_2048_);
lean_dec(v_x_2047_);
return v_x_2044_;
}
else
{
lean_object* v___x_2056_; uint8_t v_isShared_2057_; uint8_t v_isSharedCheck_2094_; 
lean_inc_ref(v_es_2049_);
v_isSharedCheck_2094_ = !lean_is_exclusive(v_x_2044_);
if (v_isSharedCheck_2094_ == 0)
{
lean_object* v_unused_2095_; 
v_unused_2095_ = lean_ctor_get(v_x_2044_, 0);
lean_dec(v_unused_2095_);
v___x_2056_ = v_x_2044_;
v_isShared_2057_ = v_isSharedCheck_2094_;
goto v_resetjp_2055_;
}
else
{
lean_dec(v_x_2044_);
v___x_2056_ = lean_box(0);
v_isShared_2057_ = v_isSharedCheck_2094_;
goto v_resetjp_2055_;
}
v_resetjp_2055_:
{
lean_object* v_xs_2058_; lean_object* v_v_2059_; lean_object* v___x_2060_; lean_object* v_xs_x27_2061_; lean_object* v___y_2063_; 
v_xs_2058_ = lean_ensure_exclusive_array(v_es_2049_);
v_v_2059_ = lean_array_fget_borrowed(v_xs_2058_, v_j_2052_);
v___x_2060_ = lean_box(0);
v_xs_x27_2061_ = lean_array_fset_exclusive_no_dec(v_xs_2058_, v_j_2052_, v___x_2060_);
switch(lean_obj_tag(v_v_2059_))
{
case 0:
{
lean_object* v_key_2068_; lean_object* v_val_2069_; lean_object* v___x_2071_; uint8_t v_isShared_2072_; uint8_t v_isSharedCheck_2079_; 
v_key_2068_ = lean_ctor_get(v_v_2059_, 0);
v_val_2069_ = lean_ctor_get(v_v_2059_, 1);
v_isSharedCheck_2079_ = !lean_is_exclusive(v_v_2059_);
if (v_isSharedCheck_2079_ == 0)
{
v___x_2071_ = v_v_2059_;
v_isShared_2072_ = v_isSharedCheck_2079_;
goto v_resetjp_2070_;
}
else
{
lean_inc(v_val_2069_);
lean_inc(v_key_2068_);
lean_dec(v_v_2059_);
v___x_2071_ = lean_box(0);
v_isShared_2072_ = v_isSharedCheck_2079_;
goto v_resetjp_2070_;
}
v_resetjp_2070_:
{
uint8_t v___x_2073_; 
v___x_2073_ = l_Lean_instBEqMVarId_beq(v_x_2047_, v_key_2068_);
if (v___x_2073_ == 0)
{
lean_object* v___x_2074_; lean_object* v___x_2075_; 
lean_del_object(v___x_2071_);
v___x_2074_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2068_, v_val_2069_, v_x_2047_, v_x_2048_);
v___x_2075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2074_);
v___y_2063_ = v___x_2075_;
goto v___jp_2062_;
}
else
{
lean_object* v___x_2077_; 
lean_dec(v_val_2069_);
lean_dec(v_key_2068_);
if (v_isShared_2072_ == 0)
{
lean_ctor_set(v___x_2071_, 1, v_x_2048_);
lean_ctor_set(v___x_2071_, 0, v_x_2047_);
v___x_2077_ = v___x_2071_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2078_; 
v_reuseFailAlloc_2078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2078_, 0, v_x_2047_);
lean_ctor_set(v_reuseFailAlloc_2078_, 1, v_x_2048_);
v___x_2077_ = v_reuseFailAlloc_2078_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
v___y_2063_ = v___x_2077_;
goto v___jp_2062_;
}
}
}
}
case 1:
{
lean_object* v_node_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2092_; 
v_node_2080_ = lean_ctor_get(v_v_2059_, 0);
v_isSharedCheck_2092_ = !lean_is_exclusive(v_v_2059_);
if (v_isSharedCheck_2092_ == 0)
{
v___x_2082_ = v_v_2059_;
v_isShared_2083_ = v_isSharedCheck_2092_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_node_2080_);
lean_dec(v_v_2059_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2092_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
size_t v___x_2084_; size_t v___x_2085_; size_t v___x_2086_; size_t v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2090_; 
v___x_2084_ = ((size_t)5ULL);
v___x_2085_ = lean_usize_shift_right(v_x_2045_, v___x_2084_);
v___x_2086_ = ((size_t)1ULL);
v___x_2087_ = lean_usize_add(v_x_2046_, v___x_2086_);
v___x_2088_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_node_2080_, v___x_2085_, v___x_2087_, v_x_2047_, v_x_2048_);
if (v_isShared_2083_ == 0)
{
lean_ctor_set(v___x_2082_, 0, v___x_2088_);
v___x_2090_ = v___x_2082_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v___x_2088_);
v___x_2090_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
v___y_2063_ = v___x_2090_;
goto v___jp_2062_;
}
}
}
case 2:
{
lean_object* v___x_2093_; 
v___x_2093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2093_, 0, v_x_2047_);
lean_ctor_set(v___x_2093_, 1, v_x_2048_);
v___y_2063_ = v___x_2093_;
goto v___jp_2062_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2062_:
{
lean_object* v___x_2064_; lean_object* v___x_2066_; 
v___x_2064_ = lean_array_fset(v_xs_x27_2061_, v_j_2052_, v___y_2063_);
lean_dec(v_j_2052_);
if (v_isShared_2057_ == 0)
{
lean_ctor_set(v___x_2056_, 0, v___x_2064_);
v___x_2066_ = v___x_2056_;
goto v_reusejp_2065_;
}
else
{
lean_object* v_reuseFailAlloc_2067_; 
v_reuseFailAlloc_2067_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2067_, 0, v___x_2064_);
v___x_2066_ = v_reuseFailAlloc_2067_;
goto v_reusejp_2065_;
}
v_reusejp_2065_:
{
return v___x_2066_;
}
}
}
}
}
else
{
lean_object* v_ks_2096_; lean_object* v_vs_2097_; lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2115_; 
v_ks_2096_ = lean_ctor_get(v_x_2044_, 0);
v_vs_2097_ = lean_ctor_get(v_x_2044_, 1);
v_isSharedCheck_2115_ = !lean_is_exclusive(v_x_2044_);
if (v_isSharedCheck_2115_ == 0)
{
v___x_2099_ = v_x_2044_;
v_isShared_2100_ = v_isSharedCheck_2115_;
goto v_resetjp_2098_;
}
else
{
lean_inc(v_vs_2097_);
lean_inc(v_ks_2096_);
lean_dec(v_x_2044_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2115_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
lean_object* v___x_2102_; 
if (v_isShared_2100_ == 0)
{
v___x_2102_ = v___x_2099_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v_ks_2096_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_vs_2097_);
v___x_2102_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
lean_object* v_newNode_2103_; size_t v___x_2104_; uint8_t v___x_2105_; 
v_newNode_2103_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(v___x_2102_, v_x_2047_, v_x_2048_);
v___x_2104_ = ((size_t)7ULL);
v___x_2105_ = lean_usize_dec_le(v___x_2104_, v_x_2046_);
if (v___x_2105_ == 0)
{
lean_object* v___x_2106_; lean_object* v___x_2107_; uint8_t v___x_2108_; 
v___x_2106_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2103_);
v___x_2107_ = lean_unsigned_to_nat(4u);
v___x_2108_ = lean_nat_dec_lt(v___x_2106_, v___x_2107_);
lean_dec(v___x_2106_);
if (v___x_2108_ == 0)
{
lean_object* v_ks_2109_; lean_object* v_vs_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; 
v_ks_2109_ = lean_ctor_get(v_newNode_2103_, 0);
lean_inc_ref(v_ks_2109_);
v_vs_2110_ = lean_ctor_get(v_newNode_2103_, 1);
lean_inc_ref(v_vs_2110_);
lean_dec_ref(v_newNode_2103_);
v___x_2111_ = lean_unsigned_to_nat(0u);
v___x_2112_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_2113_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_x_2046_, v_ks_2109_, v_vs_2110_, v___x_2111_, v___x_2112_);
lean_dec_ref(v_vs_2110_);
lean_dec_ref(v_ks_2109_);
return v___x_2113_;
}
else
{
return v_newNode_2103_;
}
}
else
{
return v_newNode_2103_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(size_t v_depth_2116_, lean_object* v_keys_2117_, lean_object* v_vals_2118_, lean_object* v_i_2119_, lean_object* v_entries_2120_){
_start:
{
lean_object* v___x_2121_; uint8_t v___x_2122_; 
v___x_2121_ = lean_array_get_size(v_keys_2117_);
v___x_2122_ = lean_nat_dec_lt(v_i_2119_, v___x_2121_);
if (v___x_2122_ == 0)
{
lean_dec(v_i_2119_);
return v_entries_2120_;
}
else
{
lean_object* v_k_2123_; lean_object* v_v_2124_; uint64_t v___x_2125_; size_t v_h_2126_; size_t v___x_2127_; lean_object* v___x_2128_; size_t v___x_2129_; size_t v___x_2130_; size_t v___x_2131_; size_t v_h_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; 
v_k_2123_ = lean_array_fget_borrowed(v_keys_2117_, v_i_2119_);
v_v_2124_ = lean_array_fget_borrowed(v_vals_2118_, v_i_2119_);
v___x_2125_ = l_Lean_instHashableMVarId_hash(v_k_2123_);
v_h_2126_ = lean_uint64_to_usize(v___x_2125_);
v___x_2127_ = ((size_t)5ULL);
v___x_2128_ = lean_unsigned_to_nat(1u);
v___x_2129_ = ((size_t)1ULL);
v___x_2130_ = lean_usize_sub(v_depth_2116_, v___x_2129_);
v___x_2131_ = lean_usize_mul(v___x_2127_, v___x_2130_);
v_h_2132_ = lean_usize_shift_right(v_h_2126_, v___x_2131_);
v___x_2133_ = lean_nat_add(v_i_2119_, v___x_2128_);
lean_dec(v_i_2119_);
lean_inc(v_v_2124_);
lean_inc(v_k_2123_);
v___x_2134_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_entries_2120_, v_h_2132_, v_depth_2116_, v_k_2123_, v_v_2124_);
v_i_2119_ = v___x_2133_;
v_entries_2120_ = v___x_2134_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_depth_2136_, lean_object* v_keys_2137_, lean_object* v_vals_2138_, lean_object* v_i_2139_, lean_object* v_entries_2140_){
_start:
{
size_t v_depth_boxed_2141_; lean_object* v_res_2142_; 
v_depth_boxed_2141_ = lean_unbox_usize(v_depth_2136_);
lean_dec(v_depth_2136_);
v_res_2142_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_boxed_2141_, v_keys_2137_, v_vals_2138_, v_i_2139_, v_entries_2140_);
lean_dec_ref(v_vals_2138_);
lean_dec_ref(v_keys_2137_);
return v_res_2142_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_2143_, lean_object* v_x_2144_, lean_object* v_x_2145_, lean_object* v_x_2146_, lean_object* v_x_2147_){
_start:
{
size_t v_x_2273__boxed_2148_; size_t v_x_2274__boxed_2149_; lean_object* v_res_2150_; 
v_x_2273__boxed_2148_ = lean_unbox_usize(v_x_2144_);
lean_dec(v_x_2144_);
v_x_2274__boxed_2149_ = lean_unbox_usize(v_x_2145_);
lean_dec(v_x_2145_);
v_res_2150_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2143_, v_x_2273__boxed_2148_, v_x_2274__boxed_2149_, v_x_2146_, v_x_2147_);
return v_res_2150_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(lean_object* v_x_2151_, lean_object* v_x_2152_, lean_object* v_x_2153_){
_start:
{
uint64_t v___x_2154_; size_t v___x_2155_; size_t v___x_2156_; lean_object* v___x_2157_; 
v___x_2154_ = l_Lean_instHashableMVarId_hash(v_x_2152_);
v___x_2155_ = lean_uint64_to_usize(v___x_2154_);
v___x_2156_ = ((size_t)1ULL);
v___x_2157_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2151_, v___x_2155_, v___x_2156_, v_x_2152_, v_x_2153_);
return v___x_2157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(lean_object* v_mvarId_2158_, lean_object* v_val_2159_, lean_object* v___y_2160_){
_start:
{
lean_object* v___x_2162_; lean_object* v_mctx_2163_; lean_object* v_cache_2164_; lean_object* v_zetaDeltaFVarIds_2165_; lean_object* v_postponed_2166_; lean_object* v_diag_2167_; lean_object* v___x_2169_; uint8_t v_isShared_2170_; uint8_t v_isSharedCheck_2196_; 
v___x_2162_ = lean_st_ref_take(v___y_2160_);
v_mctx_2163_ = lean_ctor_get(v___x_2162_, 0);
v_cache_2164_ = lean_ctor_get(v___x_2162_, 1);
v_zetaDeltaFVarIds_2165_ = lean_ctor_get(v___x_2162_, 2);
v_postponed_2166_ = lean_ctor_get(v___x_2162_, 3);
v_diag_2167_ = lean_ctor_get(v___x_2162_, 4);
v_isSharedCheck_2196_ = !lean_is_exclusive(v___x_2162_);
if (v_isSharedCheck_2196_ == 0)
{
v___x_2169_ = v___x_2162_;
v_isShared_2170_ = v_isSharedCheck_2196_;
goto v_resetjp_2168_;
}
else
{
lean_inc(v_diag_2167_);
lean_inc(v_postponed_2166_);
lean_inc(v_zetaDeltaFVarIds_2165_);
lean_inc(v_cache_2164_);
lean_inc(v_mctx_2163_);
lean_dec(v___x_2162_);
v___x_2169_ = lean_box(0);
v_isShared_2170_ = v_isSharedCheck_2196_;
goto v_resetjp_2168_;
}
v_resetjp_2168_:
{
lean_object* v_depth_2171_; lean_object* v_levelAssignDepth_2172_; lean_object* v_lmvarCounter_2173_; lean_object* v_mvarCounter_2174_; lean_object* v_lDecls_2175_; lean_object* v_decls_2176_; lean_object* v_userNames_2177_; lean_object* v_lAssignment_2178_; lean_object* v_eAssignment_2179_; lean_object* v_dAssignment_2180_; lean_object* v_instanceTypedMVars_2181_; lean_object* v___x_2183_; uint8_t v_isShared_2184_; uint8_t v_isSharedCheck_2195_; 
v_depth_2171_ = lean_ctor_get(v_mctx_2163_, 0);
v_levelAssignDepth_2172_ = lean_ctor_get(v_mctx_2163_, 1);
v_lmvarCounter_2173_ = lean_ctor_get(v_mctx_2163_, 2);
v_mvarCounter_2174_ = lean_ctor_get(v_mctx_2163_, 3);
v_lDecls_2175_ = lean_ctor_get(v_mctx_2163_, 4);
v_decls_2176_ = lean_ctor_get(v_mctx_2163_, 5);
v_userNames_2177_ = lean_ctor_get(v_mctx_2163_, 6);
v_lAssignment_2178_ = lean_ctor_get(v_mctx_2163_, 7);
v_eAssignment_2179_ = lean_ctor_get(v_mctx_2163_, 8);
v_dAssignment_2180_ = lean_ctor_get(v_mctx_2163_, 9);
v_instanceTypedMVars_2181_ = lean_ctor_get(v_mctx_2163_, 10);
v_isSharedCheck_2195_ = !lean_is_exclusive(v_mctx_2163_);
if (v_isSharedCheck_2195_ == 0)
{
v___x_2183_ = v_mctx_2163_;
v_isShared_2184_ = v_isSharedCheck_2195_;
goto v_resetjp_2182_;
}
else
{
lean_inc(v_instanceTypedMVars_2181_);
lean_inc(v_dAssignment_2180_);
lean_inc(v_eAssignment_2179_);
lean_inc(v_lAssignment_2178_);
lean_inc(v_userNames_2177_);
lean_inc(v_decls_2176_);
lean_inc(v_lDecls_2175_);
lean_inc(v_mvarCounter_2174_);
lean_inc(v_lmvarCounter_2173_);
lean_inc(v_levelAssignDepth_2172_);
lean_inc(v_depth_2171_);
lean_dec(v_mctx_2163_);
v___x_2183_ = lean_box(0);
v_isShared_2184_ = v_isSharedCheck_2195_;
goto v_resetjp_2182_;
}
v_resetjp_2182_:
{
lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2188_; 
v___x_2185_ = lean_box(0);
v___x_2186_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(v_eAssignment_2179_, v_mvarId_2158_, v_val_2159_);
if (v_isShared_2184_ == 0)
{
lean_ctor_set(v___x_2183_, 8, v___x_2186_);
v___x_2188_ = v___x_2183_;
goto v_reusejp_2187_;
}
else
{
lean_object* v_reuseFailAlloc_2194_; 
v_reuseFailAlloc_2194_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2194_, 0, v_depth_2171_);
lean_ctor_set(v_reuseFailAlloc_2194_, 1, v_levelAssignDepth_2172_);
lean_ctor_set(v_reuseFailAlloc_2194_, 2, v_lmvarCounter_2173_);
lean_ctor_set(v_reuseFailAlloc_2194_, 3, v_mvarCounter_2174_);
lean_ctor_set(v_reuseFailAlloc_2194_, 4, v_lDecls_2175_);
lean_ctor_set(v_reuseFailAlloc_2194_, 5, v_decls_2176_);
lean_ctor_set(v_reuseFailAlloc_2194_, 6, v_userNames_2177_);
lean_ctor_set(v_reuseFailAlloc_2194_, 7, v_lAssignment_2178_);
lean_ctor_set(v_reuseFailAlloc_2194_, 8, v___x_2186_);
lean_ctor_set(v_reuseFailAlloc_2194_, 9, v_dAssignment_2180_);
lean_ctor_set(v_reuseFailAlloc_2194_, 10, v_instanceTypedMVars_2181_);
v___x_2188_ = v_reuseFailAlloc_2194_;
goto v_reusejp_2187_;
}
v_reusejp_2187_:
{
lean_object* v___x_2190_; 
if (v_isShared_2170_ == 0)
{
lean_ctor_set(v___x_2169_, 0, v___x_2188_);
v___x_2190_ = v___x_2169_;
goto v_reusejp_2189_;
}
else
{
lean_object* v_reuseFailAlloc_2193_; 
v_reuseFailAlloc_2193_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2193_, 0, v___x_2188_);
lean_ctor_set(v_reuseFailAlloc_2193_, 1, v_cache_2164_);
lean_ctor_set(v_reuseFailAlloc_2193_, 2, v_zetaDeltaFVarIds_2165_);
lean_ctor_set(v_reuseFailAlloc_2193_, 3, v_postponed_2166_);
lean_ctor_set(v_reuseFailAlloc_2193_, 4, v_diag_2167_);
v___x_2190_ = v_reuseFailAlloc_2193_;
goto v_reusejp_2189_;
}
v_reusejp_2189_:
{
lean_object* v___x_2191_; uint8_t v_tag_2192_; 
v___x_2191_ = lean_st_ref_put(v___y_2160_, v___x_2190_);
v_tag_2192_ = 0;
struct lean_results_1 _res = {v___x_2185_, v_tag_2192_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg___boxed(lean_object* v_mvarId_2197_, lean_object* v_val_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_){
_start:
{
lean_object* v_res_2201_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2197_, v_val_2198_, v___y_2199_);
v_res_2201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2201_, 0, _res.v0);
}
lean_dec(v___y_2199_);
return v_res_2201_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(lean_object* v_as_2205_, size_t v_sz_2206_, size_t v_i_2207_, lean_object* v_b_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
lean_object* v_a_2215_; uint8_t v___x_2220_; 
v___x_2220_ = lean_usize_dec_lt(v_i_2207_, v_sz_2206_);
if (v___x_2220_ == 0)
{
uint8_t v_tag_2221_; 
v_tag_2221_ = 0;
struct lean_results_1 _res = {v_b_2208_, v_tag_2221_};
return _res;
}
else
{
lean_object* v_a_2222_; lean_object* v_test_2223_; lean_object* v_v_2224_; lean_object* v_h_2225_; lean_object* v_fst_2226_; lean_object* v_fst_2227_; lean_object* v_snd_2228_; lean_object* v___x_2230_; uint8_t v_isShared_2231_; uint8_t v_isSharedCheck_2255_; 
v_a_2222_ = lean_array_uget_borrowed(v_as_2205_, v_i_2207_);
v_test_2223_ = lean_ctor_get(v_a_2222_, 0);
v_v_2224_ = lean_ctor_get(v_a_2222_, 1);
v_h_2225_ = lean_ctor_get(v_a_2222_, 2);
v_fst_2226_ = lean_ctor_get(v_test_2223_, 0);
v_fst_2227_ = lean_ctor_get(v_b_2208_, 0);
v_snd_2228_ = lean_ctor_get(v_b_2208_, 1);
v_isSharedCheck_2255_ = !lean_is_exclusive(v_b_2208_);
if (v_isSharedCheck_2255_ == 0)
{
v___x_2230_ = v_b_2208_;
v_isShared_2231_ = v_isSharedCheck_2255_;
goto v_resetjp_2229_;
}
else
{
lean_inc(v_snd_2228_);
lean_inc(v_fst_2227_);
lean_dec(v_b_2208_);
v___x_2230_ = lean_box(0);
v_isShared_2231_ = v_isSharedCheck_2255_;
goto v_resetjp_2229_;
}
v_resetjp_2229_:
{
uint8_t v___x_2232_; 
lean_inc(v_fst_2226_);
v___x_2232_ = l_Lean_Expr_containsFVar(v_snd_2228_, v_fst_2226_);
if (v___x_2232_ == 0)
{
lean_object* v___x_2234_; 
if (v_isShared_2231_ == 0)
{
v___x_2234_ = v___x_2230_;
goto v_reusejp_2233_;
}
else
{
lean_object* v_reuseFailAlloc_2235_; 
v_reuseFailAlloc_2235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2235_, 0, v_fst_2227_);
lean_ctor_set(v_reuseFailAlloc_2235_, 1, v_snd_2228_);
v___x_2234_ = v_reuseFailAlloc_2235_;
goto v_reusejp_2233_;
}
v_reusejp_2233_:
{
v_a_2215_ = v___x_2234_;
goto v___jp_2214_;
}
}
else
{
lean_object* v___y_2236_; uint8_t v___y_2237_; 
lean_inc(v_fst_2226_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_fst_2226_, v___y_2209_, v___y_2211_, v___y_2212_);
v___y_2236_ = _res.v0;
v___y_2237_ = _res.v1;
}
if (v___y_2237_ == 0)
{
lean_object* v___x_2238_; uint8_t v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___y_2247_; uint8_t v___y_2248_; 
v___x_2238_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1));
v___x_2239_ = 0;
lean_inc(v_fst_2226_);
v___x_2240_ = l_Lean_mkFVar(v_fst_2226_);
v___x_2241_ = lean_unsigned_to_nat(1u);
v___x_2242_ = lean_mk_empty_array_with_capacity(v___x_2241_);
lean_inc_ref(v___x_2240_);
v___x_2243_ = lean_array_push(v___x_2242_, v___x_2240_);
v___x_2244_ = lean_expr_abstract(v_snd_2228_, v___x_2243_);
lean_dec_ref(v___x_2243_);
v___x_2245_ = l_Lean_mkLambda(v___x_2238_, v___x_2239_, v___y_2236_, v___x_2244_);
lean_inc(v_h_2225_);
v___x_2246_ = l_Lean_mkFVar(v_h_2225_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqNDRec(v___x_2245_, v_fst_2227_, v___x_2246_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_);
v___y_2247_ = _res.v0;
v___y_2248_ = _res.v1;
}
if (v___y_2248_ == 0)
{
lean_object* v___x_2249_; lean_object* v___x_2251_; 
v___x_2249_ = l_Lean_Expr_replaceFVar(v_snd_2228_, v___x_2240_, v_v_2224_);
lean_dec(v_snd_2228_);
if (v_isShared_2231_ == 0)
{
lean_ctor_set(v___x_2230_, 1, v___x_2249_);
lean_ctor_set(v___x_2230_, 0, v___y_2247_);
v___x_2251_ = v___x_2230_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v___y_2247_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v___x_2249_);
v___x_2251_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
v_a_2215_ = v___x_2251_;
goto v___jp_2214_;
}
}
else
{
uint8_t v_tag_2253_; 
lean_dec_ref(v___x_2240_);
lean_del_object(v___x_2230_);
lean_dec(v_snd_2228_);
v_tag_2253_ = 1;
struct lean_results_1 _res = {v___y_2247_, v_tag_2253_};
return _res;
}
}
else
{
uint8_t v_tag_2254_; 
lean_del_object(v___x_2230_);
lean_dec(v_snd_2228_);
lean_dec(v_fst_2227_);
v_tag_2254_ = 1;
struct lean_results_1 _res = {v___y_2236_, v_tag_2254_};
return _res;
}
}
}
}
v___jp_2214_:
{
size_t v___x_2216_; size_t v___x_2217_; 
v___x_2216_ = ((size_t)1ULL);
v___x_2217_ = lean_usize_add(v_i_2207_, v___x_2216_);
v_i_2207_ = v___x_2217_;
v_b_2208_ = v_a_2215_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___boxed(lean_object* v_as_2256_, lean_object* v_sz_2257_, lean_object* v_i_2258_, lean_object* v_b_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_){
_start:
{
size_t v_sz_boxed_2265_; size_t v_i_boxed_2266_; lean_object* v_res_2267_; 
v_sz_boxed_2265_ = lean_unbox_usize(v_sz_2257_);
lean_dec(v_sz_2257_);
v_i_boxed_2266_ = lean_unbox_usize(v_i_2258_);
lean_dec(v_i_2258_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(v_as_2256_, v_sz_boxed_2265_, v_i_boxed_2266_, v_b_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_);
v_res_2267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2267_, 0, _res.v0);
}
lean_dec(v___y_2263_);
lean_dec_ref(v___y_2262_);
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec_ref(v_as_2256_);
return v_res_2267_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0(lean_object* v_hyp_2268_, lean_object* v_proof_2269_, lean_object* v_kept_2270_, lean_object* v_mvarId_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_){
_start:
{
lean_object* v___y_2277_; uint8_t v___y_2278_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_hyp_2268_, v___y_2272_, v___y_2274_, v___y_2275_);
v___y_2277_ = _res.v0;
v___y_2278_ = _res.v1;
}
if (v___y_2278_ == 0)
{
lean_object* v___y_2279_; uint8_t v___y_2280_; lean_object* v___x_2281_; size_t v_sz_2282_; size_t v___x_2283_; lean_object* v___y_2284_; uint8_t v___y_2285_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___y_2277_, v___y_2273_);
v___y_2279_ = _res.v0;
v___y_2280_ = _res.v1;
}
v___x_2281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2281_, 0, v_proof_2269_);
lean_ctor_set(v___x_2281_, 1, v___y_2279_);
v_sz_2282_ = lean_array_size(v_kept_2270_);
v___x_2283_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(v_kept_2270_, v_sz_2282_, v___x_2283_, v___x_2281_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_);
v___y_2284_ = _res.v0;
v___y_2285_ = _res.v1;
}
if (v___y_2285_ == 0)
{
lean_object* v_fst_2286_; lean_object* v_snd_2287_; lean_object* v___y_2288_; uint8_t v___y_2289_; 
v_fst_2286_ = lean_ctor_get(v___y_2284_, 0);
lean_inc(v_fst_2286_);
v_snd_2287_ = lean_ctor_get(v___y_2284_, 1);
lean_inc(v_snd_2287_);
lean_dec(v___y_2284_);
{
struct lean_results_1 _res = l_Lean_Meta_mkGenDiseqFalseProof_x3f(v_fst_2286_, v_snd_2287_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_);
v___y_2288_ = _res.v0;
v___y_2289_ = _res.v1;
}
if (v___y_2289_ == 0)
{
if (lean_obj_tag(v___y_2288_) == 1)
{
lean_object* v_val_2290_; lean_object* v___y_2291_; uint8_t v___y_2292_; 
v_val_2290_ = lean_ctor_get(v___y_2288_, 0);
lean_inc(v_val_2290_);
lean_dec_ref_known(v___y_2288_, 1);
lean_inc(v_mvarId_2271_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2271_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_);
v___y_2291_ = _res.v0;
v___y_2292_ = _res.v1;
}
if (v___y_2292_ == 0)
{
lean_object* v___y_2293_; uint8_t v___y_2294_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFalseElim(v___y_2291_, v_val_2290_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_);
v___y_2293_ = _res.v0;
v___y_2294_ = _res.v1;
}
if (v___y_2294_ == 0)
{
lean_object* v___y_2295_; uint8_t v___y_2296_; uint8_t v___x_2297_; uint8_t v_tag_2298_; lean_object* v___x_2299_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2271_, v___y_2293_, v___y_2273_);
v___y_2295_ = _res.v0;
v___y_2296_ = _res.v1;
}
lean_dec(v___y_2295_);
v___x_2297_ = 1;
v_tag_2298_ = 0;
v___x_2299_ = lean_box(v___x_2297_);
struct lean_results_1 _res = {v___x_2299_, v_tag_2298_};
return _res;
}
else
{
uint8_t v_tag_2300_; 
lean_dec(v_mvarId_2271_);
v_tag_2300_ = 1;
struct lean_results_1 _res = {v___y_2293_, v_tag_2300_};
return _res;
}
}
else
{
uint8_t v_tag_2301_; 
lean_dec(v_val_2290_);
lean_dec(v_mvarId_2271_);
v_tag_2301_ = 1;
struct lean_results_1 _res = {v___y_2291_, v_tag_2301_};
return _res;
}
}
else
{
uint8_t v___x_2302_; uint8_t v_tag_2303_; lean_object* v___x_2304_; 
lean_dec(v___y_2288_);
lean_dec(v_mvarId_2271_);
v___x_2302_ = 0;
v_tag_2303_ = 0;
v___x_2304_ = lean_box(v___x_2302_);
struct lean_results_1 _res = {v___x_2304_, v_tag_2303_};
return _res;
}
}
else
{
uint8_t v_tag_2305_; 
lean_dec(v_mvarId_2271_);
v_tag_2305_ = 1;
struct lean_results_1 _res = {v___y_2288_, v_tag_2305_};
return _res;
}
}
else
{
uint8_t v_tag_2306_; 
lean_dec(v_mvarId_2271_);
v_tag_2306_ = 1;
struct lean_results_1 _res = {v___y_2284_, v_tag_2306_};
return _res;
}
}
else
{
uint8_t v_tag_2307_; 
lean_dec(v_mvarId_2271_);
lean_dec_ref(v_proof_2269_);
v_tag_2307_ = 1;
struct lean_results_1 _res = {v___y_2277_, v_tag_2307_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0___boxed(lean_object* v_hyp_2308_, lean_object* v_proof_2309_, lean_object* v_kept_2310_, lean_object* v_mvarId_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_){
_start:
{
lean_object* v_res_2317_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0(v_hyp_2308_, v_proof_2309_, v_kept_2310_, v_mvarId_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_);
v_res_2317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2317_, 0, _res.v0);
}
lean_dec(v___y_2315_);
lean_dec_ref(v___y_2314_);
lean_dec(v___y_2313_);
lean_dec_ref(v___y_2312_);
lean_dec_ref(v_kept_2310_);
return v_res_2317_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(lean_object* v_mvarId_2318_, lean_object* v_kept_2319_, lean_object* v_hyp_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_, lean_object* v_a_2324_){
_start:
{
lean_object* v_proof_2326_; lean_object* v___f_2327_; 
lean_inc(v_hyp_2320_);
v_proof_2326_ = l_Lean_mkFVar(v_hyp_2320_);
lean_inc(v_mvarId_2318_);
v___f_2327_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2327_, 0, v_hyp_2320_);
lean_closure_set(v___f_2327_, 1, v_proof_2326_);
lean_closure_set(v___f_2327_, 2, v_kept_2319_);
lean_closure_set(v___f_2327_, 3, v_mvarId_2318_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2318_, v___f_2327_, v_a_2321_, v_a_2322_, v_a_2323_, v_a_2324_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___boxed(lean_object* v_mvarId_2330_, lean_object* v_kept_2331_, lean_object* v_hyp_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_){
_start:
{
lean_object* v_res_2338_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(v_mvarId_2330_, v_kept_2331_, v_hyp_2332_, v_a_2333_, v_a_2334_, v_a_2335_, v_a_2336_);
v_res_2338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2338_, 0, _res.v0);
}
lean_dec(v_a_2336_);
lean_dec_ref(v_a_2335_);
lean_dec(v_a_2334_);
lean_dec_ref(v_a_2333_);
return v_res_2338_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1(lean_object* v_mvarId_2339_, lean_object* v_val_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2339_, v_val_2340_, v___y_2342_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___boxed(lean_object* v_mvarId_2348_, lean_object* v_val_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_){
_start:
{
lean_object* v_res_2355_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1(v_mvarId_2348_, v_val_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_);
v_res_2355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2355_, 0, _res.v0);
}
lean_dec(v___y_2353_);
lean_dec_ref(v___y_2352_);
lean_dec(v___y_2351_);
lean_dec_ref(v___y_2350_);
return v_res_2355_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1(lean_object* v_00_u03b2_2356_, lean_object* v_x_2357_, lean_object* v_x_2358_, lean_object* v_x_2359_){
_start:
{
lean_object* v___x_2360_; 
v___x_2360_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(v_x_2357_, v_x_2358_, v_x_2359_);
return v___x_2360_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_2361_, lean_object* v_x_2362_, size_t v_x_2363_, size_t v_x_2364_, lean_object* v_x_2365_, lean_object* v_x_2366_){
_start:
{
lean_object* v___x_2367_; 
v___x_2367_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2362_, v_x_2363_, v_x_2364_, v_x_2365_, v_x_2366_);
return v___x_2367_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2368_, lean_object* v_x_2369_, lean_object* v_x_2370_, lean_object* v_x_2371_, lean_object* v_x_2372_, lean_object* v_x_2373_){
_start:
{
size_t v_x_2729__boxed_2374_; size_t v_x_2730__boxed_2375_; lean_object* v_res_2376_; 
v_x_2729__boxed_2374_ = lean_unbox_usize(v_x_2370_);
lean_dec(v_x_2370_);
v_x_2730__boxed_2375_ = lean_unbox_usize(v_x_2371_);
lean_dec(v_x_2371_);
v_res_2376_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3(v_00_u03b2_2368_, v_x_2369_, v_x_2729__boxed_2374_, v_x_2730__boxed_2375_, v_x_2372_, v_x_2373_);
return v_res_2376_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_2377_, lean_object* v_n_2378_, lean_object* v_k_2379_, lean_object* v_v_2380_){
_start:
{
lean_object* v___x_2381_; 
v___x_2381_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(v_n_2378_, v_k_2379_, v_v_2380_);
return v___x_2381_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_2382_, size_t v_depth_2383_, lean_object* v_keys_2384_, lean_object* v_vals_2385_, lean_object* v_heq_2386_, lean_object* v_i_2387_, lean_object* v_entries_2388_){
_start:
{
lean_object* v___x_2389_; 
v___x_2389_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_2383_, v_keys_2384_, v_vals_2385_, v_i_2387_, v_entries_2388_);
return v___x_2389_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b2_2390_, lean_object* v_depth_2391_, lean_object* v_keys_2392_, lean_object* v_vals_2393_, lean_object* v_heq_2394_, lean_object* v_i_2395_, lean_object* v_entries_2396_){
_start:
{
size_t v_depth_boxed_2397_; lean_object* v_res_2398_; 
v_depth_boxed_2397_ = lean_unbox_usize(v_depth_2391_);
lean_dec(v_depth_2391_);
v_res_2398_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5(v_00_u03b2_2390_, v_depth_boxed_2397_, v_keys_2392_, v_vals_2393_, v_heq_2394_, v_i_2395_, v_entries_2396_);
lean_dec_ref(v_vals_2393_);
lean_dec_ref(v_keys_2392_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_2399_, lean_object* v_x_2400_, lean_object* v_x_2401_, lean_object* v_x_2402_, lean_object* v_x_2403_){
_start:
{
lean_object* v___x_2404_; 
v___x_2404_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_x_2400_, v_x_2401_, v_x_2402_, v_x_2403_);
return v___x_2404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(lean_object* v___x_2405_, lean_object* v___x_2406_, lean_object* v_lhs_2407_, lean_object* v_rhs_2408_, lean_object* v_type_2409_){
_start:
{
lean_object* v___x_2410_; lean_object* v___x_2411_; 
v___x_2410_ = l_Lean_mkConst(v___x_2405_, v___x_2406_);
v___x_2411_ = l_Lean_mkApp3(v___x_2410_, v_type_2409_, v_lhs_2407_, v_rhs_2408_);
return v___x_2411_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2(void){
_start:
{
lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2416_ = lean_unsigned_to_nat(0u);
v___x_2417_ = l_Lean_mkBVar(v___x_2416_);
return v___x_2417_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; 
v___x_2418_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2);
v___x_2419_ = lean_unsigned_to_nat(1u);
v___x_2420_ = lean_mk_empty_array_with_capacity(v___x_2419_);
v___x_2421_ = lean_array_push(v___x_2420_, v___x_2418_);
return v___x_2421_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1(lean_object* v_mvarId_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_){
_start:
{
lean_object* v___y_2443_; uint8_t v___y_2444_; 
lean_inc(v_mvarId_2428_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2428_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
v___y_2443_ = _res.v0;
v___y_2444_ = _res.v1;
}
if (v___y_2444_ == 0)
{
lean_object* v___x_2448_; lean_object* v___x_2449_; uint8_t v___x_2450_; 
v___x_2448_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_2449_ = lean_unsigned_to_nat(3u);
v___x_2450_ = l_Lean_Expr_isAppOfArity(v___y_2443_, v___x_2448_, v___x_2449_);
if (v___x_2450_ == 0)
{
lean_object* v___x_2451_; uint8_t v_tag_2452_; 
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
v___x_2451_ = lean_box(0);
v_tag_2452_ = 0;
struct lean_results_1 _res = {v___x_2451_, v_tag_2452_};
return _res;
}
else
{
lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; uint8_t v___x_2456_; 
v___x_2453_ = l_Lean_Expr_appFn_x21(v___y_2443_);
v___x_2454_ = l_Lean_Expr_appArg_x21(v___x_2453_);
lean_dec_ref(v___x_2453_);
v___x_2455_ = l_Lean_Expr_cleanupAnnotations(v___x_2454_);
lean_dec_ref(v___x_2454_);
v___x_2456_ = l_Lean_Expr_isApp(v___x_2455_);
if (v___x_2456_ == 0)
{
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2440_;
}
else
{
lean_object* v___x_2457_; uint8_t v___x_2458_; 
v___x_2457_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2455_);
v___x_2458_ = l_Lean_Expr_isApp(v___x_2457_);
if (v___x_2458_ == 0)
{
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2440_;
}
else
{
lean_object* v___x_2459_; uint8_t v___x_2460_; 
v___x_2459_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2457_);
v___x_2460_ = l_Lean_Expr_isApp(v___x_2459_);
if (v___x_2460_ == 0)
{
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2440_;
}
else
{
lean_object* v___x_2461_; uint8_t v___x_2462_; 
v___x_2461_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2459_);
v___x_2462_ = l_Lean_Expr_isApp(v___x_2461_);
if (v___x_2462_ == 0)
{
lean_dec_ref(v___x_2461_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2440_;
}
else
{
lean_object* v___x_2463_; uint8_t v___x_2464_; 
v___x_2463_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2461_);
v___x_2464_ = l_Lean_Expr_isApp(v___x_2463_);
if (v___x_2464_ == 0)
{
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2461_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2440_;
}
else
{
lean_object* v___x_2465_; lean_object* v___x_2466_; uint8_t v___x_2467_; 
v___x_2465_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2463_);
v___x_2466_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__1));
v___x_2467_ = l_Lean_Expr_isConstOf(v___x_2465_, v___x_2466_);
if (v___x_2467_ == 0)
{
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2461_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2440_;
}
else
{
lean_object* v_arg_2468_; lean_object* v___x_2469_; uint8_t v___x_2470_; 
v_arg_2468_ = lean_ctor_get(v___x_2461_, 1);
lean_inc_ref(v_arg_2468_);
lean_dec_ref(v___x_2461_);
v___x_2469_ = l_Lean_Expr_cleanupAnnotations(v_arg_2468_);
v___x_2470_ = l_Lean_Expr_isApp(v___x_2469_);
if (v___x_2470_ == 0)
{
lean_dec_ref(v___x_2469_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2437_;
}
else
{
lean_object* v___x_2471_; uint8_t v___x_2472_; 
v___x_2471_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2469_);
v___x_2472_ = l_Lean_Expr_isApp(v___x_2471_);
if (v___x_2472_ == 0)
{
lean_dec_ref(v___x_2471_);
lean_dec_ref(v___x_2469_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2437_;
}
else
{
lean_object* v___x_2473_; uint8_t v___x_2474_; 
v___x_2473_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2471_);
v___x_2474_ = l_Lean_Expr_isApp(v___x_2473_);
if (v___x_2474_ == 0)
{
lean_dec_ref(v___x_2473_);
lean_dec_ref(v___x_2471_);
lean_dec_ref(v___x_2469_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2437_;
}
else
{
lean_object* v___x_2475_; uint8_t v___x_2476_; 
v___x_2475_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2473_);
v___x_2476_ = l_Lean_Expr_isConstOf(v___x_2475_, v___x_2448_);
if (v___x_2476_ == 0)
{
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v___x_2471_);
lean_dec_ref(v___x_2469_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2437_;
}
else
{
lean_object* v_arg_2477_; 
v_arg_2477_ = lean_ctor_get(v___x_2471_, 1);
lean_inc_ref(v_arg_2477_);
lean_dec_ref(v___x_2471_);
if (lean_ptr_tag(v_arg_2477_) == 1)
{
lean_object* v_fvarId_2478_; lean_object* v_arg_2479_; uint8_t v___x_2480_; 
v_fvarId_2478_ = lean_ctor_get(v_arg_2477_, 0);
lean_inc(v_fvarId_2478_);
v_arg_2479_ = lean_ctor_get(v___x_2469_, 1);
lean_inc_ref(v_arg_2479_);
lean_dec_ref(v___x_2469_);
v___x_2480_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(v_arg_2479_);
if (v___x_2480_ == 0)
{
lean_object* v___x_2481_; uint8_t v_tag_2482_; 
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
v___x_2481_ = lean_box(0);
v_tag_2482_ = 0;
struct lean_results_1 _res = {v___x_2481_, v_tag_2482_};
return _res;
}
else
{
lean_object* v_arg_2483_; lean_object* v___x_2484_; uint8_t v___x_2485_; 
v_arg_2483_ = lean_ctor_get(v___x_2457_, 1);
lean_inc_ref(v_arg_2483_);
lean_dec_ref(v___x_2457_);
v___x_2484_ = l_Lean_Expr_cleanupAnnotations(v_arg_2483_);
lean_dec_ref(v_arg_2483_);
v___x_2485_ = l_Lean_Expr_isApp(v___x_2484_);
if (v___x_2485_ == 0)
{
lean_dec_ref(v___x_2484_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2434_;
}
else
{
lean_object* v___x_2486_; uint8_t v___x_2487_; 
v___x_2486_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2484_);
v___x_2487_ = l_Lean_Expr_isApp(v___x_2486_);
if (v___x_2487_ == 0)
{
lean_dec_ref(v___x_2486_);
lean_dec_ref(v___x_2484_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec(v_fvarId_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2434_;
}
else
{
lean_object* v___x_2488_; uint8_t v___x_2489_; 
v___x_2488_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2486_);
v___x_2489_ = l_Lean_Expr_isApp(v___x_2488_);
if (v___x_2489_ == 0)
{
lean_dec_ref(v___x_2488_);
lean_dec_ref(v___x_2486_);
lean_dec_ref(v___x_2484_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec(v_fvarId_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2434_;
}
else
{
lean_object* v___x_2490_; uint8_t v___x_2491_; 
v___x_2490_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2488_);
v___x_2491_ = l_Lean_Expr_isApp(v___x_2490_);
if (v___x_2491_ == 0)
{
lean_dec_ref(v___x_2490_);
lean_dec_ref(v___x_2488_);
lean_dec_ref(v___x_2486_);
lean_dec_ref(v___x_2484_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec(v_fvarId_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2434_;
}
else
{
lean_object* v___x_2492_; uint8_t v___x_2493_; 
v___x_2492_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2490_);
v___x_2493_ = l_Lean_Expr_isApp(v___x_2492_);
if (v___x_2493_ == 0)
{
lean_dec_ref(v___x_2492_);
lean_dec_ref(v___x_2490_);
lean_dec_ref(v___x_2488_);
lean_dec_ref(v___x_2486_);
lean_dec_ref(v___x_2484_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec(v_fvarId_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2434_;
}
else
{
lean_object* v___x_2494_; lean_object* v___x_2495_; uint8_t v___x_2496_; 
v___x_2494_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2492_);
lean_dec_ref(v___x_2492_);
v___x_2495_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__1));
v___x_2496_ = l_Lean_Expr_isConstOf(v___x_2494_, v___x_2495_);
lean_dec_ref(v___x_2494_);
if (v___x_2496_ == 0)
{
lean_dec_ref(v___x_2490_);
lean_dec_ref(v___x_2488_);
lean_dec_ref(v___x_2486_);
lean_dec_ref(v___x_2484_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec(v_fvarId_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2434_;
}
else
{
lean_object* v_arg_2497_; uint8_t v___x_2498_; 
v_arg_2497_ = lean_ctor_get(v___x_2490_, 1);
lean_inc_ref(v_arg_2497_);
lean_dec_ref(v___x_2490_);
v___x_2498_ = lean_expr_eqv(v_arg_2497_, v_arg_2479_);
lean_dec_ref(v_arg_2497_);
if (v___x_2498_ == 0)
{
lean_dec_ref(v___x_2488_);
lean_dec_ref(v___x_2486_);
lean_dec_ref(v___x_2484_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec(v_fvarId_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2445_;
}
else
{
lean_object* v_arg_2499_; uint8_t v___x_2500_; 
v_arg_2499_ = lean_ctor_get(v___x_2484_, 1);
lean_inc_ref(v_arg_2499_);
lean_dec_ref(v___x_2484_);
v___x_2500_ = lean_expr_eqv(v_arg_2499_, v_arg_2477_);
lean_dec_ref(v_arg_2499_);
if (v___x_2500_ == 0)
{
lean_dec_ref(v___x_2488_);
lean_dec_ref(v___x_2486_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec(v_fvarId_2478_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
goto v___jp_2445_;
}
else
{
lean_object* v_arg_2501_; lean_object* v_arg_2502_; lean_object* v_arg_2503_; lean_object* v_arg_2504_; lean_object* v_arg_2505_; lean_object* v_arg_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; uint8_t v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___y_2515_; uint8_t v___y_2516_; 
v_arg_2501_ = lean_ctor_get(v___x_2455_, 1);
lean_inc_ref(v_arg_2501_);
lean_dec_ref(v___x_2455_);
v_arg_2502_ = lean_ctor_get(v___x_2459_, 1);
lean_inc_ref(v_arg_2502_);
lean_dec_ref(v___x_2459_);
v_arg_2503_ = lean_ctor_get(v___x_2463_, 1);
lean_inc_ref(v_arg_2503_);
lean_dec_ref(v___x_2463_);
v_arg_2504_ = lean_ctor_get(v___x_2473_, 1);
lean_inc_ref_n(v_arg_2504_, 2);
lean_dec_ref(v___x_2473_);
v_arg_2505_ = lean_ctor_get(v___x_2486_, 1);
lean_inc_ref(v_arg_2505_);
lean_dec_ref(v___x_2486_);
v_arg_2506_ = lean_ctor_get(v___x_2488_, 1);
lean_inc_ref(v_arg_2506_);
lean_dec_ref(v___x_2488_);
v___x_2507_ = l_Lean_Expr_appArg_x21(v___y_2443_);
lean_dec(v___y_2443_);
v___x_2508_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1));
v___x_2509_ = 0;
v___x_2510_ = lean_unsigned_to_nat(1u);
v___x_2511_ = lean_mk_empty_array_with_capacity(v___x_2510_);
lean_inc_ref(v_arg_2477_);
lean_inc_ref(v___x_2511_);
v___x_2512_ = lean_array_push(v___x_2511_, v_arg_2477_);
v___x_2513_ = lean_expr_abstract(v___x_2507_, v___x_2512_);
lean_dec_ref(v___x_2512_);
v___x_2514_ = l_Lean_mkLambda(v___x_2508_, v___x_2509_, v_arg_2504_, v___x_2513_);
lean_inc_ref(v___x_2514_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeCorrect(v___x_2514_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
v___y_2515_ = _res.v0;
v___y_2516_ = _res.v1;
}
if (v___y_2516_ == 0)
{
uint8_t v___x_2517_; 
v___x_2517_ = lean_unbox(v___y_2515_);
lean_dec(v___y_2515_);
if (v___x_2517_ == 0)
{
lean_object* v___x_2518_; uint8_t v_tag_2519_; 
lean_dec_ref(v___x_2514_);
lean_dec_ref(v___x_2511_);
lean_dec_ref(v___x_2507_);
lean_dec_ref(v_arg_2506_);
lean_dec_ref(v_arg_2505_);
lean_dec_ref(v_arg_2504_);
lean_dec_ref(v_arg_2503_);
lean_dec_ref(v_arg_2502_);
lean_dec_ref(v_arg_2501_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec(v_mvarId_2428_);
v___x_2518_ = lean_box(0);
v_tag_2519_ = 0;
struct lean_results_1 _res = {v___x_2518_, v_tag_2519_};
return _res;
}
else
{
lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; 
v___x_2520_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3);
lean_inc_ref(v_arg_2506_);
v___x_2521_ = l_Lean_Expr_beta(v_arg_2506_, v___x_2520_);
lean_inc_ref(v_arg_2504_);
v___x_2522_ = l_Lean_mkForall(v___x_2508_, v___x_2509_, v_arg_2504_, v___x_2521_);
lean_inc_ref(v___x_2514_);
v___x_2523_ = lean_infer_type(v___x_2514_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
if (lean_ptr_tag(v___x_2523_) == 0)
{
lean_object* v_a_2524_; lean_object* v___x_2526_; uint8_t v_isShared_2527_; uint8_t v_isSharedCheck_2595_; 
v_a_2524_ = lean_ctor_get(v___x_2523_, 0);
v_isSharedCheck_2595_ = !lean_is_exclusive(v___x_2523_);
if (v_isSharedCheck_2595_ == 0)
{
v___x_2526_ = v___x_2523_;
v_isShared_2527_ = v_isSharedCheck_2595_;
goto v_resetjp_2525_;
}
else
{
lean_inc(v_a_2524_);
lean_dec(v___x_2523_);
v___x_2526_ = lean_box(0);
v_isShared_2527_ = v_isSharedCheck_2595_;
goto v_resetjp_2525_;
}
v_resetjp_2525_:
{
lean_object* v___y_2528_; uint8_t v___y_2529_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_2524_, v___x_2522_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
v___y_2528_ = _res.v0;
v___y_2529_ = _res.v1;
}
if (v___y_2529_ == 0)
{
uint8_t v___x_2530_; 
v___x_2530_ = lean_unbox(v___y_2528_);
lean_dec(v___y_2528_);
if (v___x_2530_ == 0)
{
lean_object* v___x_2531_; uint8_t v_tag_2532_; 
lean_del_object(v___x_2526_);
lean_dec_ref(v___x_2514_);
lean_dec_ref(v___x_2511_);
lean_dec_ref(v___x_2507_);
lean_dec_ref(v_arg_2506_);
lean_dec_ref(v_arg_2505_);
lean_dec_ref(v_arg_2504_);
lean_dec_ref(v_arg_2503_);
lean_dec_ref(v_arg_2502_);
lean_dec_ref(v_arg_2501_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec(v_mvarId_2428_);
v___x_2531_ = lean_box(0);
v_tag_2532_ = 0;
struct lean_results_1 _res = {v___x_2531_, v_tag_2532_};
return _res;
}
else
{
lean_object* v___x_2533_; lean_object* v___y_2534_; uint8_t v___y_2535_; 
v___x_2533_ = l_Lean_Expr_constLevels_x21(v___x_2465_);
lean_dec_ref(v___x_2465_);
lean_inc(v_mvarId_2428_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_2428_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
v___y_2534_ = _res.v0;
v___y_2535_ = _res.v1;
}
if (v___y_2535_ == 0)
{
lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___y_2540_; uint8_t v___y_2541_; 
lean_inc_ref(v_arg_2477_);
v___x_2536_ = l_Lean_Expr_replaceFVar(v___x_2507_, v_arg_2477_, v_arg_2479_);
lean_inc_ref(v_arg_2479_);
v___x_2537_ = lean_array_push(v___x_2511_, v_arg_2479_);
lean_inc_ref(v_arg_2506_);
v___x_2538_ = l_Lean_Expr_beta(v_arg_2506_, v___x_2537_);
lean_inc_ref(v_arg_2505_);
lean_inc(v___x_2533_);
v___x_2539_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(v___x_2448_, v___x_2533_, v_arg_2505_, v___x_2536_, v___x_2538_);
lean_inc_ref(v_arg_2468_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v_arg_2468_, v___x_2539_, v___y_2431_, v___y_2432_);
v___y_2540_ = _res.v0;
v___y_2541_ = _res.v1;
}
if (v___y_2541_ == 0)
{
lean_object* v___y_2542_; uint8_t v___y_2543_; 
lean_inc(v___y_2534_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_2540_, v___y_2534_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
v___y_2542_ = _res.v0;
v___y_2543_ = _res.v1;
}
if (v___y_2543_ == 0)
{
lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___y_2549_; uint8_t v___y_2550_; 
v___x_2544_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__5));
v___x_2545_ = l_Lean_mkNot(v_arg_2468_);
lean_inc_ref(v_arg_2501_);
v___x_2546_ = l_Lean_Expr_beta(v_arg_2501_, v___x_2520_);
lean_inc(v___x_2533_);
v___x_2547_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(v___x_2448_, v___x_2533_, v___x_2546_, v___x_2507_, v_arg_2503_);
v___x_2548_ = l_Lean_mkForall(v___x_2544_, v___x_2509_, v___x_2545_, v___x_2547_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_2548_, v___y_2534_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
v___y_2549_ = _res.v0;
v___y_2550_ = _res.v1;
}
if (v___y_2550_ == 0)
{
lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___y_2568_; uint8_t v___y_2569_; lean_object* v___x_2570_; uint8_t v___x_2571_; lean_object* v___y_2572_; uint8_t v___y_2573_; 
v___x_2551_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__7));
v___x_2552_ = l_Lean_Expr_constLevels_x21(v___x_2475_);
lean_dec_ref(v___x_2475_);
v___x_2553_ = l_List_appendTR___redArg(v___x_2552_, v___x_2533_);
v___x_2554_ = l_Lean_mkConst(v___x_2551_, v___x_2553_);
v___x_2555_ = lean_unsigned_to_nat(10u);
v___x_2556_ = lean_mk_empty_array_with_capacity(v___x_2555_);
v___x_2557_ = lean_array_push(v___x_2556_, v_arg_2504_);
lean_inc_ref(v_arg_2479_);
v___x_2558_ = lean_array_push(v___x_2557_, v_arg_2479_);
v___x_2559_ = lean_array_push(v___x_2558_, v_arg_2477_);
v___x_2560_ = lean_array_push(v___x_2559_, v_arg_2502_);
v___x_2561_ = lean_array_push(v___x_2560_, v_arg_2506_);
v___x_2562_ = lean_array_push(v___x_2561_, v_arg_2505_);
v___x_2563_ = lean_array_push(v___x_2562_, v_arg_2501_);
v___x_2564_ = lean_array_push(v___x_2563_, v___x_2514_);
lean_inc(v___y_2542_);
v___x_2565_ = lean_array_push(v___x_2564_, v___y_2542_);
lean_inc(v___y_2549_);
v___x_2566_ = lean_array_push(v___x_2565_, v___y_2549_);
v___x_2567_ = l_Lean_mkAppN(v___x_2554_, v___x_2566_);
lean_dec_ref(v___x_2566_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2428_, v___x_2567_, v___y_2430_);
v___y_2568_ = _res.v0;
v___y_2569_ = _res.v1;
}
lean_dec(v___y_2568_);
v___x_2570_ = l_Lean_Expr_mvarId_x21(v___y_2542_);
lean_dec(v___y_2542_);
v___x_2571_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v___x_2570_, v___x_2571_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
v___y_2572_ = _res.v0;
v___y_2573_ = _res.v1;
}
if (v___y_2573_ == 0)
{
lean_object* v_fst_2574_; lean_object* v_snd_2575_; lean_object* v___x_2576_; lean_object* v___y_2577_; uint8_t v___y_2578_; 
v_fst_2574_ = lean_ctor_get(v___y_2572_, 0);
lean_inc(v_fst_2574_);
v_snd_2575_ = lean_ctor_get(v___y_2572_, 1);
lean_inc(v_snd_2575_);
lean_dec(v___y_2572_);
v___x_2576_ = l_Lean_Expr_mvarId_x21(v___y_2549_);
lean_dec(v___y_2549_);
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v___x_2576_, v___x_2571_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
v___y_2577_ = _res.v0;
v___y_2578_ = _res.v1;
}
if (v___y_2578_ == 0)
{
lean_object* v_snd_2579_; lean_object* v___y_2580_; uint8_t v___y_2581_; 
v_snd_2579_ = lean_ctor_get(v___y_2577_, 1);
lean_inc(v_snd_2579_);
lean_dec(v___y_2577_);
lean_inc_ref(v_arg_2479_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(v_fvarId_2478_, v_arg_2479_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
v___y_2580_ = _res.v0;
v___y_2581_ = _res.v1;
}
if (v___y_2581_ == 0)
{
lean_object* v___x_2582_; lean_object* v___x_2584_; 
v___x_2582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2582_, 0, v___y_2580_);
lean_ctor_set(v___x_2582_, 1, v_arg_2479_);
lean_ctor_set(v___x_2582_, 2, v_snd_2575_);
lean_ctor_set(v___x_2582_, 3, v_fst_2574_);
lean_ctor_set(v___x_2582_, 4, v_snd_2579_);
if (v_isShared_2527_ == 0)
{
lean_ctor_set_tag(v___x_2526_, 1);
lean_ctor_set(v___x_2526_, 0, v___x_2582_);
v___x_2584_ = v___x_2526_;
goto v_reusejp_2583_;
}
else
{
lean_object* v_reuseFailAlloc_2586_; 
v_reuseFailAlloc_2586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2586_, 0, v___x_2582_);
v___x_2584_ = v_reuseFailAlloc_2586_;
goto v_reusejp_2583_;
}
v_reusejp_2583_:
{
uint8_t v_tag_2585_; 
v_tag_2585_ = 0;
struct lean_results_1 _res = {v___x_2584_, v_tag_2585_};
return _res;
}
}
else
{
uint8_t v_tag_2587_; 
lean_dec(v_snd_2579_);
lean_dec(v_snd_2575_);
lean_dec(v_fst_2574_);
lean_del_object(v___x_2526_);
lean_dec_ref(v_arg_2479_);
v_tag_2587_ = 1;
struct lean_results_1 _res = {v___y_2580_, v_tag_2587_};
return _res;
}
}
else
{
uint8_t v_tag_2588_; 
lean_dec(v_snd_2575_);
lean_dec(v_fst_2574_);
lean_del_object(v___x_2526_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
v_tag_2588_ = 1;
struct lean_results_1 _res = {v___y_2577_, v_tag_2588_};
return _res;
}
}
else
{
uint8_t v_tag_2589_; 
lean_dec(v___y_2549_);
lean_del_object(v___x_2526_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
v_tag_2589_ = 1;
struct lean_results_1 _res = {v___y_2572_, v_tag_2589_};
return _res;
}
}
else
{
uint8_t v_tag_2590_; 
lean_dec(v___y_2542_);
lean_dec(v___x_2533_);
lean_del_object(v___x_2526_);
lean_dec_ref(v___x_2514_);
lean_dec_ref(v_arg_2506_);
lean_dec_ref(v_arg_2505_);
lean_dec_ref(v_arg_2504_);
lean_dec_ref(v_arg_2502_);
lean_dec_ref(v_arg_2501_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec_ref(v___x_2475_);
lean_dec(v_mvarId_2428_);
v_tag_2590_ = 1;
struct lean_results_1 _res = {v___y_2549_, v_tag_2590_};
return _res;
}
}
else
{
uint8_t v_tag_2591_; 
lean_dec(v___y_2534_);
lean_dec(v___x_2533_);
lean_del_object(v___x_2526_);
lean_dec_ref(v___x_2514_);
lean_dec_ref(v___x_2507_);
lean_dec_ref(v_arg_2506_);
lean_dec_ref(v_arg_2505_);
lean_dec_ref(v_arg_2504_);
lean_dec_ref(v_arg_2503_);
lean_dec_ref(v_arg_2502_);
lean_dec_ref(v_arg_2501_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v_arg_2468_);
lean_dec(v_mvarId_2428_);
v_tag_2591_ = 1;
struct lean_results_1 _res = {v___y_2542_, v_tag_2591_};
return _res;
}
}
else
{
uint8_t v_tag_2592_; 
lean_dec(v___y_2534_);
lean_dec(v___x_2533_);
lean_del_object(v___x_2526_);
lean_dec_ref(v___x_2514_);
lean_dec_ref(v___x_2507_);
lean_dec_ref(v_arg_2506_);
lean_dec_ref(v_arg_2505_);
lean_dec_ref(v_arg_2504_);
lean_dec_ref(v_arg_2503_);
lean_dec_ref(v_arg_2502_);
lean_dec_ref(v_arg_2501_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v_arg_2468_);
lean_dec(v_mvarId_2428_);
v_tag_2592_ = 1;
struct lean_results_1 _res = {v___y_2540_, v_tag_2592_};
return _res;
}
}
else
{
uint8_t v_tag_2593_; 
lean_dec(v___x_2533_);
lean_del_object(v___x_2526_);
lean_dec_ref(v___x_2514_);
lean_dec_ref(v___x_2511_);
lean_dec_ref(v___x_2507_);
lean_dec_ref(v_arg_2506_);
lean_dec_ref(v_arg_2505_);
lean_dec_ref(v_arg_2504_);
lean_dec_ref(v_arg_2503_);
lean_dec_ref(v_arg_2502_);
lean_dec_ref(v_arg_2501_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v_arg_2468_);
lean_dec(v_mvarId_2428_);
v_tag_2593_ = 1;
struct lean_results_1 _res = {v___y_2534_, v_tag_2593_};
return _res;
}
}
}
else
{
uint8_t v_tag_2594_; 
lean_del_object(v___x_2526_);
lean_dec_ref(v___x_2514_);
lean_dec_ref(v___x_2511_);
lean_dec_ref(v___x_2507_);
lean_dec_ref(v_arg_2506_);
lean_dec_ref(v_arg_2505_);
lean_dec_ref(v_arg_2504_);
lean_dec_ref(v_arg_2503_);
lean_dec_ref(v_arg_2502_);
lean_dec_ref(v_arg_2501_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec(v_mvarId_2428_);
v_tag_2594_ = 1;
struct lean_results_1 _res = {v___y_2528_, v_tag_2594_};
return _res;
}
}
}
else
{
lean_object* v_a_2596_; uint8_t v_tag_2597_; 
lean_dec_ref(v___x_2522_);
lean_dec_ref(v___x_2514_);
lean_dec_ref(v___x_2511_);
lean_dec_ref(v___x_2507_);
lean_dec_ref(v_arg_2506_);
lean_dec_ref(v_arg_2505_);
lean_dec_ref(v_arg_2504_);
lean_dec_ref(v_arg_2503_);
lean_dec_ref(v_arg_2502_);
lean_dec_ref(v_arg_2501_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec(v_mvarId_2428_);
v_a_2596_ = lean_ctor_get(v___x_2523_, 0);
lean_inc(v_a_2596_);
lean_dec_ref_known(v___x_2523_, 1);
v_tag_2597_ = 1;
struct lean_results_1 _res = {v_a_2596_, v_tag_2597_};
return _res;
}
}
}
else
{
uint8_t v_tag_2598_; 
lean_dec_ref(v___x_2514_);
lean_dec_ref(v___x_2511_);
lean_dec_ref(v___x_2507_);
lean_dec_ref(v_arg_2506_);
lean_dec_ref(v_arg_2505_);
lean_dec_ref(v_arg_2504_);
lean_dec_ref(v_arg_2503_);
lean_dec_ref(v_arg_2502_);
lean_dec_ref(v_arg_2501_);
lean_dec_ref(v_arg_2479_);
lean_dec(v_fvarId_2478_);
lean_dec_ref_known(v_arg_2477_, 1);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec(v_mvarId_2428_);
v_tag_2598_ = 1;
struct lean_results_1 _res = {v___y_2515_, v_tag_2598_};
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
lean_object* v___x_2599_; uint8_t v_tag_2600_; 
lean_dec_ref(v_arg_2477_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v___x_2469_);
lean_dec_ref(v_arg_2468_);
lean_dec_ref(v___x_2465_);
lean_dec_ref(v___x_2463_);
lean_dec_ref(v___x_2459_);
lean_dec_ref(v___x_2457_);
lean_dec_ref(v___x_2455_);
lean_dec(v___y_2443_);
lean_dec(v_mvarId_2428_);
v___x_2599_ = lean_box(0);
v_tag_2600_ = 0;
struct lean_results_1 _res = {v___x_2599_, v_tag_2600_};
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
}
v___jp_2445_:
{
lean_object* v___x_2446_; uint8_t v_tag_2447_; 
v___x_2446_ = lean_box(0);
v_tag_2447_ = 0;
struct lean_results_1 _res = {v___x_2446_, v_tag_2447_};
return _res;
}
}
else
{
uint8_t v_tag_2601_; 
lean_dec(v_mvarId_2428_);
v_tag_2601_ = 1;
struct lean_results_1 _res = {v___y_2443_, v_tag_2601_};
return _res;
}
v___jp_2434_:
{
lean_object* v___x_2435_; uint8_t v_tag_2436_; 
v___x_2435_ = lean_box(0);
v_tag_2436_ = 0;
struct lean_results_1 _res = {v___x_2435_, v_tag_2436_};
return _res;
}
v___jp_2437_:
{
lean_object* v___x_2438_; uint8_t v_tag_2439_; 
v___x_2438_ = lean_box(0);
v_tag_2439_ = 0;
struct lean_results_1 _res = {v___x_2438_, v_tag_2439_};
return _res;
}
v___jp_2440_:
{
lean_object* v___x_2441_; uint8_t v_tag_2442_; 
v___x_2441_ = lean_box(0);
v_tag_2442_ = 0;
struct lean_results_1 _res = {v___x_2441_, v_tag_2442_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___boxed(lean_object* v_mvarId_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_, lean_object* v___y_2607_){
_start:
{
lean_object* v_res_2608_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1(v_mvarId_2602_, v___y_2603_, v___y_2604_, v___y_2605_, v___y_2606_);
v_res_2608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2608_, 0, _res.v0);
}
lean_dec(v___y_2606_);
lean_dec_ref(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2603_);
return v_res_2608_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(lean_object* v_mvarId_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_, lean_object* v_a_2613_){
_start:
{
lean_object* v___f_2615_; 
lean_inc(v_mvarId_2609_);
v___f_2615_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___boxed), 6, 1);
lean_closure_set(v___f_2615_, 0, v_mvarId_2609_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2609_, v___f_2615_, v_a_2610_, v_a_2611_, v_a_2612_, v_a_2613_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___boxed(lean_object* v_mvarId_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_){
_start:
{
lean_object* v_res_2624_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v_mvarId_2618_, v_a_2619_, v_a_2620_, v_a_2621_, v_a_2622_);
v_res_2624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2624_, 0, _res.v0);
}
lean_dec(v_a_2622_);
lean_dec_ref(v_a_2621_);
lean_dec(v_a_2620_);
lean_dec_ref(v_a_2619_);
return v_res_2624_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(lean_object* v_as_2625_, size_t v_sz_2626_, size_t v_i_2627_, lean_object* v_b_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_){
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
lean_object* v_a_2636_; lean_object* v_h_2637_; lean_object* v_fst_2638_; lean_object* v_snd_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; uint8_t v___x_2642_; lean_object* v___y_2643_; uint8_t v___y_2644_; 
v_a_2636_ = lean_array_uget_borrowed(v_as_2625_, v_i_2627_);
v_h_2637_ = lean_ctor_get(v_a_2636_, 2);
v_fst_2638_ = lean_ctor_get(v_b_2628_, 0);
lean_inc(v_fst_2638_);
v_snd_2639_ = lean_ctor_get(v_b_2628_, 1);
lean_inc(v_snd_2639_);
lean_dec_ref(v_b_2628_);
lean_inc(v_h_2637_);
v___x_2640_ = l_Lean_Meta_FVarSubst_get(v_snd_2639_, v_h_2637_);
v___x_2641_ = l_Lean_Expr_fvarId_x21(v___x_2640_);
lean_dec_ref(v___x_2640_);
v___x_2642_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_substCore(v_fst_2638_, v___x_2641_, v___x_2642_, v_snd_2639_, v___x_2634_, v___x_2642_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_);
v___y_2643_ = _res.v0;
v___y_2644_ = _res.v1;
}
if (v___y_2644_ == 0)
{
lean_object* v_fst_2645_; lean_object* v_snd_2646_; lean_object* v___x_2648_; uint8_t v_isShared_2649_; uint8_t v_isSharedCheck_2657_; 
v_fst_2645_ = lean_ctor_get(v___y_2643_, 0);
v_snd_2646_ = lean_ctor_get(v___y_2643_, 1);
v_isSharedCheck_2657_ = !lean_is_exclusive(v___y_2643_);
if (v_isSharedCheck_2657_ == 0)
{
v___x_2648_ = v___y_2643_;
v_isShared_2649_ = v_isSharedCheck_2657_;
goto v_resetjp_2647_;
}
else
{
lean_inc(v_snd_2646_);
lean_inc(v_fst_2645_);
lean_dec(v___y_2643_);
v___x_2648_ = lean_box(0);
v_isShared_2649_ = v_isSharedCheck_2657_;
goto v_resetjp_2647_;
}
v_resetjp_2647_:
{
lean_object* v___x_2651_; 
if (v_isShared_2649_ == 0)
{
lean_ctor_set(v___x_2648_, 1, v_fst_2645_);
lean_ctor_set(v___x_2648_, 0, v_snd_2646_);
v___x_2651_ = v___x_2648_;
goto v_reusejp_2650_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v_snd_2646_);
lean_ctor_set(v_reuseFailAlloc_2656_, 1, v_fst_2645_);
v___x_2651_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2650_;
}
v_reusejp_2650_:
{
size_t v___x_2652_; size_t v___x_2653_; 
v___x_2652_ = ((size_t)1ULL);
v___x_2653_ = lean_usize_add(v_i_2627_, v___x_2652_);
v_i_2627_ = v___x_2653_;
v_b_2628_ = v___x_2651_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2658_; 
v_tag_2658_ = 1;
struct lean_results_1 _res = {v___y_2643_, v_tag_2658_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0___boxed(lean_object* v_as_2659_, lean_object* v_sz_2660_, lean_object* v_i_2661_, lean_object* v_b_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_){
_start:
{
size_t v_sz_boxed_2668_; size_t v_i_boxed_2669_; lean_object* v_res_2670_; 
v_sz_boxed_2668_ = lean_unbox_usize(v_sz_2660_);
lean_dec(v_sz_2660_);
v_i_boxed_2669_ = lean_unbox_usize(v_i_2661_);
lean_dec(v_i_2661_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(v_as_2659_, v_sz_boxed_2668_, v_i_boxed_2669_, v_b_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_);
v_res_2670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2670_, 0, _res.v0);
}
lean_dec(v___y_2666_);
lean_dec_ref(v___y_2665_);
lean_dec(v___y_2664_);
lean_dec_ref(v___y_2663_);
lean_dec_ref(v_as_2659_);
return v_res_2670_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(lean_object* v_mvarId_2671_, lean_object* v_kept_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_, lean_object* v_a_2675_, lean_object* v_a_2676_){
_start:
{
lean_object* v_fvarSubst_2678_; lean_object* v___x_2679_; size_t v_sz_2680_; size_t v___x_2681_; lean_object* v___y_2682_; uint8_t v___y_2683_; 
v_fvarSubst_2678_ = lean_box(0);
v___x_2679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2679_, 0, v_mvarId_2671_);
lean_ctor_set(v___x_2679_, 1, v_fvarSubst_2678_);
v_sz_2680_ = lean_array_size(v_kept_2672_);
v___x_2681_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(v_kept_2672_, v_sz_2680_, v___x_2681_, v___x_2679_, v_a_2673_, v_a_2674_, v_a_2675_, v_a_2676_);
v___y_2682_ = _res.v0;
v___y_2683_ = _res.v1;
}
if (v___y_2683_ == 0)
{
lean_object* v_fst_2684_; uint8_t v_tag_2685_; 
v_fst_2684_ = lean_ctor_get(v___y_2682_, 0);
lean_inc(v_fst_2684_);
lean_dec(v___y_2682_);
v_tag_2685_ = 0;
struct lean_results_1 _res = {v_fst_2684_, v_tag_2685_};
return _res;
}
else
{
uint8_t v_tag_2686_; 
v_tag_2686_ = 1;
struct lean_results_1 _res = {v___y_2682_, v_tag_2686_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept___boxed(lean_object* v_mvarId_2687_, lean_object* v_kept_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_, lean_object* v_a_2692_, lean_object* v_a_2693_){
_start:
{
lean_object* v_res_2694_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(v_mvarId_2687_, v_kept_2688_, v_a_2689_, v_a_2690_, v_a_2691_, v_a_2692_);
v_res_2694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2694_, 0, _res.v0);
}
lean_dec(v_a_2692_);
lean_dec_ref(v_a_2691_);
lean_dec(v_a_2690_);
lean_dec_ref(v_a_2689_);
lean_dec_ref(v_kept_2688_);
return v_res_2694_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(lean_object* v_s_2695_, lean_object* v_keptTrue_2696_, lean_object* v_as_2697_, size_t v_i_2698_, size_t v_stop_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
uint8_t v___x_2705_; 
v___x_2705_ = lean_usize_dec_eq(v_i_2698_, v_stop_2699_);
if (v___x_2705_ == 0)
{
lean_object* v_mvarIdTrue_2706_; uint8_t v___x_2707_; lean_object* v___x_2708_; lean_object* v___y_2709_; uint8_t v___y_2710_; 
v_mvarIdTrue_2706_ = lean_ctor_get(v_s_2695_, 2);
v___x_2707_ = 1;
v___x_2708_ = lean_array_uget_borrowed(v_as_2697_, v_i_2698_);
lean_inc(v___x_2708_);
lean_inc_ref(v_keptTrue_2696_);
lean_inc(v_mvarIdTrue_2706_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(v_mvarIdTrue_2706_, v_keptTrue_2696_, v___x_2708_, v___y_2700_, v___y_2701_, v___y_2702_, v___y_2703_);
v___y_2709_ = _res.v0;
v___y_2710_ = _res.v1;
}
if (v___y_2710_ == 0)
{
uint8_t v___x_2711_; 
v___x_2711_ = lean_unbox(v___y_2709_);
lean_dec(v___y_2709_);
if (v___x_2711_ == 0)
{
size_t v___x_2712_; size_t v___x_2713_; 
v___x_2712_ = ((size_t)1ULL);
v___x_2713_ = lean_usize_add(v_i_2698_, v___x_2712_);
v_i_2698_ = v___x_2713_;
goto _start;
}
else
{
uint8_t v_tag_2716_; lean_object* v___x_2717_; 
lean_dec_ref(v_keptTrue_2696_);
lean_dec_ref(v_s_2695_);
v_tag_2716_ = 0;
v___x_2717_ = lean_box(v___x_2707_);
struct lean_results_1 _res = {v___x_2717_, v_tag_2716_};
return _res;
}
}
else
{
lean_dec_ref(v_keptTrue_2696_);
lean_dec_ref(v_s_2695_);
struct lean_results_1 _res = {v___y_2709_, v___y_2710_};
return _res;
}
}
else
{
uint8_t v___x_2718_; uint8_t v_tag_2719_; lean_object* v___x_2720_; 
lean_dec_ref(v_keptTrue_2696_);
lean_dec_ref(v_s_2695_);
v___x_2718_ = 0;
v_tag_2719_ = 0;
v___x_2720_ = lean_box(v___x_2718_);
struct lean_results_1 _res = {v___x_2720_, v_tag_2719_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg___boxed(lean_object* v_s_2721_, lean_object* v_keptTrue_2722_, lean_object* v_as_2723_, lean_object* v_i_2724_, lean_object* v_stop_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_){
_start:
{
size_t v_i_boxed_2731_; size_t v_stop_boxed_2732_; lean_object* v_res_2733_; 
v_i_boxed_2731_ = lean_unbox_usize(v_i_2724_);
lean_dec(v_i_2724_);
v_stop_boxed_2732_ = lean_unbox_usize(v_stop_2725_);
lean_dec(v_stop_2725_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_2721_, v_keptTrue_2722_, v_as_2723_, v_i_boxed_2731_, v_stop_boxed_2732_, v___y_2726_, v___y_2727_, v___y_2728_, v___y_2729_);
v_res_2733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2733_, 0, _res.v0);
}
lean_dec(v___y_2729_);
lean_dec_ref(v___y_2728_);
lean_dec(v___y_2727_);
lean_dec_ref(v___y_2726_);
lean_dec_ref(v_as_2723_);
return v_res_2733_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(lean_object* v_index_2735_, lean_object* v_mvarId_2736_, lean_object* v_kept_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_){
_start:
{
lean_object* v___x_2744_; lean_object* v___y_2745_; uint8_t v___y_2746_; 
v___x_2744_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___closed__0));
{
struct lean_results_1 _res = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_2736_, v___x_2744_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_);
v___y_2745_ = _res.v0;
v___y_2746_ = _res.v1;
}
if (v___y_2746_ == 0)
{
lean_object* v___y_2747_; uint8_t v___y_2748_; 
lean_inc(v___y_2745_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v___y_2745_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_);
v___y_2747_ = _res.v0;
v___y_2748_ = _res.v1;
}
if (v___y_2748_ == 0)
{
if (lean_obj_tag(v___y_2747_) == 1)
{
lean_object* v_val_2749_; 
lean_dec(v___y_2745_);
v_val_2749_ = lean_ctor_get(v___y_2747_, 0);
lean_inc(v_val_2749_);
lean_dec_ref_known(v___y_2747_, 1);
return l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v_index_2735_, v_val_2749_, v_kept_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_);
}
else
{
uint8_t v___x_2752_; lean_object* v___y_2753_; uint8_t v___y_2754_; 
lean_dec(v___y_2747_);
lean_dec_ref(v_index_2735_);
v___x_2752_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2740_, v_a_2742_);
v___y_2753_ = _res.v0;
v___y_2754_ = _res.v1;
}
if (v___y_2754_ == 0)
{
lean_object* v___y_2755_; uint8_t v___y_2756_; 
lean_inc(v___y_2745_);
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v___y_2745_, v___x_2752_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_);
v___y_2755_ = _res.v0;
v___y_2756_ = _res.v1;
}
if (v___y_2756_ == 0)
{
lean_object* v___x_2757_; uint8_t v_tag_2758_; 
lean_dec(v___y_2755_);
lean_dec(v___y_2753_);
lean_dec(v___y_2745_);
lean_dec_ref(v_kept_2737_);
v___x_2757_ = lean_box(0);
v_tag_2758_ = 0;
struct lean_results_1 _res = {v___x_2757_, v_tag_2758_};
return _res;
}
else
{
uint8_t v___x_2759_; 
v___x_2759_ = l_Lean_Exception_isInterrupt(v___y_2755_);
if (v___x_2759_ == 0)
{
uint8_t v___x_2760_; 
lean_inc(v___y_2755_);
v___x_2760_ = l_Lean_Exception_isRuntime(v___y_2755_);
if (v___x_2760_ == 0)
{
lean_object* v___y_2761_; uint8_t v___y_2762_; 
lean_dec(v___y_2755_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2753_, v_a_2740_, v_a_2742_);
v___y_2761_ = _res.v0;
v___y_2762_ = _res.v1;
}
if (v___y_2762_ == 0)
{
lean_object* v___y_2763_; uint8_t v___y_2764_; 
lean_dec(v___y_2761_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(v___y_2745_, v_kept_2737_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_);
v___y_2763_ = _res.v0;
v___y_2764_ = _res.v1;
}
lean_dec_ref(v_kept_2737_);
if (v___y_2764_ == 0)
{
lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; uint8_t v_tag_2769_; 
v___x_2765_ = lean_st_ref_take(v_a_2738_);
v___x_2766_ = lean_box(0);
v___x_2767_ = lean_array_push(v___x_2765_, v___y_2763_);
v___x_2768_ = lean_st_ref_put(v_a_2738_, v___x_2767_);
v_tag_2769_ = 0;
struct lean_results_1 _res = {v___x_2766_, v_tag_2769_};
return _res;
}
else
{
uint8_t v_tag_2770_; 
v_tag_2770_ = 1;
struct lean_results_1 _res = {v___y_2763_, v_tag_2770_};
return _res;
}
}
else
{
lean_dec(v___y_2745_);
lean_dec_ref(v_kept_2737_);
struct lean_results_1 _res = {v___y_2761_, v___y_2762_};
return _res;
}
}
else
{
lean_dec(v___y_2753_);
lean_dec(v___y_2745_);
lean_dec_ref(v_kept_2737_);
struct lean_results_1 _res = {v___y_2755_, v___y_2756_};
return _res;
}
}
else
{
lean_dec(v___y_2753_);
lean_dec(v___y_2745_);
lean_dec_ref(v_kept_2737_);
struct lean_results_1 _res = {v___y_2755_, v___y_2756_};
return _res;
}
}
}
else
{
uint8_t v_tag_2771_; 
lean_dec(v___y_2745_);
lean_dec_ref(v_kept_2737_);
v_tag_2771_ = 1;
struct lean_results_1 _res = {v___y_2753_, v_tag_2771_};
return _res;
}
}
}
else
{
uint8_t v_tag_2772_; 
lean_dec(v___y_2745_);
lean_dec_ref(v_kept_2737_);
lean_dec_ref(v_index_2735_);
v_tag_2772_ = 1;
struct lean_results_1 _res = {v___y_2747_, v_tag_2772_};
return _res;
}
}
else
{
uint8_t v_tag_2773_; 
lean_dec_ref(v_kept_2737_);
lean_dec_ref(v_index_2735_);
v_tag_2773_ = 1;
struct lean_results_1 _res = {v___y_2745_, v_tag_2773_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(lean_object* v_index_2774_, lean_object* v_s_2775_, lean_object* v_kept_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_){
_start:
{
lean_object* v_test_2783_; lean_object* v_v_2784_; lean_object* v_mvarIdTrue_2785_; lean_object* v_h_2786_; lean_object* v_mvarIdFalse_2787_; lean_object* v___x_2788_; lean_object* v_keptTrue_2789_; lean_object* v_hyps_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; uint8_t v___x_2798_; 
v_test_2783_ = lean_ctor_get(v_s_2775_, 0);
v_v_2784_ = lean_ctor_get(v_s_2775_, 1);
v_mvarIdTrue_2785_ = lean_ctor_get(v_s_2775_, 2);
lean_inc(v_mvarIdTrue_2785_);
v_h_2786_ = lean_ctor_get(v_s_2775_, 3);
v_mvarIdFalse_2787_ = lean_ctor_get(v_s_2775_, 4);
lean_inc(v_mvarIdFalse_2787_);
lean_inc(v_h_2786_);
lean_inc_ref(v_v_2784_);
lean_inc_ref(v_test_2783_);
v___x_2788_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2788_, 0, v_test_2783_);
lean_ctor_set(v___x_2788_, 1, v_v_2784_);
lean_ctor_set(v___x_2788_, 2, v_h_2786_);
lean_inc_ref(v_kept_2776_);
v_keptTrue_2789_ = lean_array_push(v_kept_2776_, v___x_2788_);
lean_inc_ref(v_index_2774_);
v_hyps_2795_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(v_index_2774_, v_keptTrue_2789_, v_test_2783_);
v___x_2796_ = lean_unsigned_to_nat(0u);
v___x_2797_ = lean_array_get_size(v_hyps_2795_);
v___x_2798_ = lean_nat_dec_lt(v___x_2796_, v___x_2797_);
if (v___x_2798_ == 0)
{
lean_dec_ref(v_hyps_2795_);
lean_dec_ref(v_s_2775_);
goto v___jp_2790_;
}
else
{
if (v___x_2798_ == 0)
{
lean_dec_ref(v_hyps_2795_);
lean_dec_ref(v_s_2775_);
goto v___jp_2790_;
}
else
{
size_t v___x_2799_; size_t v___x_2800_; lean_object* v___y_2801_; uint8_t v___y_2802_; 
v___x_2799_ = ((size_t)0ULL);
v___x_2800_ = lean_usize_of_nat(v___x_2797_);
lean_inc_ref(v_keptTrue_2789_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_2775_, v_keptTrue_2789_, v_hyps_2795_, v___x_2799_, v___x_2800_, v_a_2778_, v_a_2779_, v_a_2780_, v_a_2781_);
v___y_2801_ = _res.v0;
v___y_2802_ = _res.v1;
}
lean_dec_ref(v_hyps_2795_);
if (v___y_2802_ == 0)
{
uint8_t v___x_2803_; 
v___x_2803_ = lean_unbox(v___y_2801_);
lean_dec(v___y_2801_);
if (v___x_2803_ == 0)
{
goto v___jp_2790_;
}
else
{
lean_dec_ref(v_keptTrue_2789_);
lean_dec(v_mvarIdTrue_2785_);
return l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_2774_, v_mvarIdFalse_2787_, v_kept_2776_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_, v_a_2781_);
}
}
else
{
uint8_t v_tag_2806_; 
lean_dec_ref(v_keptTrue_2789_);
lean_dec(v_mvarIdFalse_2787_);
lean_dec(v_mvarIdTrue_2785_);
lean_dec_ref(v_kept_2776_);
lean_dec_ref(v_index_2774_);
v_tag_2806_ = 1;
struct lean_results_1 _res = {v___y_2801_, v_tag_2806_};
return _res;
}
}
}
v___jp_2790_:
{
lean_object* v___y_2791_; uint8_t v___y_2792_; 
lean_inc_ref(v_index_2774_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_2774_, v_mvarIdTrue_2785_, v_keptTrue_2789_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_, v_a_2781_);
v___y_2791_ = _res.v0;
v___y_2792_ = _res.v1;
}
if (v___y_2792_ == 0)
{
lean_dec(v___y_2791_);
return l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_2774_, v_mvarIdFalse_2787_, v_kept_2776_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_, v_a_2781_);
}
else
{
lean_dec(v_mvarIdFalse_2787_);
lean_dec_ref(v_kept_2776_);
lean_dec_ref(v_index_2774_);
struct lean_results_1 _res = {v___y_2791_, v___y_2792_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit___boxed(lean_object* v_index_2807_, lean_object* v_s_2808_, lean_object* v_kept_2809_, lean_object* v_a_2810_, lean_object* v_a_2811_, lean_object* v_a_2812_, lean_object* v_a_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_){
_start:
{
lean_object* v_res_2816_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v_index_2807_, v_s_2808_, v_kept_2809_, v_a_2810_, v_a_2811_, v_a_2812_, v_a_2813_, v_a_2814_);
v_res_2816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2816_, 0, _res.v0);
}
lean_dec(v_a_2814_);
lean_dec_ref(v_a_2813_);
lean_dec(v_a_2812_);
lean_dec_ref(v_a_2811_);
lean_dec(v_a_2810_);
return v_res_2816_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___boxed(lean_object* v_index_2817_, lean_object* v_mvarId_2818_, lean_object* v_kept_2819_, lean_object* v_a_2820_, lean_object* v_a_2821_, lean_object* v_a_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_){
_start:
{
lean_object* v_res_2826_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_2817_, v_mvarId_2818_, v_kept_2819_, v_a_2820_, v_a_2821_, v_a_2822_, v_a_2823_, v_a_2824_);
v_res_2826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2826_, 0, _res.v0);
}
lean_dec(v_a_2824_);
lean_dec_ref(v_a_2823_);
lean_dec(v_a_2822_);
lean_dec_ref(v_a_2821_);
lean_dec(v_a_2820_);
return v_res_2826_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1(lean_object* v_s_2827_, lean_object* v_keptTrue_2828_, lean_object* v_as_2829_, size_t v_i_2830_, size_t v_stop_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_2827_, v_keptTrue_2828_, v_as_2829_, v_i_2830_, v_stop_2831_, v___y_2833_, v___y_2834_, v___y_2835_, v___y_2836_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___boxed(lean_object* v_s_2840_, lean_object* v_keptTrue_2841_, lean_object* v_as_2842_, lean_object* v_i_2843_, lean_object* v_stop_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_){
_start:
{
size_t v_i_boxed_2851_; size_t v_stop_boxed_2852_; lean_object* v_res_2853_; 
v_i_boxed_2851_ = lean_unbox_usize(v_i_2843_);
lean_dec(v_i_2843_);
v_stop_boxed_2852_ = lean_unbox_usize(v_stop_2844_);
lean_dec(v_stop_2844_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1(v_s_2840_, v_keptTrue_2841_, v_as_2842_, v_i_boxed_2851_, v_stop_boxed_2852_, v___y_2845_, v___y_2846_, v___y_2847_, v___y_2848_, v___y_2849_);
v_res_2853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2853_, 0, _res.v0);
}
lean_dec(v___y_2849_);
lean_dec_ref(v___y_2848_);
lean_dec(v___y_2847_);
lean_dec_ref(v___y_2846_);
lean_dec(v___y_2845_);
lean_dec_ref(v_as_2842_);
return v_res_2853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(lean_object* v_msgData_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_){
_start:
{
lean_object* v___x_2860_; lean_object* v_env_2861_; uint8_t v___x_2862_; lean_object* v_env_2863_; lean_object* v___x_2864_; lean_object* v_toCold_2865_; lean_object* v_mctx_2866_; lean_object* v_lctx_2867_; lean_object* v_options_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; uint8_t v_tag_2871_; 
v___x_2860_ = lean_st_ref_get(v___y_2858_);
v_env_2861_ = lean_ctor_get(v___x_2860_, 0);
lean_inc_ref(v_env_2861_);
lean_dec(v___x_2860_);
v___x_2862_ = 0;
v_env_2863_ = l_Lean_Environment_setRecordingDeps(v_env_2861_, v___x_2862_);
v___x_2864_ = lean_st_ref_get(v___y_2856_);
v_toCold_2865_ = lean_ctor_get(v___y_2857_, 0);
v_mctx_2866_ = lean_ctor_get(v___x_2864_, 0);
lean_inc_ref(v_mctx_2866_);
lean_dec(v___x_2864_);
v_lctx_2867_ = lean_ctor_get(v___y_2855_, 2);
v_options_2868_ = lean_ctor_get(v_toCold_2865_, 2);
lean_inc_ref(v_options_2868_);
lean_inc_ref(v_lctx_2867_);
v___x_2869_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2869_, 0, v_env_2863_);
lean_ctor_set(v___x_2869_, 1, v_mctx_2866_);
lean_ctor_set(v___x_2869_, 2, v_lctx_2867_);
lean_ctor_set(v___x_2869_, 3, v_options_2868_);
v___x_2870_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2870_, 0, v___x_2869_);
lean_ctor_set(v___x_2870_, 1, v_msgData_2854_);
v_tag_2871_ = 0;
struct lean_results_1 _res = {v___x_2870_, v_tag_2871_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0___boxed(lean_object* v_msgData_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_){
_start:
{
lean_object* v_res_2878_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(v_msgData_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_);
v_res_2878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2878_, 0, _res.v0);
}
lean_dec(v___y_2876_);
lean_dec_ref(v___y_2875_);
lean_dec(v___y_2874_);
lean_dec_ref(v___y_2873_);
return v_res_2878_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(lean_object* v_msg_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_){
_start:
{
lean_object* v_ref_2885_; lean_object* v___y_2886_; uint8_t v___y_2887_; lean_object* v___x_2888_; uint8_t v_tag_2889_; 
v_ref_2885_ = lean_ctor_get(v___y_2882_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(v_msg_2879_, v___y_2880_, v___y_2881_, v___y_2882_, v___y_2883_);
v___y_2886_ = _res.v0;
v___y_2887_ = _res.v1;
}
lean_inc(v_ref_2885_);
v___x_2888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2888_, 0, v_ref_2885_);
lean_ctor_set(v___x_2888_, 1, v___y_2886_);
v_tag_2889_ = 1;
struct lean_results_1 _res = {v___x_2888_, v_tag_2889_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg___boxed(lean_object* v_msg_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_){
_start:
{
lean_object* v_res_2896_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v_msg_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_);
v_res_2896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2896_, 0, _res.v0);
}
lean_dec(v___y_2894_);
lean_dec_ref(v___y_2893_);
lean_dec(v___y_2892_);
lean_dec_ref(v___y_2891_);
return v_res_2896_;
}
}
static lean_object* _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2898_; lean_object* v___x_2899_; 
v___x_2898_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__0));
v___x_2899_ = l_Lean_stringToMessageData(v___x_2898_);
return v___x_2899_;
}
}
static lean_object* _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4(void){
_start:
{
lean_object* v___x_2903_; lean_object* v___x_2904_; 
v___x_2903_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__3));
v___x_2904_ = l_Lean_stringToMessageData(v___x_2903_);
return v___x_2904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_splitDiteTree___lam__0(lean_object* v_mvarId_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_){
_start:
{
lean_object* v___y_2911_; uint8_t v___y_2912_; 
lean_inc(v_mvarId_2905_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_);
v___y_2911_ = _res.v0;
v___y_2912_ = _res.v1;
}
if (v___y_2912_ == 0)
{
lean_object* v___x_2913_; lean_object* v___x_2914_; uint8_t v___x_2915_; 
v___x_2913_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_2914_ = lean_unsigned_to_nat(3u);
v___x_2915_ = l_Lean_Expr_isAppOfArity(v___y_2911_, v___x_2913_, v___x_2914_);
if (v___x_2915_ == 0)
{
lean_object* v___x_2916_; 
lean_dec(v___y_2911_);
lean_dec(v_mvarId_2905_);
v___x_2916_ = lean_obj_once(&l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1, &l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1_once, _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v___x_2916_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_);
}
else
{
lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___y_2921_; uint8_t v___y_2922_; 
v___x_2919_ = l_Lean_Expr_appFn_x21(v___y_2911_);
lean_dec(v___y_2911_);
v___x_2920_ = l_Lean_Expr_appArg_x21(v___x_2919_);
lean_dec_ref(v___x_2919_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v_mvarId_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_);
v___y_2921_ = _res.v0;
v___y_2922_ = _res.v1;
}
if (v___y_2922_ == 0)
{
if (lean_obj_tag(v___y_2921_) == 1)
{
lean_object* v_val_2923_; lean_object* v___y_2924_; uint8_t v___y_2925_; 
v_val_2923_ = lean_ctor_get(v___y_2921_, 0);
lean_inc(v_val_2923_);
lean_dec_ref_known(v___y_2921_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(v___x_2920_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_);
v___y_2924_ = _res.v0;
v___y_2925_ = _res.v1;
}
if (v___y_2925_ == 0)
{
lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___y_2928_; uint8_t v___y_2929_; 
v___x_2926_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__2));
v___x_2927_ = lean_st_mk_ref(v___x_2926_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v___y_2924_, v_val_2923_, v___x_2926_, v___x_2927_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_);
v___y_2928_ = _res.v0;
v___y_2929_ = _res.v1;
}
if (v___y_2929_ == 0)
{
lean_object* v___x_2930_; uint8_t v_tag_2931_; 
lean_dec(v___y_2928_);
v___x_2930_ = lean_st_ref_get(v___x_2927_);
lean_dec(v___x_2927_);
v_tag_2931_ = 0;
struct lean_results_1 _res = {v___x_2930_, v_tag_2931_};
return _res;
}
else
{
uint8_t v_tag_2932_; 
lean_dec(v___x_2927_);
v_tag_2932_ = 1;
struct lean_results_1 _res = {v___y_2928_, v_tag_2932_};
return _res;
}
}
else
{
uint8_t v_tag_2933_; 
lean_dec(v_val_2923_);
v_tag_2933_ = 1;
struct lean_results_1 _res = {v___y_2924_, v_tag_2933_};
return _res;
}
}
else
{
lean_object* v___x_2934_; 
lean_dec(v___y_2921_);
lean_dec_ref(v___x_2920_);
v___x_2934_ = lean_obj_once(&l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4, &l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4_once, _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4);
return l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v___x_2934_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_);
}
}
else
{
uint8_t v_tag_2937_; 
lean_dec_ref(v___x_2920_);
v_tag_2937_ = 1;
struct lean_results_1 _res = {v___y_2921_, v_tag_2937_};
return _res;
}
}
}
else
{
uint8_t v_tag_2938_; 
lean_dec(v_mvarId_2905_);
v_tag_2938_ = 1;
struct lean_results_1 _res = {v___y_2911_, v_tag_2938_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0___boxed(lean_object* v_mvarId_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_){
_start:
{
lean_object* v_res_2945_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_splitDiteTree___lam__0(v_mvarId_2939_, v___y_2940_, v___y_2941_, v___y_2942_, v___y_2943_);
v_res_2945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2945_, 0, _res.v0);
}
lean_dec(v___y_2943_);
lean_dec_ref(v___y_2942_);
lean_dec(v___y_2941_);
lean_dec_ref(v___y_2940_);
return v_res_2945_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_splitDiteTree(lean_object* v_mvarId_2946_, lean_object* v_a_2947_, lean_object* v_a_2948_, lean_object* v_a_2949_, lean_object* v_a_2950_){
_start:
{
lean_object* v___f_2952_; 
lean_inc(v_mvarId_2946_);
v___f_2952_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_splitDiteTree___lam__0___boxed), 6, 1);
lean_closure_set(v___f_2952_, 0, v_mvarId_2946_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2946_, v___f_2952_, v_a_2947_, v_a_2948_, v_a_2949_, v_a_2950_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___boxed(lean_object* v_mvarId_2955_, lean_object* v_a_2956_, lean_object* v_a_2957_, lean_object* v_a_2958_, lean_object* v_a_2959_, lean_object* v_a_2960_){
_start:
{
lean_object* v_res_2961_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_splitDiteTree(v_mvarId_2955_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_);
v_res_2961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2961_, 0, _res.v0);
}
lean_dec(v_a_2959_);
lean_dec_ref(v_a_2958_);
lean_dec(v_a_2957_);
lean_dec_ref(v_a_2956_);
return v_res_2961_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0(lean_object* v_00_u03b1_2962_, lean_object* v_msg_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v_msg_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___boxed(lean_object* v_00_u03b1_2971_, lean_object* v_msg_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_){
_start:
{
lean_object* v_res_2978_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0(v_00_u03b1_2971_, v_msg_2972_, v___y_2973_, v___y_2974_, v___y_2975_, v___y_2976_);
v_res_2978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2978_, 0, _res.v0);
}
lean_dec(v___y_2976_);
lean_dec_ref(v___y_2975_);
lean_dec(v___y_2974_);
lean_dec_ref(v___y_2973_);
return v_res_2978_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Contradiction(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_Value(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_ForEachExpr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Match_DiteTree(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Contradiction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Match_DiteTree_instInhabitedNode_default = _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default();
lean_mark_persistent(l_Lean_Meta_Match_DiteTree_instInhabitedNode_default);
l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_instInhabitedNode = _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_instInhabitedNode();
lean_mark_persistent(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_instInhabitedNode);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Match_DiteTree(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Contradiction(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_Value(uint8_t builtin);
lean_object* initialize_Lean_Util_ForEachExpr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Match_DiteTree(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Contradiction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_DiteTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Match_DiteTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Match_DiteTree(builtin);
}
#ifdef __cplusplus
}
#endif
