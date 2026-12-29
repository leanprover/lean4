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
lean_object* l_Lean_Meta_normMatchValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Meta_normLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_substCore(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_modifyTargetEqLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVar(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
uint8_t l_Lean_Expr_containsFVar(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqNDRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFalseElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Float"};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 69, 114, 85, 163, 177, 220, 67)}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Float32"};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 232, 182, 48, 64, 193, 160, 231)}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__3 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_whnfCore___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0(lean_object* v_x_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = l_Lean_FVarId_getType___redArg(v_x_10_, v___y_11_, v___y_13_, v___y_14_);
if (lean_ptr_tag(v___x_16_) == 0)
{
lean_object* v_a_17_; lean_object* v___x_18_; 
v_a_17_ = lean_ctor_get(v___x_16_, 0);
lean_inc(v_a_17_);
lean_dec_ref_known(v___x_16_, 1);
v___x_18_ = lean_whnf(v_a_17_, v___y_11_, v___y_12_, v___y_13_, v___y_14_);
return v___x_18_;
}
else
{
return v___x_16_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0___boxed(lean_object* v_x_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0(v_x_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(lean_object* v_x_32_, lean_object* v_v_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v___y_59_; lean_object* v___x_91_; uint8_t v_transparency_92_; uint8_t v___x_93_; uint8_t v___x_94_; 
v___x_91_ = l_Lean_Meta_Context_config(v_a_34_);
v_transparency_92_ = lean_ctor_get_uint8(v___x_91_, 9);
lean_dec_ref(v___x_91_);
v___x_93_ = 5;
v___x_94_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_92_, v___x_93_);
if (v___x_94_ == 0)
{
lean_object* v_keyedConfig_95_; uint8_t v_trackZetaDelta_96_; lean_object* v_zetaDeltaSet_97_; lean_object* v_lctx_98_; lean_object* v_localInstances_99_; lean_object* v_defEqCtx_x3f_100_; lean_object* v_synthPendingDepth_101_; lean_object* v_customCanUnfoldPredicate_x3f_102_; uint8_t v_univApprox_103_; uint8_t v_inTypeClassResolution_104_; uint8_t v_cacheInferType_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v_keyedConfig_95_ = lean_ctor_get(v_a_34_, 0);
v_trackZetaDelta_96_ = lean_ctor_get_uint8(v_a_34_, sizeof(void*)*7);
v_zetaDeltaSet_97_ = lean_ctor_get(v_a_34_, 1);
v_lctx_98_ = lean_ctor_get(v_a_34_, 2);
v_localInstances_99_ = lean_ctor_get(v_a_34_, 3);
v_defEqCtx_x3f_100_ = lean_ctor_get(v_a_34_, 4);
v_synthPendingDepth_101_ = lean_ctor_get(v_a_34_, 5);
v_customCanUnfoldPredicate_x3f_102_ = lean_ctor_get(v_a_34_, 6);
v_univApprox_103_ = lean_ctor_get_uint8(v_a_34_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_104_ = lean_ctor_get_uint8(v_a_34_, sizeof(void*)*7 + 2);
v_cacheInferType_105_ = lean_ctor_get_uint8(v_a_34_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_95_);
v___x_106_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_93_, v_keyedConfig_95_);
lean_inc(v_customCanUnfoldPredicate_x3f_102_);
lean_inc(v_synthPendingDepth_101_);
lean_inc(v_defEqCtx_x3f_100_);
lean_inc_ref(v_localInstances_99_);
lean_inc_ref(v_lctx_98_);
lean_inc(v_zetaDeltaSet_97_);
v___x_107_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_107_, 0, v___x_106_);
lean_ctor_set(v___x_107_, 1, v_zetaDeltaSet_97_);
lean_ctor_set(v___x_107_, 2, v_lctx_98_);
lean_ctor_set(v___x_107_, 3, v_localInstances_99_);
lean_ctor_set(v___x_107_, 4, v_defEqCtx_x3f_100_);
lean_ctor_set(v___x_107_, 5, v_synthPendingDepth_101_);
lean_ctor_set(v___x_107_, 6, v_customCanUnfoldPredicate_x3f_102_);
lean_ctor_set_uint8(v___x_107_, sizeof(void*)*7, v_trackZetaDelta_96_);
lean_ctor_set_uint8(v___x_107_, sizeof(void*)*7 + 1, v_univApprox_103_);
lean_ctor_set_uint8(v___x_107_, sizeof(void*)*7 + 2, v_inTypeClassResolution_104_);
lean_ctor_set_uint8(v___x_107_, sizeof(void*)*7 + 3, v_cacheInferType_105_);
lean_inc(v_x_32_);
v___x_108_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0(v_x_32_, v___x_107_, v_a_35_, v_a_36_, v_a_37_);
lean_dec_ref_known(v___x_107_, 7);
v___y_59_ = v___x_108_;
goto v___jp_58_;
}
else
{
lean_object* v___x_109_; 
lean_inc(v_x_32_);
v___x_109_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___lam__0(v_x_32_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
v___y_59_ = v___x_109_;
goto v___jp_58_;
}
v___jp_39_:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lean_Meta_normMatchValue(v_v_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
if (lean_ptr_tag(v___x_40_) == 0)
{
lean_object* v_a_41_; lean_object* v___x_43_; uint8_t v_isShared_44_; uint8_t v_isSharedCheck_49_; 
v_a_41_ = lean_ctor_get(v___x_40_, 0);
v_isSharedCheck_49_ = !lean_is_exclusive(v___x_40_);
if (v_isSharedCheck_49_ == 0)
{
v___x_43_ = v___x_40_;
v_isShared_44_ = v_isSharedCheck_49_;
goto v_resetjp_42_;
}
else
{
lean_inc(v_a_41_);
lean_dec(v___x_40_);
v___x_43_ = lean_box(0);
v_isShared_44_ = v_isSharedCheck_49_;
goto v_resetjp_42_;
}
v_resetjp_42_:
{
lean_object* v___x_45_; lean_object* v___x_47_; 
v___x_45_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_45_, 0, v_x_32_);
lean_ctor_set(v___x_45_, 1, v_a_41_);
if (v_isShared_44_ == 0)
{
lean_ctor_set(v___x_43_, 0, v___x_45_);
v___x_47_ = v___x_43_;
goto v_reusejp_46_;
}
else
{
lean_object* v_reuseFailAlloc_48_; 
v_reuseFailAlloc_48_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_48_, 0, v___x_45_);
v___x_47_ = v_reuseFailAlloc_48_;
goto v_reusejp_46_;
}
v_reusejp_46_:
{
return v___x_47_;
}
}
}
else
{
lean_object* v_a_50_; lean_object* v___x_52_; uint8_t v_isShared_53_; uint8_t v_isSharedCheck_57_; 
lean_dec(v_x_32_);
v_a_50_ = lean_ctor_get(v___x_40_, 0);
v_isSharedCheck_57_ = !lean_is_exclusive(v___x_40_);
if (v_isSharedCheck_57_ == 0)
{
v___x_52_ = v___x_40_;
v_isShared_53_ = v_isSharedCheck_57_;
goto v_resetjp_51_;
}
else
{
lean_inc(v_a_50_);
lean_dec(v___x_40_);
v___x_52_ = lean_box(0);
v_isShared_53_ = v_isSharedCheck_57_;
goto v_resetjp_51_;
}
v_resetjp_51_:
{
lean_object* v___x_55_; 
if (v_isShared_53_ == 0)
{
v___x_55_ = v___x_52_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_56_; 
v_reuseFailAlloc_56_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_56_, 0, v_a_50_);
v___x_55_ = v_reuseFailAlloc_56_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
return v___x_55_;
}
}
}
}
v___jp_58_:
{
if (lean_ptr_tag(v___y_59_) == 0)
{
lean_object* v_a_60_; lean_object* v___x_61_; uint8_t v___x_62_; 
v_a_60_ = lean_ctor_get(v___y_59_, 0);
lean_inc(v_a_60_);
lean_dec_ref_known(v___y_59_, 1);
v___x_61_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__1));
v___x_62_ = l_Lean_Expr_isConstOf(v_a_60_, v___x_61_);
if (v___x_62_ == 0)
{
lean_object* v___x_63_; uint8_t v___x_64_; 
v___x_63_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___closed__3));
v___x_64_ = l_Lean_Expr_isConstOf(v_a_60_, v___x_63_);
lean_dec(v_a_60_);
if (v___x_64_ == 0)
{
lean_object* v___x_65_; 
v___x_65_ = l_Lean_Meta_normLitValue(v_v_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
if (lean_ptr_tag(v___x_65_) == 0)
{
lean_object* v_a_66_; lean_object* v___x_68_; uint8_t v_isShared_69_; uint8_t v_isSharedCheck_74_; 
v_a_66_ = lean_ctor_get(v___x_65_, 0);
v_isSharedCheck_74_ = !lean_is_exclusive(v___x_65_);
if (v_isSharedCheck_74_ == 0)
{
v___x_68_ = v___x_65_;
v_isShared_69_ = v_isSharedCheck_74_;
goto v_resetjp_67_;
}
else
{
lean_inc(v_a_66_);
lean_dec(v___x_65_);
v___x_68_ = lean_box(0);
v_isShared_69_ = v_isSharedCheck_74_;
goto v_resetjp_67_;
}
v_resetjp_67_:
{
lean_object* v___x_70_; lean_object* v___x_72_; 
v___x_70_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_70_, 0, v_x_32_);
lean_ctor_set(v___x_70_, 1, v_a_66_);
if (v_isShared_69_ == 0)
{
lean_ctor_set(v___x_68_, 0, v___x_70_);
v___x_72_ = v___x_68_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v___x_70_);
v___x_72_ = v_reuseFailAlloc_73_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
return v___x_72_;
}
}
}
else
{
lean_object* v_a_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_82_; 
lean_dec(v_x_32_);
v_a_75_ = lean_ctor_get(v___x_65_, 0);
v_isSharedCheck_82_ = !lean_is_exclusive(v___x_65_);
if (v_isSharedCheck_82_ == 0)
{
v___x_77_ = v___x_65_;
v_isShared_78_ = v_isSharedCheck_82_;
goto v_resetjp_76_;
}
else
{
lean_inc(v_a_75_);
lean_dec(v___x_65_);
v___x_77_ = lean_box(0);
v_isShared_78_ = v_isSharedCheck_82_;
goto v_resetjp_76_;
}
v_resetjp_76_:
{
lean_object* v___x_80_; 
if (v_isShared_78_ == 0)
{
v___x_80_ = v___x_77_;
goto v_reusejp_79_;
}
else
{
lean_object* v_reuseFailAlloc_81_; 
v_reuseFailAlloc_81_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_81_, 0, v_a_75_);
v___x_80_ = v_reuseFailAlloc_81_;
goto v_reusejp_79_;
}
v_reusejp_79_:
{
return v___x_80_;
}
}
}
}
else
{
goto v___jp_39_;
}
}
else
{
lean_dec(v_a_60_);
goto v___jp_39_;
}
}
else
{
lean_object* v_a_83_; lean_object* v___x_85_; uint8_t v_isShared_86_; uint8_t v_isSharedCheck_90_; 
lean_dec_ref(v_v_33_);
lean_dec(v_x_32_);
v_a_83_ = lean_ctor_get(v___y_59_, 0);
v_isSharedCheck_90_ = !lean_is_exclusive(v___y_59_);
if (v_isSharedCheck_90_ == 0)
{
v___x_85_ = v___y_59_;
v_isShared_86_ = v_isSharedCheck_90_;
goto v_resetjp_84_;
}
else
{
lean_inc(v_a_83_);
lean_dec(v___y_59_);
v___x_85_ = lean_box(0);
v_isShared_86_ = v_isSharedCheck_90_;
goto v_resetjp_84_;
}
v_resetjp_84_:
{
lean_object* v___x_88_; 
if (v_isShared_86_ == 0)
{
v___x_88_ = v___x_85_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v_a_83_);
v___x_88_ = v_reuseFailAlloc_89_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
return v___x_88_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest___boxed(lean_object* v_x_110_, lean_object* v_v_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_){
_start:
{
lean_object* v_res_117_; 
v_res_117_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(v_x_110_, v_v_111_, v_a_112_, v_a_113_, v_a_114_, v_a_115_);
lean_dec(v_a_115_);
lean_dec_ref(v_a_114_);
lean_dec(v_a_113_);
lean_dec_ref(v_a_112_);
return v_res_117_;
}
}
static lean_object* _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__1(void){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_120_ = lean_box(0);
v___x_121_ = lean_unsigned_to_nat(16u);
v___x_122_ = lean_mk_array(v___x_121_, v___x_120_);
return v___x_122_;
}
}
static lean_object* _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__2(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_123_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__1, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__1_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__1);
v___x_124_ = lean_unsigned_to_nat(0u);
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v___x_123_);
return v___x_125_;
}
}
static lean_object* _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3(void){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_126_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__2, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__2_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__2);
v___x_127_ = ((lean_object*)(l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__0));
v___x_128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_128_, 0, v___x_127_);
lean_ctor_set(v___x_128_, 1, v___x_126_);
return v___x_128_;
}
}
static lean_object* _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default(void){
_start:
{
lean_object* v___x_129_; 
v___x_129_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3);
return v___x_129_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_instInhabitedNode(void){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
return v___x_130_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(lean_object* v_a_131_, lean_object* v_x_132_){
_start:
{
if (!lean_is_scalar(v_x_132_))
{
lean_object* v_key_134_; lean_object* v_tail_135_; uint8_t v___x_136_; 
v_key_134_ = lean_ctor_get(v_x_132_, 0);
v_tail_135_ = lean_ctor_get(v_x_132_, 2);
v___x_136_ = l_Lean_instBEqFVarId_beq(v_key_134_, v_a_131_);
if (v___x_136_ == 0)
{
v_x_132_ = v_tail_135_;
goto _start;
}
else
{
return v___x_136_;
}
}
else
{
uint8_t v___x_133_; 
v___x_133_ = 0;
return v___x_133_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg___boxed(lean_object* v_a_138_, lean_object* v_x_139_){
_start:
{
uint8_t v_res_140_; lean_object* v_r_141_; 
v_res_140_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(v_a_138_, v_x_139_);
lean_dec(v_x_139_);
lean_dec(v_a_138_);
v_r_141_ = lean_box(v_res_140_);
return v_r_141_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(lean_object* v_m_142_, lean_object* v_a_143_){
_start:
{
lean_object* v_buckets_144_; lean_object* v___x_145_; uint64_t v___x_146_; uint64_t v___x_147_; uint64_t v___x_148_; uint64_t v_fold_149_; uint64_t v___x_150_; uint64_t v___x_151_; uint64_t v___x_152_; size_t v___x_153_; size_t v___x_154_; size_t v___x_155_; size_t v___x_156_; size_t v___x_157_; lean_object* v___x_158_; uint8_t v___x_159_; 
v_buckets_144_ = lean_ctor_get(v_m_142_, 1);
v___x_145_ = lean_array_get_size(v_buckets_144_);
v___x_146_ = l_Lean_instHashableFVarId_hash(v_a_143_);
v___x_147_ = 32ULL;
v___x_148_ = lean_uint64_shift_right(v___x_146_, v___x_147_);
v_fold_149_ = lean_uint64_xor(v___x_146_, v___x_148_);
v___x_150_ = 16ULL;
v___x_151_ = lean_uint64_shift_right(v_fold_149_, v___x_150_);
v___x_152_ = lean_uint64_xor(v_fold_149_, v___x_151_);
v___x_153_ = lean_uint64_to_usize(v___x_152_);
v___x_154_ = lean_usize_of_nat(v___x_145_);
v___x_155_ = ((size_t)1ULL);
v___x_156_ = lean_usize_sub(v___x_154_, v___x_155_);
v___x_157_ = lean_usize_land(v___x_153_, v___x_156_);
v___x_158_ = lean_array_uget_borrowed(v_buckets_144_, v___x_157_);
v___x_159_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(v_a_143_, v___x_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg___boxed(lean_object* v_m_160_, lean_object* v_a_161_){
_start:
{
uint8_t v_res_162_; lean_object* v_r_163_; 
v_res_162_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_m_160_, v_a_161_);
lean_dec(v_a_161_);
lean_dec_ref(v_m_160_);
v_r_163_ = lean_box(v_res_162_);
return v_r_163_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3___redArg(lean_object* v_a_164_, lean_object* v_b_165_, lean_object* v_x_166_){
_start:
{
if (!lean_is_scalar(v_x_166_))
{
lean_object* v_key_167_; lean_object* v_value_168_; lean_object* v_tail_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_181_; 
v_key_167_ = lean_ctor_get(v_x_166_, 0);
v_value_168_ = lean_ctor_get(v_x_166_, 1);
v_tail_169_ = lean_ctor_get(v_x_166_, 2);
v_isSharedCheck_181_ = !lean_is_exclusive(v_x_166_);
if (v_isSharedCheck_181_ == 0)
{
v___x_171_ = v_x_166_;
v_isShared_172_ = v_isSharedCheck_181_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_tail_169_);
lean_inc(v_value_168_);
lean_inc(v_key_167_);
lean_dec(v_x_166_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_181_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
uint8_t v___x_173_; 
v___x_173_ = l_Lean_instBEqFVarId_beq(v_key_167_, v_a_164_);
if (v___x_173_ == 0)
{
lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_174_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3___redArg(v_a_164_, v_b_165_, v_tail_169_);
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 2, v___x_174_);
v___x_176_ = v___x_171_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v_key_167_);
lean_ctor_set(v_reuseFailAlloc_177_, 1, v_value_168_);
lean_ctor_set(v_reuseFailAlloc_177_, 2, v___x_174_);
v___x_176_ = v_reuseFailAlloc_177_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
return v___x_176_;
}
}
else
{
lean_object* v___x_179_; 
lean_dec(v_value_168_);
lean_dec(v_key_167_);
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 1, v_b_165_);
lean_ctor_set(v___x_171_, 0, v_a_164_);
v___x_179_ = v___x_171_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_180_; 
v_reuseFailAlloc_180_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_180_, 0, v_a_164_);
lean_ctor_set(v_reuseFailAlloc_180_, 1, v_b_165_);
lean_ctor_set(v_reuseFailAlloc_180_, 2, v_tail_169_);
v___x_179_ = v_reuseFailAlloc_180_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
return v___x_179_;
}
}
}
}
else
{
lean_dec(v_b_165_);
lean_dec(v_a_164_);
return v_x_166_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_182_, lean_object* v_x_183_){
_start:
{
if (!lean_is_scalar(v_x_183_))
{
lean_object* v_key_184_; lean_object* v_value_185_; lean_object* v_tail_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_209_; 
v_key_184_ = lean_ctor_get(v_x_183_, 0);
v_value_185_ = lean_ctor_get(v_x_183_, 1);
v_tail_186_ = lean_ctor_get(v_x_183_, 2);
v_isSharedCheck_209_ = !lean_is_exclusive(v_x_183_);
if (v_isSharedCheck_209_ == 0)
{
v___x_188_ = v_x_183_;
v_isShared_189_ = v_isSharedCheck_209_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_tail_186_);
lean_inc(v_value_185_);
lean_inc(v_key_184_);
lean_dec(v_x_183_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_209_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v___x_190_; uint64_t v___x_191_; uint64_t v___x_192_; uint64_t v___x_193_; uint64_t v_fold_194_; uint64_t v___x_195_; uint64_t v___x_196_; uint64_t v___x_197_; size_t v___x_198_; size_t v___x_199_; size_t v___x_200_; size_t v___x_201_; size_t v___x_202_; lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_190_ = lean_array_get_size(v_x_182_);
v___x_191_ = l_Lean_instHashableFVarId_hash(v_key_184_);
v___x_192_ = 32ULL;
v___x_193_ = lean_uint64_shift_right(v___x_191_, v___x_192_);
v_fold_194_ = lean_uint64_xor(v___x_191_, v___x_193_);
v___x_195_ = 16ULL;
v___x_196_ = lean_uint64_shift_right(v_fold_194_, v___x_195_);
v___x_197_ = lean_uint64_xor(v_fold_194_, v___x_196_);
v___x_198_ = lean_uint64_to_usize(v___x_197_);
v___x_199_ = lean_usize_of_nat(v___x_190_);
v___x_200_ = ((size_t)1ULL);
v___x_201_ = lean_usize_sub(v___x_199_, v___x_200_);
v___x_202_ = lean_usize_land(v___x_198_, v___x_201_);
v___x_203_ = lean_array_uget_borrowed(v_x_182_, v___x_202_);
lean_inc(v___x_203_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 2, v___x_203_);
v___x_205_ = v___x_188_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v_key_184_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v_value_185_);
lean_ctor_set(v_reuseFailAlloc_208_, 2, v___x_203_);
v___x_205_ = v_reuseFailAlloc_208_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
lean_object* v___x_206_; 
v___x_206_ = lean_array_uset(v_x_182_, v___x_202_, v___x_205_);
v_x_182_ = v___x_206_;
v_x_183_ = v_tail_186_;
goto _start;
}
}
}
else
{
return v_x_182_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3___redArg(lean_object* v_i_210_, lean_object* v_source_211_, lean_object* v_target_212_){
_start:
{
lean_object* v___x_213_; uint8_t v___x_214_; 
v___x_213_ = lean_array_get_size(v_source_211_);
v___x_214_ = lean_nat_dec_lt(v_i_210_, v___x_213_);
if (v___x_214_ == 0)
{
lean_dec_ref(v_source_211_);
lean_dec(v_i_210_);
return v_target_212_;
}
else
{
lean_object* v_xs_215_; lean_object* v_es_216_; lean_object* v___x_217_; lean_object* v_source_218_; lean_object* v_target_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v_xs_215_ = lean_ensure_exclusive_array(v_source_211_);
v_es_216_ = lean_array_fget_borrowed(v_xs_215_, v_i_210_);
v___x_217_ = lean_box(0);
v_source_218_ = lean_array_fset_exclusive_no_dec(v_xs_215_, v_i_210_, v___x_217_);
v_target_219_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4___redArg(v_target_212_, v_es_216_);
v___x_220_ = lean_unsigned_to_nat(1u);
v___x_221_ = lean_nat_add(v_i_210_, v___x_220_);
lean_dec(v_i_210_);
v_i_210_ = v___x_221_;
v_source_211_ = v_source_218_;
v_target_212_ = v_target_219_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2___redArg(lean_object* v_data_223_){
_start:
{
lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v_nbuckets_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_224_ = lean_array_get_size(v_data_223_);
v___x_225_ = lean_unsigned_to_nat(2u);
v_nbuckets_226_ = lean_nat_mul(v___x_224_, v___x_225_);
v___x_227_ = lean_unsigned_to_nat(0u);
v___x_228_ = lean_box(0);
v___x_229_ = lean_mk_array(v_nbuckets_226_, v___x_228_);
v___x_230_ = lean_array_propagate_mark(v_data_223_, v___x_229_);
v___x_231_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3___redArg(v___x_227_, v_data_223_, v___x_230_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1___redArg(lean_object* v_m_232_, lean_object* v_a_233_, lean_object* v_b_234_){
_start:
{
lean_object* v_size_235_; lean_object* v_buckets_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_279_; 
v_size_235_ = lean_ctor_get(v_m_232_, 0);
v_buckets_236_ = lean_ctor_get(v_m_232_, 1);
v_isSharedCheck_279_ = !lean_is_exclusive(v_m_232_);
if (v_isSharedCheck_279_ == 0)
{
v___x_238_ = v_m_232_;
v_isShared_239_ = v_isSharedCheck_279_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_buckets_236_);
lean_inc(v_size_235_);
lean_dec(v_m_232_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_279_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___x_240_; uint64_t v___x_241_; uint64_t v___x_242_; uint64_t v___x_243_; uint64_t v_fold_244_; uint64_t v___x_245_; uint64_t v___x_246_; uint64_t v___x_247_; size_t v___x_248_; size_t v___x_249_; size_t v___x_250_; size_t v___x_251_; size_t v___x_252_; lean_object* v_bkt_253_; uint8_t v___x_254_; 
v___x_240_ = lean_array_get_size(v_buckets_236_);
v___x_241_ = l_Lean_instHashableFVarId_hash(v_a_233_);
v___x_242_ = 32ULL;
v___x_243_ = lean_uint64_shift_right(v___x_241_, v___x_242_);
v_fold_244_ = lean_uint64_xor(v___x_241_, v___x_243_);
v___x_245_ = 16ULL;
v___x_246_ = lean_uint64_shift_right(v_fold_244_, v___x_245_);
v___x_247_ = lean_uint64_xor(v_fold_244_, v___x_246_);
v___x_248_ = lean_uint64_to_usize(v___x_247_);
v___x_249_ = lean_usize_of_nat(v___x_240_);
v___x_250_ = ((size_t)1ULL);
v___x_251_ = lean_usize_sub(v___x_249_, v___x_250_);
v___x_252_ = lean_usize_land(v___x_248_, v___x_251_);
v_bkt_253_ = lean_array_uget_borrowed(v_buckets_236_, v___x_252_);
v___x_254_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(v_a_233_, v_bkt_253_);
if (v___x_254_ == 0)
{
lean_object* v___x_255_; lean_object* v_size_x27_256_; lean_object* v___x_257_; lean_object* v_buckets_x27_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_255_ = lean_unsigned_to_nat(1u);
v_size_x27_256_ = lean_nat_add(v_size_235_, v___x_255_);
lean_dec(v_size_235_);
lean_inc(v_bkt_253_);
v___x_257_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_257_, 0, v_a_233_);
lean_ctor_set(v___x_257_, 1, v_b_234_);
lean_ctor_set(v___x_257_, 2, v_bkt_253_);
v_buckets_x27_258_ = lean_array_uset(v_buckets_236_, v___x_252_, v___x_257_);
v___x_259_ = lean_unsigned_to_nat(4u);
v___x_260_ = lean_nat_mul(v_size_x27_256_, v___x_259_);
v___x_261_ = lean_unsigned_to_nat(3u);
v___x_262_ = lean_nat_div(v___x_260_, v___x_261_);
lean_dec(v___x_260_);
v___x_263_ = lean_array_get_size(v_buckets_x27_258_);
v___x_264_ = lean_nat_dec_le(v___x_262_, v___x_263_);
lean_dec(v___x_262_);
if (v___x_264_ == 0)
{
lean_object* v_val_265_; lean_object* v___x_267_; 
v_val_265_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2___redArg(v_buckets_x27_258_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 1, v_val_265_);
lean_ctor_set(v___x_238_, 0, v_size_x27_256_);
v___x_267_ = v___x_238_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v_size_x27_256_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v_val_265_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
return v___x_267_;
}
}
else
{
lean_object* v___x_270_; 
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 1, v_buckets_x27_258_);
lean_ctor_set(v___x_238_, 0, v_size_x27_256_);
v___x_270_ = v___x_238_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v_size_x27_256_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_buckets_x27_258_);
v___x_270_ = v_reuseFailAlloc_271_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
return v___x_270_;
}
}
}
else
{
lean_object* v___x_272_; lean_object* v_buckets_x27_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_277_; 
lean_inc(v_bkt_253_);
v___x_272_ = lean_box(0);
v_buckets_x27_273_ = lean_array_uset(v_buckets_236_, v___x_252_, v___x_272_);
v___x_274_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3___redArg(v_a_233_, v_b_234_, v_bkt_253_);
v___x_275_ = lean_array_uset(v_buckets_x27_273_, v___x_252_, v___x_274_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 1, v___x_275_);
v___x_277_ = v___x_238_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v_size_235_);
lean_ctor_set(v_reuseFailAlloc_278_, 1, v___x_275_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(lean_object* v_e_286_, lean_object* v_a_287_){
_start:
{
lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_295_ = l_Lean_Expr_cleanupAnnotations(v_e_286_);
v___x_296_ = l_Lean_Expr_isApp(v___x_295_);
if (v___x_296_ == 0)
{
lean_dec_ref(v___x_295_);
goto v___jp_292_;
}
else
{
lean_object* v___x_297_; uint8_t v___x_298_; 
v___x_297_ = l_Lean_Expr_appFnCleanup___redArg(v___x_295_);
lean_dec_ref(v___x_295_);
v___x_298_ = l_Lean_Expr_isApp(v___x_297_);
if (v___x_298_ == 0)
{
lean_dec_ref(v___x_297_);
goto v___jp_292_;
}
else
{
lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_299_ = l_Lean_Expr_appFnCleanup___redArg(v___x_297_);
lean_dec_ref(v___x_297_);
v___x_300_ = l_Lean_Expr_isApp(v___x_299_);
if (v___x_300_ == 0)
{
lean_dec_ref(v___x_299_);
goto v___jp_292_;
}
else
{
lean_object* v___x_301_; uint8_t v___x_302_; 
v___x_301_ = l_Lean_Expr_appFnCleanup___redArg(v___x_299_);
lean_dec_ref(v___x_299_);
v___x_302_ = l_Lean_Expr_isApp(v___x_301_);
if (v___x_302_ == 0)
{
lean_dec_ref(v___x_301_);
goto v___jp_292_;
}
else
{
lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_303_ = l_Lean_Expr_appFnCleanup___redArg(v___x_301_);
v___x_304_ = l_Lean_Expr_isApp(v___x_303_);
if (v___x_304_ == 0)
{
lean_dec_ref(v___x_303_);
lean_dec_ref(v___x_301_);
goto v___jp_292_;
}
else
{
lean_object* v___x_305_; lean_object* v___x_306_; uint8_t v___x_307_; 
v___x_305_ = l_Lean_Expr_appFnCleanup___redArg(v___x_303_);
lean_dec_ref(v___x_303_);
v___x_306_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__1));
v___x_307_ = l_Lean_Expr_isConstOf(v___x_305_, v___x_306_);
lean_dec_ref(v___x_305_);
if (v___x_307_ == 0)
{
lean_dec_ref(v___x_301_);
goto v___jp_292_;
}
else
{
lean_object* v_arg_308_; lean_object* v___x_309_; uint8_t v___x_310_; 
v_arg_308_ = lean_ctor_get(v___x_301_, 1);
lean_inc_ref(v_arg_308_);
lean_dec_ref(v___x_301_);
v___x_309_ = l_Lean_Expr_cleanupAnnotations(v_arg_308_);
lean_dec_ref(v_arg_308_);
v___x_310_ = l_Lean_Expr_isApp(v___x_309_);
if (v___x_310_ == 0)
{
lean_dec_ref(v___x_309_);
goto v___jp_289_;
}
else
{
lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_311_ = l_Lean_Expr_appFnCleanup___redArg(v___x_309_);
v___x_312_ = l_Lean_Expr_isApp(v___x_311_);
if (v___x_312_ == 0)
{
lean_dec_ref(v___x_311_);
lean_dec_ref(v___x_309_);
goto v___jp_289_;
}
else
{
lean_object* v___x_313_; uint8_t v___x_314_; 
v___x_313_ = l_Lean_Expr_appFnCleanup___redArg(v___x_311_);
v___x_314_ = l_Lean_Expr_isApp(v___x_313_);
if (v___x_314_ == 0)
{
lean_dec_ref(v___x_313_);
lean_dec_ref(v___x_311_);
lean_dec_ref(v___x_309_);
goto v___jp_289_;
}
else
{
lean_object* v___x_315_; lean_object* v___x_316_; uint8_t v___x_317_; 
v___x_315_ = l_Lean_Expr_appFnCleanup___redArg(v___x_313_);
lean_dec_ref(v___x_313_);
v___x_316_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_317_ = l_Lean_Expr_isConstOf(v___x_315_, v___x_316_);
lean_dec_ref(v___x_315_);
if (v___x_317_ == 0)
{
lean_dec_ref(v___x_311_);
lean_dec_ref(v___x_309_);
goto v___jp_289_;
}
else
{
lean_object* v_arg_318_; 
v_arg_318_ = lean_ctor_get(v___x_311_, 1);
lean_inc_ref(v_arg_318_);
lean_dec_ref(v___x_311_);
if (lean_ptr_tag(v_arg_318_) == 1)
{
lean_object* v_fvarId_319_; lean_object* v_arg_320_; uint8_t v___x_321_; 
v_fvarId_319_ = lean_ctor_get(v_arg_318_, 0);
lean_inc(v_fvarId_319_);
lean_dec_ref_known(v_arg_318_, 1);
v_arg_320_ = lean_ctor_get(v___x_309_, 1);
lean_inc_ref(v_arg_320_);
lean_dec_ref(v___x_309_);
v___x_321_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(v_arg_320_);
lean_dec_ref(v_arg_320_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; lean_object* v___x_323_; 
lean_dec(v_fvarId_319_);
v___x_322_ = lean_box(0);
v___x_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
return v___x_323_;
}
else
{
lean_object* v___x_324_; lean_object* v_fst_326_; lean_object* v_snd_327_; lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_324_ = lean_st_ref_take(v_a_287_);
v___x_330_ = lean_box(0);
v___x_331_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v___x_324_, v_fvarId_319_);
if (v___x_331_ == 0)
{
lean_object* v_size_332_; lean_object* v___x_333_; 
v_size_332_ = lean_ctor_get(v___x_324_, 0);
lean_inc(v_size_332_);
v___x_333_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1___redArg(v___x_324_, v_fvarId_319_, v_size_332_);
v_fst_326_ = v___x_330_;
v_snd_327_ = v___x_333_;
goto v___jp_325_;
}
else
{
lean_dec(v_fvarId_319_);
v_fst_326_ = v___x_330_;
v_snd_327_ = v___x_324_;
goto v___jp_325_;
}
v___jp_325_:
{
lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_328_ = lean_st_ref_put(v_a_287_, v_snd_327_);
v___x_329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_329_, 0, v_fst_326_);
return v___x_329_;
}
}
}
else
{
lean_object* v___x_334_; lean_object* v___x_335_; 
lean_dec_ref(v_arg_318_);
lean_dec_ref(v___x_309_);
v___x_334_ = lean_box(0);
v___x_335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
return v___x_335_;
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
v___jp_289_:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = lean_box(0);
v___x_291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_291_, 0, v___x_290_);
return v___x_291_;
}
v___jp_292_:
{
lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_293_ = lean_box(0);
v___x_294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
return v___x_294_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___boxed(lean_object* v_e_336_, lean_object* v_a_337_, lean_object* v_a_338_){
_start:
{
lean_object* v_res_339_; 
v_res_339_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(v_e_336_, v_a_337_);
lean_dec(v_a_337_);
lean_dec_ref(v_e_336_);
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit(lean_object* v_e_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(v_e_340_, v_a_341_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___boxed(lean_object* v_e_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit(v_e_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_);
lean_dec(v_a_353_);
lean_dec_ref(v_a_352_);
lean_dec(v_a_351_);
lean_dec_ref(v_a_350_);
lean_dec(v_a_349_);
lean_dec_ref(v_e_348_);
return v_res_355_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0(lean_object* v_00_u03b2_356_, lean_object* v_m_357_, lean_object* v_a_358_){
_start:
{
uint8_t v___x_359_; 
v___x_359_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_m_357_, v_a_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___boxed(lean_object* v_00_u03b2_360_, lean_object* v_m_361_, lean_object* v_a_362_){
_start:
{
uint8_t v_res_363_; lean_object* v_r_364_; 
v_res_363_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0(v_00_u03b2_360_, v_m_361_, v_a_362_);
lean_dec(v_a_362_);
lean_dec_ref(v_m_361_);
v_r_364_ = lean_box(v_res_363_);
return v_r_364_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1(lean_object* v_00_u03b2_365_, lean_object* v_m_366_, lean_object* v_a_367_, lean_object* v_b_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1___redArg(v_m_366_, v_a_367_, v_b_368_);
return v___x_369_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0(lean_object* v_00_u03b2_370_, lean_object* v_a_371_, lean_object* v_x_372_){
_start:
{
uint8_t v___x_373_; 
v___x_373_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(v_a_371_, v_x_372_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_374_, lean_object* v_a_375_, lean_object* v_x_376_){
_start:
{
uint8_t v_res_377_; lean_object* v_r_378_; 
v_res_377_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0(v_00_u03b2_374_, v_a_375_, v_x_376_);
lean_dec(v_x_376_);
lean_dec(v_a_375_);
v_r_378_ = lean_box(v_res_377_);
return v_r_378_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2(lean_object* v_00_u03b2_379_, lean_object* v_data_380_){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2___redArg(v_data_380_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3(lean_object* v_00_u03b2_382_, lean_object* v_a_383_, lean_object* v_b_384_, lean_object* v_x_385_){
_start:
{
lean_object* v___x_386_; 
v___x_386_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3___redArg(v_a_383_, v_b_384_, v_x_385_);
return v___x_386_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_387_, lean_object* v_i_388_, lean_object* v_source_389_, lean_object* v_target_390_){
_start:
{
lean_object* v___x_391_; 
v___x_391_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3___redArg(v_i_388_, v_source_389_, v_target_390_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_392_, lean_object* v_x_393_, lean_object* v_x_394_){
_start:
{
lean_object* v___x_395_; 
v___x_395_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4___redArg(v_x_393_, v_x_394_);
return v___x_395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0(lean_object* v_e_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_){
_start:
{
lean_object* v___x_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_412_; 
v___x_403_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(v_e_396_, v___y_397_);
v_isSharedCheck_412_ = !lean_is_exclusive(v___x_403_);
if (v_isSharedCheck_412_ == 0)
{
lean_object* v_unused_413_; 
v_unused_413_ = lean_ctor_get(v___x_403_, 0);
lean_dec(v_unused_413_);
v___x_405_ = v___x_403_;
v_isShared_406_ = v_isSharedCheck_412_;
goto v_resetjp_404_;
}
else
{
lean_dec(v___x_403_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_412_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
uint8_t v___x_407_; lean_object* v___x_408_; lean_object* v___x_410_; 
v___x_407_ = 1;
v___x_408_ = lean_box(v___x_407_);
if (v_isShared_406_ == 0)
{
lean_ctor_set(v___x_405_, 0, v___x_408_);
v___x_410_ = v___x_405_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v___x_408_);
v___x_410_ = v_reuseFailAlloc_411_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
return v___x_410_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0___boxed(lean_object* v_e_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0(v_e_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec_ref(v_e_414_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(lean_object* v_a_422_, lean_object* v_x_423_){
_start:
{
if (!lean_is_scalar(v_x_423_))
{
lean_object* v_key_425_; lean_object* v_value_426_; lean_object* v_tail_427_; uint8_t v___x_428_; 
v_key_425_ = lean_ctor_get(v_x_423_, 0);
v_value_426_ = lean_ctor_get(v_x_423_, 1);
v_tail_427_ = lean_ctor_get(v_x_423_, 2);
v___x_428_ = lean_expr_eqv(v_key_425_, v_a_422_);
if (v___x_428_ == 0)
{
v_x_423_ = v_tail_427_;
goto _start;
}
else
{
lean_object* v___x_430_; 
lean_inc(v_value_426_);
v___x_430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_430_, 0, v_value_426_);
return v___x_430_;
}
}
else
{
lean_object* v___x_424_; 
v___x_424_ = lean_box(0);
return v___x_424_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_a_431_, lean_object* v_x_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(v_a_431_, v_x_432_);
lean_dec(v_x_432_);
lean_dec_ref(v_a_431_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(lean_object* v_m_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_buckets_436_; lean_object* v___x_437_; uint64_t v___x_438_; uint64_t v___x_439_; uint64_t v___x_440_; uint64_t v_fold_441_; uint64_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; size_t v___x_445_; size_t v___x_446_; size_t v___x_447_; size_t v___x_448_; size_t v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v_buckets_436_ = lean_ctor_get(v_m_434_, 1);
v___x_437_ = lean_array_get_size(v_buckets_436_);
v___x_438_ = l_Lean_Expr_hash(v_a_435_);
v___x_439_ = 32ULL;
v___x_440_ = lean_uint64_shift_right(v___x_438_, v___x_439_);
v_fold_441_ = lean_uint64_xor(v___x_438_, v___x_440_);
v___x_442_ = 16ULL;
v___x_443_ = lean_uint64_shift_right(v_fold_441_, v___x_442_);
v___x_444_ = lean_uint64_xor(v_fold_441_, v___x_443_);
v___x_445_ = lean_uint64_to_usize(v___x_444_);
v___x_446_ = lean_usize_of_nat(v___x_437_);
v___x_447_ = ((size_t)1ULL);
v___x_448_ = lean_usize_sub(v___x_446_, v___x_447_);
v___x_449_ = lean_usize_land(v___x_445_, v___x_448_);
v___x_450_ = lean_array_uget_borrowed(v_buckets_436_, v___x_449_);
v___x_451_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(v_a_435_, v___x_450_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg___boxed(lean_object* v_m_452_, lean_object* v_a_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(v_m_452_, v_a_453_);
lean_dec_ref(v_a_453_);
lean_dec_ref(v_m_452_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_x_455_, lean_object* v_x_456_){
_start:
{
if (!lean_is_scalar(v_x_456_))
{
lean_object* v_key_457_; lean_object* v_value_458_; lean_object* v_tail_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_482_; 
v_key_457_ = lean_ctor_get(v_x_456_, 0);
v_value_458_ = lean_ctor_get(v_x_456_, 1);
v_tail_459_ = lean_ctor_get(v_x_456_, 2);
v_isSharedCheck_482_ = !lean_is_exclusive(v_x_456_);
if (v_isSharedCheck_482_ == 0)
{
v___x_461_ = v_x_456_;
v_isShared_462_ = v_isSharedCheck_482_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_tail_459_);
lean_inc(v_value_458_);
lean_inc(v_key_457_);
lean_dec(v_x_456_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_482_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_463_; uint64_t v___x_464_; uint64_t v___x_465_; uint64_t v___x_466_; uint64_t v_fold_467_; uint64_t v___x_468_; uint64_t v___x_469_; uint64_t v___x_470_; size_t v___x_471_; size_t v___x_472_; size_t v___x_473_; size_t v___x_474_; size_t v___x_475_; lean_object* v___x_476_; lean_object* v___x_478_; 
v___x_463_ = lean_array_get_size(v_x_455_);
v___x_464_ = l_Lean_Expr_hash(v_key_457_);
v___x_465_ = 32ULL;
v___x_466_ = lean_uint64_shift_right(v___x_464_, v___x_465_);
v_fold_467_ = lean_uint64_xor(v___x_464_, v___x_466_);
v___x_468_ = 16ULL;
v___x_469_ = lean_uint64_shift_right(v_fold_467_, v___x_468_);
v___x_470_ = lean_uint64_xor(v_fold_467_, v___x_469_);
v___x_471_ = lean_uint64_to_usize(v___x_470_);
v___x_472_ = lean_usize_of_nat(v___x_463_);
v___x_473_ = ((size_t)1ULL);
v___x_474_ = lean_usize_sub(v___x_472_, v___x_473_);
v___x_475_ = lean_usize_land(v___x_471_, v___x_474_);
v___x_476_ = lean_array_uget_borrowed(v_x_455_, v___x_475_);
lean_inc(v___x_476_);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 2, v___x_476_);
v___x_478_ = v___x_461_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_481_; 
v_reuseFailAlloc_481_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_481_, 0, v_key_457_);
lean_ctor_set(v_reuseFailAlloc_481_, 1, v_value_458_);
lean_ctor_set(v_reuseFailAlloc_481_, 2, v___x_476_);
v___x_478_ = v_reuseFailAlloc_481_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
lean_object* v___x_479_; 
v___x_479_ = lean_array_uset(v_x_455_, v___x_475_, v___x_478_);
v_x_455_ = v___x_479_;
v_x_456_ = v_tail_459_;
goto _start;
}
}
}
else
{
return v_x_455_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5___redArg(lean_object* v_i_483_, lean_object* v_source_484_, lean_object* v_target_485_){
_start:
{
lean_object* v___x_486_; uint8_t v___x_487_; 
v___x_486_ = lean_array_get_size(v_source_484_);
v___x_487_ = lean_nat_dec_lt(v_i_483_, v___x_486_);
if (v___x_487_ == 0)
{
lean_dec_ref(v_source_484_);
lean_dec(v_i_483_);
return v_target_485_;
}
else
{
lean_object* v_xs_488_; lean_object* v_es_489_; lean_object* v___x_490_; lean_object* v_source_491_; lean_object* v_target_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v_xs_488_ = lean_ensure_exclusive_array(v_source_484_);
v_es_489_ = lean_array_fget_borrowed(v_xs_488_, v_i_483_);
v___x_490_ = lean_box(0);
v_source_491_ = lean_array_fset_exclusive_no_dec(v_xs_488_, v_i_483_, v___x_490_);
v_target_492_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(v_target_485_, v_es_489_);
v___x_493_ = lean_unsigned_to_nat(1u);
v___x_494_ = lean_nat_add(v_i_483_, v___x_493_);
lean_dec(v_i_483_);
v_i_483_ = v___x_494_;
v_source_484_ = v_source_491_;
v_target_485_ = v_target_492_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4___redArg(lean_object* v_data_496_){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v_nbuckets_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_497_ = lean_array_get_size(v_data_496_);
v___x_498_ = lean_unsigned_to_nat(2u);
v_nbuckets_499_ = lean_nat_mul(v___x_497_, v___x_498_);
v___x_500_ = lean_unsigned_to_nat(0u);
v___x_501_ = lean_box(0);
v___x_502_ = lean_mk_array(v_nbuckets_499_, v___x_501_);
v___x_503_ = lean_array_propagate_mark(v_data_496_, v___x_502_);
v___x_504_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5___redArg(v___x_500_, v_data_496_, v___x_503_);
return v___x_504_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(lean_object* v_a_505_, lean_object* v_x_506_){
_start:
{
if (!lean_is_scalar(v_x_506_))
{
lean_object* v_key_508_; lean_object* v_tail_509_; uint8_t v___x_510_; 
v_key_508_ = lean_ctor_get(v_x_506_, 0);
v_tail_509_ = lean_ctor_get(v_x_506_, 2);
v___x_510_ = lean_expr_eqv(v_key_508_, v_a_505_);
if (v___x_510_ == 0)
{
v_x_506_ = v_tail_509_;
goto _start;
}
else
{
return v___x_510_;
}
}
else
{
uint8_t v___x_507_; 
v___x_507_ = 0;
return v___x_507_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_a_512_, lean_object* v_x_513_){
_start:
{
uint8_t v_res_514_; lean_object* v_r_515_; 
v_res_514_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(v_a_512_, v_x_513_);
lean_dec(v_x_513_);
lean_dec_ref(v_a_512_);
v_r_515_ = lean_box(v_res_514_);
return v_r_515_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(lean_object* v_a_516_, lean_object* v_b_517_, lean_object* v_x_518_){
_start:
{
if (!lean_is_scalar(v_x_518_))
{
lean_object* v_key_519_; lean_object* v_value_520_; lean_object* v_tail_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_533_; 
v_key_519_ = lean_ctor_get(v_x_518_, 0);
v_value_520_ = lean_ctor_get(v_x_518_, 1);
v_tail_521_ = lean_ctor_get(v_x_518_, 2);
v_isSharedCheck_533_ = !lean_is_exclusive(v_x_518_);
if (v_isSharedCheck_533_ == 0)
{
v___x_523_ = v_x_518_;
v_isShared_524_ = v_isSharedCheck_533_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_tail_521_);
lean_inc(v_value_520_);
lean_inc(v_key_519_);
lean_dec(v_x_518_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_533_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
uint8_t v___x_525_; 
v___x_525_ = lean_expr_eqv(v_key_519_, v_a_516_);
if (v___x_525_ == 0)
{
lean_object* v___x_526_; lean_object* v___x_528_; 
v___x_526_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(v_a_516_, v_b_517_, v_tail_521_);
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 2, v___x_526_);
v___x_528_ = v___x_523_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_key_519_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v_value_520_);
lean_ctor_set(v_reuseFailAlloc_529_, 2, v___x_526_);
v___x_528_ = v_reuseFailAlloc_529_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
return v___x_528_;
}
}
else
{
lean_object* v___x_531_; 
lean_dec(v_value_520_);
lean_dec(v_key_519_);
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 1, v_b_517_);
lean_ctor_set(v___x_523_, 0, v_a_516_);
v___x_531_ = v___x_523_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v_a_516_);
lean_ctor_set(v_reuseFailAlloc_532_, 1, v_b_517_);
lean_ctor_set(v_reuseFailAlloc_532_, 2, v_tail_521_);
v___x_531_ = v_reuseFailAlloc_532_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
return v___x_531_;
}
}
}
}
else
{
lean_dec(v_b_517_);
lean_dec_ref(v_a_516_);
return v_x_518_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1___redArg(lean_object* v_m_534_, lean_object* v_a_535_, lean_object* v_b_536_){
_start:
{
lean_object* v_size_537_; lean_object* v_buckets_538_; lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_581_; 
v_size_537_ = lean_ctor_get(v_m_534_, 0);
v_buckets_538_ = lean_ctor_get(v_m_534_, 1);
v_isSharedCheck_581_ = !lean_is_exclusive(v_m_534_);
if (v_isSharedCheck_581_ == 0)
{
v___x_540_ = v_m_534_;
v_isShared_541_ = v_isSharedCheck_581_;
goto v_resetjp_539_;
}
else
{
lean_inc(v_buckets_538_);
lean_inc(v_size_537_);
lean_dec(v_m_534_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_581_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
lean_object* v___x_542_; uint64_t v___x_543_; uint64_t v___x_544_; uint64_t v___x_545_; uint64_t v_fold_546_; uint64_t v___x_547_; uint64_t v___x_548_; uint64_t v___x_549_; size_t v___x_550_; size_t v___x_551_; size_t v___x_552_; size_t v___x_553_; size_t v___x_554_; lean_object* v_bkt_555_; uint8_t v___x_556_; 
v___x_542_ = lean_array_get_size(v_buckets_538_);
v___x_543_ = l_Lean_Expr_hash(v_a_535_);
v___x_544_ = 32ULL;
v___x_545_ = lean_uint64_shift_right(v___x_543_, v___x_544_);
v_fold_546_ = lean_uint64_xor(v___x_543_, v___x_545_);
v___x_547_ = 16ULL;
v___x_548_ = lean_uint64_shift_right(v_fold_546_, v___x_547_);
v___x_549_ = lean_uint64_xor(v_fold_546_, v___x_548_);
v___x_550_ = lean_uint64_to_usize(v___x_549_);
v___x_551_ = lean_usize_of_nat(v___x_542_);
v___x_552_ = ((size_t)1ULL);
v___x_553_ = lean_usize_sub(v___x_551_, v___x_552_);
v___x_554_ = lean_usize_land(v___x_550_, v___x_553_);
v_bkt_555_ = lean_array_uget_borrowed(v_buckets_538_, v___x_554_);
v___x_556_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(v_a_535_, v_bkt_555_);
if (v___x_556_ == 0)
{
lean_object* v___x_557_; lean_object* v_size_x27_558_; lean_object* v___x_559_; lean_object* v_buckets_x27_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; uint8_t v___x_566_; 
v___x_557_ = lean_unsigned_to_nat(1u);
v_size_x27_558_ = lean_nat_add(v_size_537_, v___x_557_);
lean_dec(v_size_537_);
lean_inc(v_bkt_555_);
v___x_559_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_559_, 0, v_a_535_);
lean_ctor_set(v___x_559_, 1, v_b_536_);
lean_ctor_set(v___x_559_, 2, v_bkt_555_);
v_buckets_x27_560_ = lean_array_uset(v_buckets_538_, v___x_554_, v___x_559_);
v___x_561_ = lean_unsigned_to_nat(4u);
v___x_562_ = lean_nat_mul(v_size_x27_558_, v___x_561_);
v___x_563_ = lean_unsigned_to_nat(3u);
v___x_564_ = lean_nat_div(v___x_562_, v___x_563_);
lean_dec(v___x_562_);
v___x_565_ = lean_array_get_size(v_buckets_x27_560_);
v___x_566_ = lean_nat_dec_le(v___x_564_, v___x_565_);
lean_dec(v___x_564_);
if (v___x_566_ == 0)
{
lean_object* v_val_567_; lean_object* v___x_569_; 
v_val_567_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4___redArg(v_buckets_x27_560_);
if (v_isShared_541_ == 0)
{
lean_ctor_set(v___x_540_, 1, v_val_567_);
lean_ctor_set(v___x_540_, 0, v_size_x27_558_);
v___x_569_ = v___x_540_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v_size_x27_558_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_val_567_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
}
}
else
{
lean_object* v___x_572_; 
if (v_isShared_541_ == 0)
{
lean_ctor_set(v___x_540_, 1, v_buckets_x27_560_);
lean_ctor_set(v___x_540_, 0, v_size_x27_558_);
v___x_572_ = v___x_540_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_size_x27_558_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_buckets_x27_560_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
return v___x_572_;
}
}
}
else
{
lean_object* v___x_574_; lean_object* v_buckets_x27_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_579_; 
lean_inc(v_bkt_555_);
v___x_574_ = lean_box(0);
v_buckets_x27_575_ = lean_array_uset(v_buckets_538_, v___x_554_, v___x_574_);
v___x_576_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(v_a_535_, v_b_536_, v_bkt_555_);
v___x_577_ = lean_array_uset(v_buckets_x27_575_, v___x_554_, v___x_576_);
if (v_isShared_541_ == 0)
{
lean_ctor_set(v___x_540_, 1, v___x_577_);
v___x_579_ = v___x_540_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v_size_537_);
lean_ctor_set(v_reuseFailAlloc_580_, 1, v___x_577_);
v___x_579_ = v_reuseFailAlloc_580_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
return v___x_579_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(lean_object* v_g_582_, lean_object* v_e_583_, lean_object* v_a_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
lean_object* v_a_592_; lean_object* v___y_598_; lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_600_ = lean_st_ref_get(v_a_584_);
v___x_601_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(v___x_600_, v_e_583_);
lean_dec(v___x_600_);
if (!lean_is_scalar(v___x_601_))
{
lean_object* v_val_639_; lean_object* v___x_641_; uint8_t v_isShared_642_; uint8_t v_isSharedCheck_646_; 
lean_dec_ref(v_e_583_);
lean_dec_ref(v_g_582_);
v_val_639_ = lean_ctor_get(v___x_601_, 0);
v_isSharedCheck_646_ = !lean_is_exclusive(v___x_601_);
if (v_isSharedCheck_646_ == 0)
{
v___x_641_ = v___x_601_;
v_isShared_642_ = v_isSharedCheck_646_;
goto v_resetjp_640_;
}
else
{
lean_inc(v_val_639_);
lean_dec(v___x_601_);
v___x_641_ = lean_box(0);
v_isShared_642_ = v_isSharedCheck_646_;
goto v_resetjp_640_;
}
v_resetjp_640_:
{
lean_object* v___x_644_; 
if (v_isShared_642_ == 0)
{
lean_ctor_set_tag(v___x_641_, 0);
v___x_644_ = v___x_641_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v_val_639_);
v___x_644_ = v_reuseFailAlloc_645_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
return v___x_644_;
}
}
}
else
{
lean_object* v___x_602_; 
lean_inc_ref(v_g_582_);
lean_inc(v___y_589_);
lean_inc_ref(v___y_588_);
lean_inc(v___y_587_);
lean_inc_ref(v___y_586_);
lean_inc(v___y_585_);
lean_inc_ref(v_e_583_);
v___x_602_ = lean_apply_7(v_g_582_, v_e_583_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, lean_box(0));
if (lean_ptr_tag(v___x_602_) == 0)
{
lean_object* v_a_603_; lean_object* v_d_605_; lean_object* v_b_606_; lean_object* v___y_607_; uint8_t v___x_610_; 
v_a_603_ = lean_ctor_get(v___x_602_, 0);
lean_inc(v_a_603_);
lean_dec_ref_known(v___x_602_, 1);
v___x_610_ = lean_unbox(v_a_603_);
lean_dec(v_a_603_);
if (v___x_610_ == 0)
{
lean_object* v___x_611_; 
lean_dec_ref(v_g_582_);
v___x_611_ = lean_box(0);
v_a_592_ = v___x_611_;
goto v___jp_591_;
}
else
{
switch(lean_ptr_tag(v_e_583_))
{
case 7:
{
lean_object* v_binderType_612_; lean_object* v_body_613_; 
v_binderType_612_ = lean_ctor_get(v_e_583_, 1);
v_body_613_ = lean_ctor_get(v_e_583_, 2);
lean_inc_ref(v_body_613_);
lean_inc_ref(v_binderType_612_);
v_d_605_ = v_binderType_612_;
v_b_606_ = v_body_613_;
v___y_607_ = v_a_584_;
goto v___jp_604_;
}
case 6:
{
lean_object* v_binderType_614_; lean_object* v_body_615_; 
v_binderType_614_ = lean_ctor_get(v_e_583_, 1);
v_body_615_ = lean_ctor_get(v_e_583_, 2);
lean_inc_ref(v_body_615_);
lean_inc_ref(v_binderType_614_);
v_d_605_ = v_binderType_614_;
v_b_606_ = v_body_615_;
v___y_607_ = v_a_584_;
goto v___jp_604_;
}
case 8:
{
lean_object* v_type_616_; lean_object* v_value_617_; lean_object* v_body_618_; lean_object* v___x_619_; 
v_type_616_ = lean_ctor_get(v_e_583_, 1);
v_value_617_ = lean_ctor_get(v_e_583_, 2);
v_body_618_ = lean_ctor_get(v_e_583_, 3);
lean_inc_ref(v_type_616_);
lean_inc_ref(v_g_582_);
v___x_619_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_582_, v_type_616_, v_a_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
if (lean_ptr_tag(v___x_619_) == 0)
{
lean_object* v___x_620_; 
lean_dec_ref_known(v___x_619_, 1);
lean_inc_ref(v_value_617_);
lean_inc_ref(v_g_582_);
v___x_620_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_582_, v_value_617_, v_a_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
if (lean_ptr_tag(v___x_620_) == 0)
{
lean_object* v___x_621_; 
lean_dec_ref_known(v___x_620_, 1);
lean_inc_ref(v_body_618_);
v___x_621_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_582_, v_body_618_, v_a_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
v___y_598_ = v___x_621_;
goto v___jp_597_;
}
else
{
lean_dec_ref_known(v_e_583_, 4);
lean_dec_ref(v_g_582_);
return v___x_620_;
}
}
else
{
lean_dec_ref_known(v_e_583_, 4);
lean_dec_ref(v_g_582_);
return v___x_619_;
}
}
case 5:
{
lean_object* v_fn_622_; lean_object* v_arg_623_; lean_object* v___x_624_; 
v_fn_622_ = lean_ctor_get(v_e_583_, 0);
v_arg_623_ = lean_ctor_get(v_e_583_, 1);
lean_inc_ref(v_fn_622_);
lean_inc_ref(v_g_582_);
v___x_624_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_582_, v_fn_622_, v_a_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
if (lean_ptr_tag(v___x_624_) == 0)
{
lean_object* v___x_625_; 
lean_dec_ref_known(v___x_624_, 1);
lean_inc_ref(v_arg_623_);
v___x_625_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_582_, v_arg_623_, v_a_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
v___y_598_ = v___x_625_;
goto v___jp_597_;
}
else
{
lean_dec_ref_known(v_e_583_, 2);
lean_dec_ref(v_g_582_);
return v___x_624_;
}
}
case 10:
{
lean_object* v_expr_626_; lean_object* v___x_627_; 
v_expr_626_ = lean_ctor_get(v_e_583_, 1);
lean_inc_ref(v_expr_626_);
v___x_627_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_582_, v_expr_626_, v_a_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
v___y_598_ = v___x_627_;
goto v___jp_597_;
}
case 11:
{
lean_object* v_struct_628_; lean_object* v___x_629_; 
v_struct_628_ = lean_ctor_get(v_e_583_, 2);
lean_inc_ref(v_struct_628_);
v___x_629_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_582_, v_struct_628_, v_a_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
v___y_598_ = v___x_629_;
goto v___jp_597_;
}
default: 
{
lean_object* v___x_630_; 
lean_dec_ref(v_g_582_);
v___x_630_ = lean_box(0);
v_a_592_ = v___x_630_;
goto v___jp_591_;
}
}
}
v___jp_604_:
{
lean_object* v___x_608_; 
lean_inc_ref(v_g_582_);
v___x_608_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_582_, v_d_605_, v___y_607_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
if (lean_ptr_tag(v___x_608_) == 0)
{
lean_object* v___x_609_; 
lean_dec_ref_known(v___x_608_, 1);
v___x_609_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_582_, v_b_606_, v___y_607_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
v___y_598_ = v___x_609_;
goto v___jp_597_;
}
else
{
lean_dec_ref(v_b_606_);
lean_dec_ref(v_e_583_);
lean_dec_ref(v_g_582_);
return v___x_608_;
}
}
}
else
{
lean_object* v_a_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_638_; 
lean_dec_ref(v_e_583_);
lean_dec_ref(v_g_582_);
v_a_631_ = lean_ctor_get(v___x_602_, 0);
v_isSharedCheck_638_ = !lean_is_exclusive(v___x_602_);
if (v_isSharedCheck_638_ == 0)
{
v___x_633_ = v___x_602_;
v_isShared_634_ = v_isSharedCheck_638_;
goto v_resetjp_632_;
}
else
{
lean_inc(v_a_631_);
lean_dec(v___x_602_);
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
v___jp_591_:
{
lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_593_ = lean_st_ref_take(v_a_584_);
v___x_594_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1___redArg(v___x_593_, v_e_583_, v_a_592_);
v___x_595_ = lean_st_ref_put(v_a_584_, v___x_594_);
v___x_596_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_596_, 0, v_a_592_);
return v___x_596_;
}
v___jp_597_:
{
if (lean_ptr_tag(v___y_598_) == 0)
{
lean_object* v_a_599_; 
v_a_599_ = lean_ctor_get(v___y_598_, 0);
lean_inc(v_a_599_);
lean_dec_ref_known(v___y_598_, 1);
v_a_592_ = v_a_599_;
goto v___jp_591_;
}
else
{
lean_dec_ref(v_e_583_);
return v___y_598_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0___boxed(lean_object* v_g_647_, lean_object* v_e_648_, lean_object* v_a_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_647_, v_e_648_, v_a_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_);
lean_dec(v___y_654_);
lean_dec_ref(v___y_653_);
lean_dec(v___y_652_);
lean_dec_ref(v___y_651_);
lean_dec(v___y_650_);
lean_dec(v_a_649_);
return v_res_656_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1(void){
_start:
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_658_ = lean_box(0);
v___x_659_ = lean_unsigned_to_nat(16u);
v___x_660_ = lean_mk_array(v___x_659_, v___x_658_);
return v___x_660_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2(void){
_start:
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; 
v___x_661_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1);
v___x_662_ = lean_unsigned_to_nat(0u);
v___x_663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_663_, 0, v___x_662_);
lean_ctor_set(v___x_663_, 1, v___x_661_);
return v___x_663_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(lean_object* v_tree_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_){
_start:
{
lean_object* v___f_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
v___f_670_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__0));
v___x_671_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2);
v___x_672_ = lean_st_mk_ref(v___x_671_);
v___x_673_ = lean_st_mk_ref(v___x_671_);
v___x_674_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v___f_670_, v_tree_664_, v___x_673_, v___x_672_, v_a_665_, v_a_666_, v_a_667_, v_a_668_);
if (lean_ptr_tag(v___x_674_) == 0)
{
lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_683_; 
v_isSharedCheck_683_ = !lean_is_exclusive(v___x_674_);
if (v_isSharedCheck_683_ == 0)
{
lean_object* v_unused_684_; 
v_unused_684_ = lean_ctor_get(v___x_674_, 0);
lean_dec(v_unused_684_);
v___x_676_ = v___x_674_;
v_isShared_677_ = v_isSharedCheck_683_;
goto v_resetjp_675_;
}
else
{
lean_dec(v___x_674_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_683_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_681_; 
v___x_678_ = lean_st_ref_get(v___x_673_);
lean_dec(v___x_673_);
lean_dec(v___x_678_);
v___x_679_ = lean_st_ref_get(v___x_672_);
lean_dec(v___x_672_);
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 0, v___x_679_);
v___x_681_ = v___x_676_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v___x_679_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
}
else
{
lean_object* v_a_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_692_; 
lean_dec(v___x_673_);
lean_dec(v___x_672_);
v_a_685_ = lean_ctor_get(v___x_674_, 0);
v_isSharedCheck_692_ = !lean_is_exclusive(v___x_674_);
if (v_isSharedCheck_692_ == 0)
{
v___x_687_ = v___x_674_;
v_isShared_688_ = v_isSharedCheck_692_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_a_685_);
lean_dec(v___x_674_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_692_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_690_; 
if (v_isShared_688_ == 0)
{
v___x_690_ = v___x_687_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v_a_685_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___boxed(lean_object* v_tree_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_){
_start:
{
lean_object* v_res_699_; 
v_res_699_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(v_tree_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_);
lean_dec(v_a_697_);
lean_dec_ref(v_a_696_);
lean_dec(v_a_695_);
lean_dec_ref(v_a_694_);
return v_res_699_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0(lean_object* v_00_u03b2_700_, lean_object* v_m_701_, lean_object* v_a_702_){
_start:
{
lean_object* v___x_703_; 
v___x_703_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(v_m_701_, v_a_702_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___boxed(lean_object* v_00_u03b2_704_, lean_object* v_m_705_, lean_object* v_a_706_){
_start:
{
lean_object* v_res_707_; 
v_res_707_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0(v_00_u03b2_704_, v_m_705_, v_a_706_);
lean_dec_ref(v_a_706_);
lean_dec_ref(v_m_705_);
return v_res_707_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1(lean_object* v_00_u03b2_708_, lean_object* v_m_709_, lean_object* v_a_710_, lean_object* v_b_711_){
_start:
{
lean_object* v___x_712_; 
v___x_712_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1___redArg(v_m_709_, v_a_710_, v_b_711_);
return v___x_712_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_713_, lean_object* v_a_714_, lean_object* v_x_715_){
_start:
{
lean_object* v___x_716_; 
v___x_716_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(v_a_714_, v_x_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_717_, lean_object* v_a_718_, lean_object* v_x_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1(v_00_u03b2_717_, v_a_718_, v_x_719_);
lean_dec(v_x_719_);
lean_dec_ref(v_a_718_);
return v_res_720_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_721_, lean_object* v_a_722_, lean_object* v_x_723_){
_start:
{
uint8_t v___x_724_; 
v___x_724_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(v_a_722_, v_x_723_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_725_, lean_object* v_a_726_, lean_object* v_x_727_){
_start:
{
uint8_t v_res_728_; lean_object* v_r_729_; 
v_res_728_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3(v_00_u03b2_725_, v_a_726_, v_x_727_);
lean_dec(v_x_727_);
lean_dec_ref(v_a_726_);
v_r_729_ = lean_box(v_res_728_);
return v_r_729_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_730_, lean_object* v_data_731_){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4___redArg(v_data_731_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_733_, lean_object* v_a_734_, lean_object* v_b_735_, lean_object* v_x_736_){
_start:
{
lean_object* v___x_737_; 
v___x_737_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(v_a_734_, v_b_735_, v_x_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5(lean_object* v_00_u03b2_738_, lean_object* v_i_739_, lean_object* v_source_740_, lean_object* v_target_741_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5___redArg(v_i_739_, v_source_740_, v_target_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_743_, lean_object* v_x_744_, lean_object* v_x_745_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(v_x_744_, v_x_745_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(lean_object* v_varPos_749_, lean_object* v_lhs_750_, lean_object* v_rhs_751_, lean_object* v_tests_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_){
_start:
{
lean_object* v___y_759_; lean_object* v___y_760_; lean_object* v___y_783_; 
if (lean_ptr_tag(v_lhs_750_) == 1)
{
lean_object* v_fvarId_791_; uint8_t v___x_792_; 
v_fvarId_791_ = lean_ctor_get(v_lhs_750_, 0);
lean_inc(v_fvarId_791_);
lean_dec_ref_known(v_lhs_750_, 1);
v___x_792_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_varPos_749_, v_fvarId_791_);
if (v___x_792_ == 0)
{
lean_object* v___x_793_; 
lean_dec(v_fvarId_791_);
lean_dec_ref(v_rhs_751_);
v___x_793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_793_, 0, v_tests_752_);
return v___x_793_;
}
else
{
uint8_t v___x_794_; 
v___x_794_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(v_rhs_751_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; 
lean_dec(v_fvarId_791_);
lean_dec_ref(v_rhs_751_);
v___x_795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_795_, 0, v_tests_752_);
return v___x_795_;
}
else
{
lean_object* v___x_796_; 
v___x_796_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(v_fvarId_791_, v_rhs_751_, v_a_753_, v_a_754_, v_a_755_, v_a_756_);
if (lean_ptr_tag(v___x_796_) == 0)
{
lean_object* v_a_797_; lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_805_; 
v_a_797_ = lean_ctor_get(v___x_796_, 0);
v_isSharedCheck_805_ = !lean_is_exclusive(v___x_796_);
if (v_isSharedCheck_805_ == 0)
{
v___x_799_ = v___x_796_;
v_isShared_800_ = v_isSharedCheck_805_;
goto v_resetjp_798_;
}
else
{
lean_inc(v_a_797_);
lean_dec(v___x_796_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_805_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
lean_object* v___x_801_; lean_object* v___x_803_; 
v___x_801_ = lean_array_push(v_tests_752_, v_a_797_);
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 0, v___x_801_);
v___x_803_ = v___x_799_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v___x_801_);
v___x_803_ = v_reuseFailAlloc_804_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
return v___x_803_;
}
}
}
else
{
lean_object* v_a_806_; lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_813_; 
lean_dec_ref(v_tests_752_);
v_a_806_ = lean_ctor_get(v___x_796_, 0);
v_isSharedCheck_813_ = !lean_is_exclusive(v___x_796_);
if (v_isSharedCheck_813_ == 0)
{
v___x_808_ = v___x_796_;
v_isShared_809_ = v_isSharedCheck_813_;
goto v_resetjp_807_;
}
else
{
lean_inc(v_a_806_);
lean_dec(v___x_796_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_813_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
lean_object* v___x_811_; 
if (v_isShared_809_ == 0)
{
v___x_811_ = v___x_808_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v_a_806_);
v___x_811_ = v_reuseFailAlloc_812_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
return v___x_811_;
}
}
}
}
}
}
else
{
lean_object* v___x_814_; 
v___x_814_ = l_Lean_Expr_getAppFn(v_lhs_750_);
if (lean_ptr_tag(v___x_814_) == 4)
{
lean_object* v_declName_815_; lean_object* v___x_816_; 
v_declName_815_ = lean_ctor_get(v___x_814_, 0);
lean_inc(v_declName_815_);
lean_dec_ref_known(v___x_814_, 2);
v___x_816_ = l_Lean_Expr_getAppFn(v_rhs_751_);
if (lean_ptr_tag(v___x_816_) == 4)
{
lean_object* v_declName_817_; uint8_t v___x_818_; 
v_declName_817_ = lean_ctor_get(v___x_816_, 0);
lean_inc(v_declName_817_);
lean_dec_ref_known(v___x_816_, 2);
v___x_818_ = lean_name_eq(v_declName_815_, v_declName_817_);
lean_dec(v_declName_817_);
lean_dec(v_declName_815_);
if (v___x_818_ == 0)
{
lean_object* v___x_819_; 
lean_dec_ref(v_rhs_751_);
lean_dec_ref(v_lhs_750_);
v___x_819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_819_, 0, v_tests_752_);
return v___x_819_;
}
else
{
lean_object* v___x_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
v___x_820_ = l_Lean_Expr_getAppNumArgs(v_lhs_750_);
v___x_821_ = l_Lean_Expr_getAppNumArgs(v_rhs_751_);
v___x_822_ = lean_nat_dec_eq(v___x_820_, v___x_821_);
lean_dec(v___x_820_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; 
lean_dec(v___x_821_);
lean_dec_ref(v_rhs_751_);
lean_dec_ref(v_lhs_750_);
v___x_823_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_823_, 0, v_tests_752_);
return v___x_823_;
}
else
{
uint8_t v___x_824_; 
v___x_824_ = l_Lean_Expr_isApp(v_rhs_751_);
if (v___x_824_ == 0)
{
lean_object* v___x_825_; 
lean_dec(v___x_821_);
lean_dec_ref(v_rhs_751_);
v___x_825_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___closed__0));
v___y_783_ = v___x_825_;
goto v___jp_782_;
}
else
{
lean_object* v___x_826_; 
v___x_826_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_821_, v_rhs_751_);
lean_dec_ref(v_rhs_751_);
lean_dec(v___x_821_);
v___y_783_ = v___x_826_;
goto v___jp_782_;
}
}
}
}
else
{
lean_object* v___x_827_; 
lean_dec_ref(v___x_816_);
lean_dec(v_declName_815_);
lean_dec_ref(v_rhs_751_);
lean_dec_ref(v_lhs_750_);
v___x_827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_827_, 0, v_tests_752_);
return v___x_827_;
}
}
else
{
lean_object* v___x_828_; 
lean_dec_ref(v___x_814_);
lean_dec_ref(v_rhs_751_);
lean_dec_ref(v_lhs_750_);
v___x_828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_828_, 0, v_tests_752_);
return v___x_828_;
}
}
v___jp_758_:
{
lean_object* v___x_761_; size_t v_sz_762_; size_t v___x_763_; lean_object* v___x_764_; 
v___x_761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_761_, 0, v_tests_752_);
lean_ctor_set(v___x_761_, 1, v___y_759_);
v_sz_762_ = lean_array_size(v___y_760_);
v___x_763_ = ((size_t)0ULL);
v___x_764_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0(v_varPos_749_, v___y_760_, v_sz_762_, v___x_763_, v___x_761_, v_a_753_, v_a_754_, v_a_755_, v_a_756_);
lean_dec_ref(v___y_760_);
if (lean_ptr_tag(v___x_764_) == 0)
{
lean_object* v_a_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_773_; 
v_a_765_ = lean_ctor_get(v___x_764_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v___x_764_);
if (v_isSharedCheck_773_ == 0)
{
v___x_767_ = v___x_764_;
v_isShared_768_ = v_isSharedCheck_773_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_a_765_);
lean_dec(v___x_764_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_773_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v_fst_769_; lean_object* v___x_771_; 
v_fst_769_ = lean_ctor_get(v_a_765_, 0);
lean_inc(v_fst_769_);
lean_dec(v_a_765_);
if (v_isShared_768_ == 0)
{
lean_ctor_set(v___x_767_, 0, v_fst_769_);
v___x_771_ = v___x_767_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_fst_769_);
v___x_771_ = v_reuseFailAlloc_772_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
return v___x_771_;
}
}
}
else
{
lean_object* v_a_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_781_; 
v_a_774_ = lean_ctor_get(v___x_764_, 0);
v_isSharedCheck_781_ = !lean_is_exclusive(v___x_764_);
if (v_isSharedCheck_781_ == 0)
{
v___x_776_ = v___x_764_;
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_a_774_);
lean_dec(v___x_764_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_779_; 
if (v_isShared_777_ == 0)
{
v___x_779_ = v___x_776_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v_a_774_);
v___x_779_ = v_reuseFailAlloc_780_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
return v___x_779_;
}
}
}
}
v___jp_782_:
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; uint8_t v___x_787_; 
v___x_784_ = lean_unsigned_to_nat(0u);
v___x_785_ = lean_array_get_size(v___y_783_);
v___x_786_ = l_Array_toSubarray___redArg(v___y_783_, v___x_784_, v___x_785_);
v___x_787_ = l_Lean_Expr_isApp(v_lhs_750_);
if (v___x_787_ == 0)
{
lean_object* v___x_788_; 
lean_dec_ref(v_lhs_750_);
v___x_788_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___closed__0));
v___y_759_ = v___x_786_;
v___y_760_ = v___x_788_;
goto v___jp_758_;
}
else
{
lean_object* v___x_789_; lean_object* v___x_790_; 
v___x_789_ = l_Lean_Expr_getAppNumArgs(v_lhs_750_);
v___x_790_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_789_, v_lhs_750_);
lean_dec_ref(v_lhs_750_);
lean_dec(v___x_789_);
v___y_759_ = v___x_786_;
v___y_760_ = v___x_790_;
goto v___jp_758_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0(lean_object* v_varPos_829_, lean_object* v_as_830_, size_t v_sz_831_, size_t v_i_832_, lean_object* v_b_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
uint8_t v___x_839_; 
v___x_839_ = lean_usize_dec_lt(v_i_832_, v_sz_831_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; 
v___x_840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_840_, 0, v_b_833_);
return v___x_840_;
}
else
{
lean_object* v_snd_841_; lean_object* v_fst_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_884_; 
v_snd_841_ = lean_ctor_get(v_b_833_, 1);
v_fst_842_ = lean_ctor_get(v_b_833_, 0);
v_isSharedCheck_884_ = !lean_is_exclusive(v_b_833_);
if (v_isSharedCheck_884_ == 0)
{
v___x_844_ = v_b_833_;
v_isShared_845_ = v_isSharedCheck_884_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_snd_841_);
lean_inc(v_fst_842_);
lean_dec(v_b_833_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_884_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v_array_846_; lean_object* v_start_847_; lean_object* v_stop_848_; uint8_t v___x_849_; 
v_array_846_ = lean_ctor_get(v_snd_841_, 0);
v_start_847_ = lean_ctor_get(v_snd_841_, 1);
v_stop_848_ = lean_ctor_get(v_snd_841_, 2);
v___x_849_ = lean_nat_dec_lt(v_start_847_, v_stop_848_);
if (v___x_849_ == 0)
{
lean_object* v___x_851_; 
if (v_isShared_845_ == 0)
{
v___x_851_ = v___x_844_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v_fst_842_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v_snd_841_);
v___x_851_ = v_reuseFailAlloc_853_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
lean_object* v___x_852_; 
v___x_852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_852_, 0, v___x_851_);
return v___x_852_;
}
}
else
{
lean_object* v___x_855_; uint8_t v_isShared_856_; uint8_t v_isSharedCheck_880_; 
lean_inc(v_stop_848_);
lean_inc(v_start_847_);
lean_inc_ref(v_array_846_);
v_isSharedCheck_880_ = !lean_is_exclusive(v_snd_841_);
if (v_isSharedCheck_880_ == 0)
{
lean_object* v_unused_881_; lean_object* v_unused_882_; lean_object* v_unused_883_; 
v_unused_881_ = lean_ctor_get(v_snd_841_, 2);
lean_dec(v_unused_881_);
v_unused_882_ = lean_ctor_get(v_snd_841_, 1);
lean_dec(v_unused_882_);
v_unused_883_ = lean_ctor_get(v_snd_841_, 0);
lean_dec(v_unused_883_);
v___x_855_ = v_snd_841_;
v_isShared_856_ = v_isSharedCheck_880_;
goto v_resetjp_854_;
}
else
{
lean_dec(v_snd_841_);
v___x_855_ = lean_box(0);
v_isShared_856_ = v_isSharedCheck_880_;
goto v_resetjp_854_;
}
v_resetjp_854_:
{
lean_object* v_a_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_862_; 
v_a_857_ = lean_array_uget_borrowed(v_as_830_, v_i_832_);
v___x_858_ = lean_array_fget(v_array_846_, v_start_847_);
v___x_859_ = lean_unsigned_to_nat(1u);
v___x_860_ = lean_nat_add(v_start_847_, v___x_859_);
lean_dec(v_start_847_);
if (v_isShared_856_ == 0)
{
lean_ctor_set(v___x_855_, 1, v___x_860_);
v___x_862_ = v___x_855_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_array_846_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v___x_860_);
lean_ctor_set(v_reuseFailAlloc_879_, 2, v_stop_848_);
v___x_862_ = v_reuseFailAlloc_879_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
lean_object* v___x_863_; 
lean_inc(v_a_857_);
v___x_863_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(v_varPos_829_, v_a_857_, v___x_858_, v_fst_842_, v___y_834_, v___y_835_, v___y_836_, v___y_837_);
if (lean_ptr_tag(v___x_863_) == 0)
{
lean_object* v_a_864_; lean_object* v___x_866_; 
v_a_864_ = lean_ctor_get(v___x_863_, 0);
lean_inc(v_a_864_);
lean_dec_ref_known(v___x_863_, 1);
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 1, v___x_862_);
lean_ctor_set(v___x_844_, 0, v_a_864_);
v___x_866_ = v___x_844_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v_a_864_);
lean_ctor_set(v_reuseFailAlloc_870_, 1, v___x_862_);
v___x_866_ = v_reuseFailAlloc_870_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
size_t v___x_867_; size_t v___x_868_; 
v___x_867_ = ((size_t)1ULL);
v___x_868_ = lean_usize_add(v_i_832_, v___x_867_);
v_i_832_ = v___x_868_;
v_b_833_ = v___x_866_;
goto _start;
}
}
else
{
lean_object* v_a_871_; lean_object* v___x_873_; uint8_t v_isShared_874_; uint8_t v_isSharedCheck_878_; 
lean_dec_ref(v___x_862_);
lean_del_object(v___x_844_);
v_a_871_ = lean_ctor_get(v___x_863_, 0);
v_isSharedCheck_878_ = !lean_is_exclusive(v___x_863_);
if (v_isSharedCheck_878_ == 0)
{
v___x_873_ = v___x_863_;
v_isShared_874_ = v_isSharedCheck_878_;
goto v_resetjp_872_;
}
else
{
lean_inc(v_a_871_);
lean_dec(v___x_863_);
v___x_873_ = lean_box(0);
v_isShared_874_ = v_isSharedCheck_878_;
goto v_resetjp_872_;
}
v_resetjp_872_:
{
lean_object* v___x_876_; 
if (v_isShared_874_ == 0)
{
v___x_876_ = v___x_873_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v_a_871_);
v___x_876_ = v_reuseFailAlloc_877_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
return v___x_876_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0___boxed(lean_object* v_varPos_885_, lean_object* v_as_886_, lean_object* v_sz_887_, lean_object* v_i_888_, lean_object* v_b_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_){
_start:
{
size_t v_sz_boxed_895_; size_t v_i_boxed_896_; lean_object* v_res_897_; 
v_sz_boxed_895_ = lean_unbox_usize(v_sz_887_);
lean_dec(v_sz_887_);
v_i_boxed_896_ = lean_unbox_usize(v_i_888_);
lean_dec(v_i_888_);
v_res_897_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0(v_varPos_885_, v_as_886_, v_sz_boxed_895_, v_i_boxed_896_, v_b_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_);
lean_dec(v___y_893_);
lean_dec_ref(v___y_892_);
lean_dec(v___y_891_);
lean_dec_ref(v___y_890_);
lean_dec_ref(v_as_886_);
lean_dec_ref(v_varPos_885_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___boxed(lean_object* v_varPos_898_, lean_object* v_lhs_899_, lean_object* v_rhs_900_, lean_object* v_tests_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(v_varPos_898_, v_lhs_899_, v_rhs_900_, v_tests_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
lean_dec(v_a_905_);
lean_dec_ref(v_a_904_);
lean_dec(v_a_903_);
lean_dec_ref(v_a_902_);
lean_dec_ref(v_varPos_898_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go(lean_object* v_varPos_908_, lean_object* v_type_909_, lean_object* v_tests_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_){
_start:
{
if (lean_ptr_tag(v_type_909_) == 7)
{
lean_object* v_binderType_916_; lean_object* v_body_917_; lean_object* v___x_918_; lean_object* v___x_919_; uint8_t v___x_920_; 
v_binderType_916_ = lean_ctor_get(v_type_909_, 1);
v_body_917_ = lean_ctor_get(v_type_909_, 2);
v___x_918_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_919_ = lean_unsigned_to_nat(3u);
v___x_920_ = l_Lean_Expr_isAppOfArity(v_binderType_916_, v___x_918_, v___x_919_);
if (v___x_920_ == 0)
{
v_type_909_ = v_body_917_;
goto _start;
}
else
{
lean_object* v___x_922_; uint8_t v___x_923_; 
v___x_922_ = lean_unsigned_to_nat(0u);
v___x_923_ = lean_expr_has_loose_bvar(v_body_917_, v___x_922_);
if (v___x_923_ == 0)
{
lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; 
v___x_924_ = l_Lean_Expr_appFn_x21(v_binderType_916_);
v___x_925_ = l_Lean_Expr_appArg_x21(v___x_924_);
lean_dec_ref(v___x_924_);
v___x_926_ = l_Lean_Expr_appArg_x21(v_binderType_916_);
v___x_927_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(v_varPos_908_, v___x_925_, v___x_926_, v_tests_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_);
if (lean_ptr_tag(v___x_927_) == 0)
{
lean_object* v_a_928_; 
v_a_928_ = lean_ctor_get(v___x_927_, 0);
lean_inc(v_a_928_);
lean_dec_ref_known(v___x_927_, 1);
v_type_909_ = v_body_917_;
v_tests_910_ = v_a_928_;
goto _start;
}
else
{
return v___x_927_;
}
}
else
{
v_type_909_ = v_body_917_;
goto _start;
}
}
}
else
{
lean_object* v___x_931_; 
v___x_931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_931_, 0, v_tests_910_);
return v___x_931_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go___boxed(lean_object* v_varPos_932_, lean_object* v_type_933_, lean_object* v_tests_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_){
_start:
{
lean_object* v_res_940_; 
v_res_940_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go(v_varPos_932_, v_type_933_, v_tests_934_, v_a_935_, v_a_936_, v_a_937_, v_a_938_);
lean_dec(v_a_938_);
lean_dec_ref(v_a_937_);
lean_dec(v_a_936_);
lean_dec_ref(v_a_935_);
lean_dec_ref(v_type_933_);
lean_dec_ref(v_varPos_932_);
return v_res_940_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(lean_object* v_varPos_943_, lean_object* v_type_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_){
_start:
{
lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_950_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0));
v___x_951_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go(v_varPos_943_, v_type_944_, v___x_950_, v_a_945_, v_a_946_, v_a_947_, v_a_948_);
return v___x_951_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___boxed(lean_object* v_varPos_952_, lean_object* v_type_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_){
_start:
{
lean_object* v_res_959_; 
v_res_959_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_952_, v_type_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
lean_dec(v_a_957_);
lean_dec_ref(v_a_956_);
lean_dec(v_a_955_);
lean_dec_ref(v_a_954_);
lean_dec_ref(v_type_953_);
lean_dec_ref(v_varPos_952_);
return v_res_959_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0_spec__1(lean_object* v_msg_960_){
_start:
{
lean_object* v___x_961_; lean_object* v___x_962_; 
v___x_961_ = lean_unsigned_to_nat(0u);
v___x_962_ = lean_panic_fn_borrowed(v___x_961_, v_msg_960_);
return v___x_962_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_966_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__2));
v___x_967_ = lean_unsigned_to_nat(11u);
v___x_968_ = lean_unsigned_to_nat(163u);
v___x_969_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__1));
v___x_970_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__0));
v___x_971_ = l_mkPanicMessageWithDecl(v___x_970_, v___x_969_, v___x_968_, v___x_967_, v___x_966_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0(lean_object* v_a_972_, lean_object* v_x_973_){
_start:
{
if (!lean_is_scalar(v_x_973_))
{
lean_object* v_key_976_; lean_object* v_value_977_; lean_object* v_tail_978_; uint8_t v___x_979_; 
v_key_976_ = lean_ctor_get(v_x_973_, 0);
v_value_977_ = lean_ctor_get(v_x_973_, 1);
v_tail_978_ = lean_ctor_get(v_x_973_, 2);
v___x_979_ = l_Lean_instBEqFVarId_beq(v_key_976_, v_a_972_);
if (v___x_979_ == 0)
{
v_x_973_ = v_tail_978_;
goto _start;
}
else
{
lean_inc(v_value_977_);
return v_value_977_;
}
}
else
{
lean_object* v___x_974_; lean_object* v___x_975_; 
v___x_974_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3);
v___x_975_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0_spec__1(v___x_974_);
return v___x_975_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___boxed(lean_object* v_a_981_, lean_object* v_x_982_){
_start:
{
lean_object* v_res_983_; 
v_res_983_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0(v_a_981_, v_x_982_);
lean_dec(v_x_982_);
lean_dec(v_a_981_);
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(lean_object* v_m_984_, lean_object* v_a_985_){
_start:
{
lean_object* v_buckets_986_; lean_object* v___x_987_; uint64_t v___x_988_; uint64_t v___x_989_; uint64_t v___x_990_; uint64_t v_fold_991_; uint64_t v___x_992_; uint64_t v___x_993_; uint64_t v___x_994_; size_t v___x_995_; size_t v___x_996_; size_t v___x_997_; size_t v___x_998_; size_t v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; 
v_buckets_986_ = lean_ctor_get(v_m_984_, 1);
v___x_987_ = lean_array_get_size(v_buckets_986_);
v___x_988_ = l_Lean_instHashableFVarId_hash(v_a_985_);
v___x_989_ = 32ULL;
v___x_990_ = lean_uint64_shift_right(v___x_988_, v___x_989_);
v_fold_991_ = lean_uint64_xor(v___x_988_, v___x_990_);
v___x_992_ = 16ULL;
v___x_993_ = lean_uint64_shift_right(v_fold_991_, v___x_992_);
v___x_994_ = lean_uint64_xor(v_fold_991_, v___x_993_);
v___x_995_ = lean_uint64_to_usize(v___x_994_);
v___x_996_ = lean_usize_of_nat(v___x_987_);
v___x_997_ = ((size_t)1ULL);
v___x_998_ = lean_usize_sub(v___x_996_, v___x_997_);
v___x_999_ = lean_usize_land(v___x_995_, v___x_998_);
v___x_1000_ = lean_array_uget_borrowed(v_buckets_986_, v___x_999_);
v___x_1001_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0(v_a_985_, v___x_1000_);
return v___x_1001_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0___boxed(lean_object* v_m_1002_, lean_object* v_a_1003_){
_start:
{
lean_object* v_res_1004_; 
v_res_1004_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_m_1002_, v_a_1003_);
lean_dec(v_a_1003_);
lean_dec_ref(v_m_1002_);
return v_res_1004_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(lean_object* v_index_1005_, lean_object* v_x_1006_, lean_object* v_x_1007_){
_start:
{
lean_object* v_fst_1008_; lean_object* v_fst_1009_; lean_object* v_varPos_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; uint8_t v___x_1013_; 
v_fst_1008_ = lean_ctor_get(v_x_1006_, 0);
v_fst_1009_ = lean_ctor_get(v_x_1007_, 0);
v_varPos_1010_ = lean_ctor_get(v_index_1005_, 0);
v___x_1011_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_1010_, v_fst_1008_);
v___x_1012_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_1010_, v_fst_1009_);
v___x_1013_ = lean_nat_dec_lt(v___x_1011_, v___x_1012_);
lean_dec(v___x_1012_);
lean_dec(v___x_1011_);
return v___x_1013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0___boxed(lean_object* v_index_1014_, lean_object* v_x_1015_, lean_object* v_x_1016_){
_start:
{
uint8_t v_res_1017_; lean_object* v_r_1018_; 
v_res_1017_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(v_index_1014_, v_x_1015_, v_x_1016_);
lean_dec_ref(v_x_1016_);
lean_dec_ref(v_x_1015_);
lean_dec_ref(v_index_1014_);
v_r_1018_ = lean_box(v_res_1017_);
return v_r_1018_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(lean_object* v_index_1019_, lean_object* v_as_1020_, size_t v_lo_1021_, size_t v_hi_1022_, size_t v_i_1023_, size_t v_k_1024_){
_start:
{
uint8_t v___x_1025_; 
v___x_1025_ = lean_usize_dec_lt(v_k_1024_, v_hi_1022_);
if (v___x_1025_ == 0)
{
uint8_t v___x_1026_; 
v___x_1026_ = lean_usize_dec_eq(v_lo_1021_, v_hi_1022_);
if (v___x_1026_ == 0)
{
lean_object* v_as_1027_; uint8_t v___x_1028_; 
v_as_1027_ = lean_array_uswap(v_as_1020_, v_i_1023_, v_hi_1022_);
v___x_1028_ = lean_usize_dec_le(v_hi_1022_, v_i_1023_);
if (v___x_1028_ == 0)
{
lean_object* v___x_1029_; size_t v___x_1030_; size_t v___x_1031_; 
v___x_1029_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1019_, v_as_1027_, v_lo_1021_, v_i_1023_, v_lo_1021_, v_lo_1021_);
v___x_1030_ = ((size_t)1ULL);
v___x_1031_ = lean_usize_add(v_i_1023_, v___x_1030_);
v_as_1020_ = v___x_1029_;
v_lo_1021_ = v___x_1031_;
v_i_1023_ = v___x_1031_;
v_k_1024_ = v___x_1031_;
goto _start;
}
else
{
return v_as_1027_;
}
}
else
{
return v_as_1020_;
}
}
else
{
lean_object* v___y_1034_; uint8_t v___x_1046_; 
v___x_1046_ = lean_usize_dec_eq(v_k_1024_, v_lo_1021_);
if (v___x_1046_ == 0)
{
v___y_1034_ = v_as_1020_;
goto v___jp_1033_;
}
else
{
size_t v___x_1047_; size_t v___x_1048_; size_t v___x_1049_; size_t v_mid_1050_; lean_object* v___y_1052_; lean_object* v___y_1058_; lean_object* v___x_1063_; lean_object* v___x_1064_; uint8_t v___x_1065_; 
v___x_1047_ = lean_usize_sub(v_hi_1022_, v_lo_1021_);
v___x_1048_ = ((size_t)1ULL);
v___x_1049_ = lean_usize_shift_right(v___x_1047_, v___x_1048_);
v_mid_1050_ = lean_usize_add(v_lo_1021_, v___x_1049_);
v___x_1063_ = lean_array_uget_borrowed(v_as_1020_, v_mid_1050_);
v___x_1064_ = lean_array_uget_borrowed(v_as_1020_, v_lo_1021_);
v___x_1065_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(v_index_1019_, v___x_1063_, v___x_1064_);
if (v___x_1065_ == 0)
{
v___y_1058_ = v_as_1020_;
goto v___jp_1057_;
}
else
{
lean_object* v___x_1066_; 
v___x_1066_ = lean_array_uswap(v_as_1020_, v_lo_1021_, v_mid_1050_);
v___y_1058_ = v___x_1066_;
goto v___jp_1057_;
}
v___jp_1051_:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; uint8_t v___x_1055_; 
v___x_1053_ = lean_array_uget_borrowed(v___y_1052_, v_mid_1050_);
v___x_1054_ = lean_array_uget_borrowed(v___y_1052_, v_hi_1022_);
v___x_1055_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(v_index_1019_, v___x_1053_, v___x_1054_);
if (v___x_1055_ == 0)
{
v___y_1034_ = v___y_1052_;
goto v___jp_1033_;
}
else
{
lean_object* v___x_1056_; 
v___x_1056_ = lean_array_uswap(v___y_1052_, v_mid_1050_, v_hi_1022_);
v___y_1034_ = v___x_1056_;
goto v___jp_1033_;
}
}
v___jp_1057_:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; uint8_t v___x_1061_; 
v___x_1059_ = lean_array_uget_borrowed(v___y_1058_, v_hi_1022_);
v___x_1060_ = lean_array_uget_borrowed(v___y_1058_, v_lo_1021_);
v___x_1061_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(v_index_1019_, v___x_1059_, v___x_1060_);
if (v___x_1061_ == 0)
{
v___y_1052_ = v___y_1058_;
goto v___jp_1051_;
}
else
{
lean_object* v___x_1062_; 
v___x_1062_ = lean_array_uswap(v___y_1058_, v_lo_1021_, v_hi_1022_);
v___y_1052_ = v___x_1062_;
goto v___jp_1051_;
}
}
}
v___jp_1033_:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; uint8_t v___x_1037_; 
v___x_1035_ = lean_array_uget_borrowed(v___y_1034_, v_k_1024_);
v___x_1036_ = lean_array_uget_borrowed(v___y_1034_, v_hi_1022_);
v___x_1037_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0(v_index_1019_, v___x_1035_, v___x_1036_);
if (v___x_1037_ == 0)
{
size_t v___x_1038_; size_t v___x_1039_; 
v___x_1038_ = ((size_t)1ULL);
v___x_1039_ = lean_usize_add(v_k_1024_, v___x_1038_);
v_as_1020_ = v___y_1034_;
v_k_1024_ = v___x_1039_;
goto _start;
}
else
{
lean_object* v___x_1041_; size_t v___x_1042_; size_t v___x_1043_; size_t v___x_1044_; 
v___x_1041_ = lean_array_uswap(v___y_1034_, v_i_1023_, v_k_1024_);
v___x_1042_ = ((size_t)1ULL);
v___x_1043_ = lean_usize_add(v_i_1023_, v___x_1042_);
v___x_1044_ = lean_usize_add(v_k_1024_, v___x_1042_);
v_as_1020_ = v___x_1041_;
v_i_1023_ = v___x_1043_;
v_k_1024_ = v___x_1044_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___boxed(lean_object* v_index_1067_, lean_object* v_as_1068_, lean_object* v_lo_1069_, lean_object* v_hi_1070_, lean_object* v_i_1071_, lean_object* v_k_1072_){
_start:
{
size_t v_lo_boxed_1073_; size_t v_hi_boxed_1074_; size_t v_i_boxed_1075_; size_t v_k_boxed_1076_; lean_object* v_res_1077_; 
v_lo_boxed_1073_ = lean_unbox_usize(v_lo_1069_);
lean_dec(v_lo_1069_);
v_hi_boxed_1074_ = lean_unbox_usize(v_hi_1070_);
lean_dec(v_hi_1070_);
v_i_boxed_1075_ = lean_unbox_usize(v_i_1071_);
lean_dec(v_i_1071_);
v_k_boxed_1076_ = lean_unbox_usize(v_k_1072_);
lean_dec(v_k_1072_);
v_res_1077_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1067_, v_as_1068_, v_lo_boxed_1073_, v_hi_boxed_1074_, v_i_boxed_1075_, v_k_boxed_1076_);
lean_dec_ref(v_index_1067_);
return v_res_1077_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(lean_object* v_index_1078_, lean_object* v_tests_1079_){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; uint8_t v___x_1082_; 
v___x_1080_ = lean_array_get_size(v_tests_1079_);
v___x_1081_ = lean_unsigned_to_nat(0u);
v___x_1082_ = lean_nat_dec_eq(v___x_1080_, v___x_1081_);
if (v___x_1082_ == 0)
{
lean_object* v___f_1083_; lean_object* v___y_1085_; lean_object* v___y_1086_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___y_1097_; uint8_t v___x_1099_; 
lean_inc_ref(v_index_1078_);
v___f_1083_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1083_, 0, v_index_1078_);
v___x_1094_ = lean_unsigned_to_nat(1u);
v___x_1095_ = lean_nat_sub(v___x_1080_, v___x_1094_);
v___x_1099_ = lean_nat_dec_le(v___x_1081_, v___x_1095_);
if (v___x_1099_ == 0)
{
lean_inc(v___x_1095_);
v___y_1097_ = v___x_1095_;
goto v___jp_1096_;
}
else
{
v___y_1097_ = v___x_1081_;
goto v___jp_1096_;
}
v___jp_1084_:
{
size_t v___x_1087_; lean_object* v___x_1088_; uint8_t v___x_1089_; 
v___x_1087_ = lean_usize_of_nat(v___x_1080_);
v___x_1088_ = lean_usize_to_nat(v___x_1087_);
v___x_1089_ = lean_nat_dec_eq(v___x_1088_, v___x_1080_);
lean_dec(v___x_1088_);
if (v___x_1089_ == 0)
{
lean_object* v___x_1090_; 
lean_dec_ref(v_index_1078_);
v___x_1090_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1083_, v___x_1080_, v_tests_1079_, v___y_1085_, v___y_1086_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1086_);
return v___x_1090_;
}
else
{
size_t v_lo_1091_; size_t v_hi_1092_; lean_object* v___x_1093_; 
lean_dec_ref(v___f_1083_);
v_lo_1091_ = lean_usize_of_nat(v___y_1085_);
lean_dec(v___y_1085_);
v_hi_1092_ = lean_usize_of_nat(v___y_1086_);
lean_dec(v___y_1086_);
v___x_1093_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1078_, v_tests_1079_, v_lo_1091_, v_hi_1092_, v_lo_1091_, v_lo_1091_);
lean_dec_ref(v_index_1078_);
return v___x_1093_;
}
}
v___jp_1096_:
{
uint8_t v___x_1098_; 
v___x_1098_ = lean_nat_dec_le(v___y_1097_, v___x_1095_);
if (v___x_1098_ == 0)
{
lean_dec(v___x_1095_);
lean_inc(v___y_1097_);
v___y_1085_ = v___y_1097_;
v___y_1086_ = v___y_1097_;
goto v___jp_1084_;
}
else
{
v___y_1085_ = v___y_1097_;
v___y_1086_ = v___x_1095_;
goto v___jp_1084_;
}
}
}
else
{
lean_dec_ref(v_index_1078_);
return v_tests_1079_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1(lean_object* v_index_1100_, lean_object* v_n_1101_, lean_object* v_as_1102_, size_t v_lo_1103_, size_t v_hi_1104_, size_t v_i_1105_, size_t v_k_1106_, lean_object* v_hli_1107_, lean_object* v_hik_1108_, lean_object* v_hkh_1109_, lean_object* v_hhn_1110_){
_start:
{
lean_object* v___x_1111_; 
v___x_1111_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1100_, v_as_1102_, v_lo_1103_, v_hi_1104_, v_i_1105_, v_k_1106_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___boxed(lean_object* v_index_1112_, lean_object* v_n_1113_, lean_object* v_as_1114_, lean_object* v_lo_1115_, lean_object* v_hi_1116_, lean_object* v_i_1117_, lean_object* v_k_1118_, lean_object* v_hli_1119_, lean_object* v_hik_1120_, lean_object* v_hkh_1121_, lean_object* v_hhn_1122_){
_start:
{
size_t v_lo_boxed_1123_; size_t v_hi_boxed_1124_; size_t v_i_boxed_1125_; size_t v_k_boxed_1126_; lean_object* v_res_1127_; 
v_lo_boxed_1123_ = lean_unbox_usize(v_lo_1115_);
lean_dec(v_lo_1115_);
v_hi_boxed_1124_ = lean_unbox_usize(v_hi_1116_);
lean_dec(v_hi_1116_);
v_i_boxed_1125_ = lean_unbox_usize(v_i_1117_);
lean_dec(v_i_1117_);
v_k_boxed_1126_ = lean_unbox_usize(v_k_1118_);
lean_dec(v_k_1118_);
v_res_1127_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1(v_index_1112_, v_n_1113_, v_as_1114_, v_lo_boxed_1123_, v_hi_boxed_1124_, v_i_boxed_1125_, v_k_boxed_1126_, v_hli_1119_, v_hik_1120_, v_hkh_1121_, v_hhn_1122_);
lean_dec(v_n_1113_);
lean_dec_ref(v_index_1112_);
return v_res_1127_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(lean_object* v_a_1128_, lean_object* v_b_1129_, lean_object* v_x_1130_){
_start:
{
if (!lean_is_scalar(v_x_1130_))
{
lean_object* v_key_1131_; lean_object* v_value_1132_; lean_object* v_tail_1133_; lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1149_; 
v_key_1131_ = lean_ctor_get(v_x_1130_, 0);
v_value_1132_ = lean_ctor_get(v_x_1130_, 1);
v_tail_1133_ = lean_ctor_get(v_x_1130_, 2);
v_isSharedCheck_1149_ = !lean_is_exclusive(v_x_1130_);
if (v_isSharedCheck_1149_ == 0)
{
v___x_1135_ = v_x_1130_;
v_isShared_1136_ = v_isSharedCheck_1149_;
goto v_resetjp_1134_;
}
else
{
lean_inc(v_tail_1133_);
lean_inc(v_value_1132_);
lean_inc(v_key_1131_);
lean_dec(v_x_1130_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1149_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v_fst_1142_; lean_object* v_snd_1143_; lean_object* v_fst_1144_; lean_object* v_snd_1145_; uint8_t v___x_1146_; 
v_fst_1142_ = lean_ctor_get(v_key_1131_, 0);
v_snd_1143_ = lean_ctor_get(v_key_1131_, 1);
v_fst_1144_ = lean_ctor_get(v_a_1128_, 0);
v_snd_1145_ = lean_ctor_get(v_a_1128_, 1);
v___x_1146_ = l_Lean_instBEqFVarId_beq(v_fst_1142_, v_fst_1144_);
if (v___x_1146_ == 0)
{
goto v___jp_1137_;
}
else
{
uint8_t v___x_1147_; 
v___x_1147_ = lean_expr_eqv(v_snd_1143_, v_snd_1145_);
if (v___x_1147_ == 0)
{
goto v___jp_1137_;
}
else
{
lean_object* v___x_1148_; 
lean_del_object(v___x_1135_);
lean_dec(v_value_1132_);
lean_dec(v_key_1131_);
v___x_1148_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1148_, 0, v_a_1128_);
lean_ctor_set(v___x_1148_, 1, v_b_1129_);
lean_ctor_set(v___x_1148_, 2, v_tail_1133_);
return v___x_1148_;
}
}
v___jp_1137_:
{
lean_object* v___x_1138_; lean_object* v___x_1140_; 
v___x_1138_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1128_, v_b_1129_, v_tail_1133_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 2, v___x_1138_);
v___x_1140_ = v___x_1135_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v_key_1131_);
lean_ctor_set(v_reuseFailAlloc_1141_, 1, v_value_1132_);
lean_ctor_set(v_reuseFailAlloc_1141_, 2, v___x_1138_);
v___x_1140_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
return v___x_1140_;
}
}
}
}
else
{
lean_dec(v_b_1129_);
lean_dec_ref(v_a_1128_);
return v_x_1130_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(lean_object* v_x_1150_, lean_object* v_x_1151_){
_start:
{
if (!lean_is_scalar(v_x_1151_))
{
lean_object* v_key_1152_; lean_object* v_value_1153_; lean_object* v_tail_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1181_; 
v_key_1152_ = lean_ctor_get(v_x_1151_, 0);
v_value_1153_ = lean_ctor_get(v_x_1151_, 1);
v_tail_1154_ = lean_ctor_get(v_x_1151_, 2);
v_isSharedCheck_1181_ = !lean_is_exclusive(v_x_1151_);
if (v_isSharedCheck_1181_ == 0)
{
v___x_1156_ = v_x_1151_;
v_isShared_1157_ = v_isSharedCheck_1181_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_tail_1154_);
lean_inc(v_value_1153_);
lean_inc(v_key_1152_);
lean_dec(v_x_1151_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1181_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v_fst_1158_; lean_object* v_snd_1159_; lean_object* v___x_1160_; uint64_t v___x_1161_; uint64_t v___x_1162_; uint64_t v___x_1163_; uint64_t v___x_1164_; uint64_t v___x_1165_; uint64_t v_fold_1166_; uint64_t v___x_1167_; uint64_t v___x_1168_; uint64_t v___x_1169_; size_t v___x_1170_; size_t v___x_1171_; size_t v___x_1172_; size_t v___x_1173_; size_t v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1177_; 
v_fst_1158_ = lean_ctor_get(v_key_1152_, 0);
v_snd_1159_ = lean_ctor_get(v_key_1152_, 1);
v___x_1160_ = lean_array_get_size(v_x_1150_);
v___x_1161_ = l_Lean_instHashableFVarId_hash(v_fst_1158_);
v___x_1162_ = l_Lean_Expr_hash(v_snd_1159_);
v___x_1163_ = lean_uint64_mix_hash(v___x_1161_, v___x_1162_);
v___x_1164_ = 32ULL;
v___x_1165_ = lean_uint64_shift_right(v___x_1163_, v___x_1164_);
v_fold_1166_ = lean_uint64_xor(v___x_1163_, v___x_1165_);
v___x_1167_ = 16ULL;
v___x_1168_ = lean_uint64_shift_right(v_fold_1166_, v___x_1167_);
v___x_1169_ = lean_uint64_xor(v_fold_1166_, v___x_1168_);
v___x_1170_ = lean_uint64_to_usize(v___x_1169_);
v___x_1171_ = lean_usize_of_nat(v___x_1160_);
v___x_1172_ = ((size_t)1ULL);
v___x_1173_ = lean_usize_sub(v___x_1171_, v___x_1172_);
v___x_1174_ = lean_usize_land(v___x_1170_, v___x_1173_);
v___x_1175_ = lean_array_uget_borrowed(v_x_1150_, v___x_1174_);
lean_inc(v___x_1175_);
if (v_isShared_1157_ == 0)
{
lean_ctor_set(v___x_1156_, 2, v___x_1175_);
v___x_1177_ = v___x_1156_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v_key_1152_);
lean_ctor_set(v_reuseFailAlloc_1180_, 1, v_value_1153_);
lean_ctor_set(v_reuseFailAlloc_1180_, 2, v___x_1175_);
v___x_1177_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
lean_object* v___x_1178_; 
v___x_1178_ = lean_array_uset(v_x_1150_, v___x_1174_, v___x_1177_);
v_x_1150_ = v___x_1178_;
v_x_1151_ = v_tail_1154_;
goto _start;
}
}
}
else
{
return v_x_1150_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(lean_object* v_i_1182_, lean_object* v_source_1183_, lean_object* v_target_1184_){
_start:
{
lean_object* v___x_1185_; uint8_t v___x_1186_; 
v___x_1185_ = lean_array_get_size(v_source_1183_);
v___x_1186_ = lean_nat_dec_lt(v_i_1182_, v___x_1185_);
if (v___x_1186_ == 0)
{
lean_dec_ref(v_source_1183_);
lean_dec(v_i_1182_);
return v_target_1184_;
}
else
{
lean_object* v_xs_1187_; lean_object* v_es_1188_; lean_object* v___x_1189_; lean_object* v_source_1190_; lean_object* v_target_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; 
v_xs_1187_ = lean_ensure_exclusive_array(v_source_1183_);
v_es_1188_ = lean_array_fget_borrowed(v_xs_1187_, v_i_1182_);
v___x_1189_ = lean_box(0);
v_source_1190_ = lean_array_fset_exclusive_no_dec(v_xs_1187_, v_i_1182_, v___x_1189_);
v_target_1191_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(v_target_1184_, v_es_1188_);
v___x_1192_ = lean_unsigned_to_nat(1u);
v___x_1193_ = lean_nat_add(v_i_1182_, v___x_1192_);
lean_dec(v_i_1182_);
v_i_1182_ = v___x_1193_;
v_source_1183_ = v_source_1190_;
v_target_1184_ = v_target_1191_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(lean_object* v_data_1195_){
_start:
{
lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v_nbuckets_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
v___x_1196_ = lean_array_get_size(v_data_1195_);
v___x_1197_ = lean_unsigned_to_nat(2u);
v_nbuckets_1198_ = lean_nat_mul(v___x_1196_, v___x_1197_);
v___x_1199_ = lean_unsigned_to_nat(0u);
v___x_1200_ = lean_box(0);
v___x_1201_ = lean_mk_array(v_nbuckets_1198_, v___x_1200_);
v___x_1202_ = lean_array_propagate_mark(v_data_1195_, v___x_1201_);
v___x_1203_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(v___x_1199_, v_data_1195_, v___x_1202_);
return v___x_1203_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(lean_object* v_a_1204_, lean_object* v_x_1205_){
_start:
{
if (!lean_is_scalar(v_x_1205_))
{
lean_object* v_key_1207_; lean_object* v_tail_1208_; lean_object* v_fst_1209_; lean_object* v_snd_1210_; lean_object* v_fst_1211_; lean_object* v_snd_1212_; uint8_t v___x_1213_; 
v_key_1207_ = lean_ctor_get(v_x_1205_, 0);
v_tail_1208_ = lean_ctor_get(v_x_1205_, 2);
v_fst_1209_ = lean_ctor_get(v_key_1207_, 0);
v_snd_1210_ = lean_ctor_get(v_key_1207_, 1);
v_fst_1211_ = lean_ctor_get(v_a_1204_, 0);
v_snd_1212_ = lean_ctor_get(v_a_1204_, 1);
v___x_1213_ = l_Lean_instBEqFVarId_beq(v_fst_1209_, v_fst_1211_);
if (v___x_1213_ == 0)
{
v_x_1205_ = v_tail_1208_;
goto _start;
}
else
{
uint8_t v___x_1215_; 
v___x_1215_ = lean_expr_eqv(v_snd_1210_, v_snd_1212_);
if (v___x_1215_ == 0)
{
v_x_1205_ = v_tail_1208_;
goto _start;
}
else
{
return v___x_1215_;
}
}
}
else
{
uint8_t v___x_1206_; 
v___x_1206_ = 0;
return v___x_1206_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg___boxed(lean_object* v_a_1217_, lean_object* v_x_1218_){
_start:
{
uint8_t v_res_1219_; lean_object* v_r_1220_; 
v_res_1219_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1217_, v_x_1218_);
lean_dec(v_x_1218_);
lean_dec_ref(v_a_1217_);
v_r_1220_ = lean_box(v_res_1219_);
return v_r_1220_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(lean_object* v_m_1221_, lean_object* v_a_1222_, lean_object* v_b_1223_){
_start:
{
lean_object* v_size_1224_; lean_object* v_buckets_1225_; lean_object* v___x_1227_; uint8_t v_isShared_1228_; uint8_t v_isSharedCheck_1272_; 
v_size_1224_ = lean_ctor_get(v_m_1221_, 0);
v_buckets_1225_ = lean_ctor_get(v_m_1221_, 1);
v_isSharedCheck_1272_ = !lean_is_exclusive(v_m_1221_);
if (v_isSharedCheck_1272_ == 0)
{
v___x_1227_ = v_m_1221_;
v_isShared_1228_ = v_isSharedCheck_1272_;
goto v_resetjp_1226_;
}
else
{
lean_inc(v_buckets_1225_);
lean_inc(v_size_1224_);
lean_dec(v_m_1221_);
v___x_1227_ = lean_box(0);
v_isShared_1228_ = v_isSharedCheck_1272_;
goto v_resetjp_1226_;
}
v_resetjp_1226_:
{
lean_object* v_fst_1229_; lean_object* v_snd_1230_; lean_object* v___x_1231_; uint64_t v___x_1232_; uint64_t v___x_1233_; uint64_t v___x_1234_; uint64_t v___x_1235_; uint64_t v___x_1236_; uint64_t v_fold_1237_; uint64_t v___x_1238_; uint64_t v___x_1239_; uint64_t v___x_1240_; size_t v___x_1241_; size_t v___x_1242_; size_t v___x_1243_; size_t v___x_1244_; size_t v___x_1245_; lean_object* v_bkt_1246_; uint8_t v___x_1247_; 
v_fst_1229_ = lean_ctor_get(v_a_1222_, 0);
v_snd_1230_ = lean_ctor_get(v_a_1222_, 1);
v___x_1231_ = lean_array_get_size(v_buckets_1225_);
v___x_1232_ = l_Lean_instHashableFVarId_hash(v_fst_1229_);
v___x_1233_ = l_Lean_Expr_hash(v_snd_1230_);
v___x_1234_ = lean_uint64_mix_hash(v___x_1232_, v___x_1233_);
v___x_1235_ = 32ULL;
v___x_1236_ = lean_uint64_shift_right(v___x_1234_, v___x_1235_);
v_fold_1237_ = lean_uint64_xor(v___x_1234_, v___x_1236_);
v___x_1238_ = 16ULL;
v___x_1239_ = lean_uint64_shift_right(v_fold_1237_, v___x_1238_);
v___x_1240_ = lean_uint64_xor(v_fold_1237_, v___x_1239_);
v___x_1241_ = lean_uint64_to_usize(v___x_1240_);
v___x_1242_ = lean_usize_of_nat(v___x_1231_);
v___x_1243_ = ((size_t)1ULL);
v___x_1244_ = lean_usize_sub(v___x_1242_, v___x_1243_);
v___x_1245_ = lean_usize_land(v___x_1241_, v___x_1244_);
v_bkt_1246_ = lean_array_uget_borrowed(v_buckets_1225_, v___x_1245_);
v___x_1247_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1222_, v_bkt_1246_);
if (v___x_1247_ == 0)
{
lean_object* v___x_1248_; lean_object* v_size_x27_1249_; lean_object* v___x_1250_; lean_object* v_buckets_x27_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; 
v___x_1248_ = lean_unsigned_to_nat(1u);
v_size_x27_1249_ = lean_nat_add(v_size_1224_, v___x_1248_);
lean_dec(v_size_1224_);
lean_inc(v_bkt_1246_);
v___x_1250_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1250_, 0, v_a_1222_);
lean_ctor_set(v___x_1250_, 1, v_b_1223_);
lean_ctor_set(v___x_1250_, 2, v_bkt_1246_);
v_buckets_x27_1251_ = lean_array_uset(v_buckets_1225_, v___x_1245_, v___x_1250_);
v___x_1252_ = lean_unsigned_to_nat(4u);
v___x_1253_ = lean_nat_mul(v_size_x27_1249_, v___x_1252_);
v___x_1254_ = lean_unsigned_to_nat(3u);
v___x_1255_ = lean_nat_div(v___x_1253_, v___x_1254_);
lean_dec(v___x_1253_);
v___x_1256_ = lean_array_get_size(v_buckets_x27_1251_);
v___x_1257_ = lean_nat_dec_le(v___x_1255_, v___x_1256_);
lean_dec(v___x_1255_);
if (v___x_1257_ == 0)
{
lean_object* v_val_1258_; lean_object* v___x_1260_; 
v_val_1258_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(v_buckets_x27_1251_);
if (v_isShared_1228_ == 0)
{
lean_ctor_set(v___x_1227_, 1, v_val_1258_);
lean_ctor_set(v___x_1227_, 0, v_size_x27_1249_);
v___x_1260_ = v___x_1227_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v_size_x27_1249_);
lean_ctor_set(v_reuseFailAlloc_1261_, 1, v_val_1258_);
v___x_1260_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
return v___x_1260_;
}
}
else
{
lean_object* v___x_1263_; 
if (v_isShared_1228_ == 0)
{
lean_ctor_set(v___x_1227_, 1, v_buckets_x27_1251_);
lean_ctor_set(v___x_1227_, 0, v_size_x27_1249_);
v___x_1263_ = v___x_1227_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v_size_x27_1249_);
lean_ctor_set(v_reuseFailAlloc_1264_, 1, v_buckets_x27_1251_);
v___x_1263_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
return v___x_1263_;
}
}
}
else
{
lean_object* v___x_1265_; lean_object* v_buckets_x27_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1270_; 
lean_inc(v_bkt_1246_);
v___x_1265_ = lean_box(0);
v_buckets_x27_1266_ = lean_array_uset(v_buckets_1225_, v___x_1245_, v___x_1265_);
v___x_1267_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1222_, v_b_1223_, v_bkt_1246_);
v___x_1268_ = lean_array_uset(v_buckets_x27_1266_, v___x_1245_, v___x_1267_);
if (v_isShared_1228_ == 0)
{
lean_ctor_set(v___x_1227_, 1, v___x_1268_);
v___x_1270_ = v___x_1227_;
goto v_reusejp_1269_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v_size_1224_);
lean_ctor_set(v_reuseFailAlloc_1271_, 1, v___x_1268_);
v___x_1270_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1269_;
}
v_reusejp_1269_:
{
return v___x_1270_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(lean_object* v_a_1273_, lean_object* v_x_1274_){
_start:
{
if (!lean_is_scalar(v_x_1274_))
{
lean_object* v_key_1276_; lean_object* v_value_1277_; lean_object* v_tail_1278_; lean_object* v_fst_1279_; lean_object* v_snd_1280_; lean_object* v_fst_1281_; lean_object* v_snd_1282_; uint8_t v___x_1283_; 
v_key_1276_ = lean_ctor_get(v_x_1274_, 0);
v_value_1277_ = lean_ctor_get(v_x_1274_, 1);
v_tail_1278_ = lean_ctor_get(v_x_1274_, 2);
v_fst_1279_ = lean_ctor_get(v_key_1276_, 0);
v_snd_1280_ = lean_ctor_get(v_key_1276_, 1);
v_fst_1281_ = lean_ctor_get(v_a_1273_, 0);
v_snd_1282_ = lean_ctor_get(v_a_1273_, 1);
v___x_1283_ = l_Lean_instBEqFVarId_beq(v_fst_1279_, v_fst_1281_);
if (v___x_1283_ == 0)
{
v_x_1274_ = v_tail_1278_;
goto _start;
}
else
{
uint8_t v___x_1285_; 
v___x_1285_ = lean_expr_eqv(v_snd_1280_, v_snd_1282_);
if (v___x_1285_ == 0)
{
v_x_1274_ = v_tail_1278_;
goto _start;
}
else
{
lean_object* v___x_1287_; 
lean_inc(v_value_1277_);
v___x_1287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1287_, 0, v_value_1277_);
return v___x_1287_;
}
}
}
else
{
lean_object* v___x_1275_; 
v___x_1275_ = lean_box(0);
return v___x_1275_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg___boxed(lean_object* v_a_1288_, lean_object* v_x_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1288_, v_x_1289_);
lean_dec(v_x_1289_);
lean_dec_ref(v_a_1288_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(lean_object* v_m_1291_, lean_object* v_a_1292_){
_start:
{
lean_object* v_buckets_1293_; lean_object* v_fst_1294_; lean_object* v_snd_1295_; lean_object* v___x_1296_; uint64_t v___x_1297_; uint64_t v___x_1298_; uint64_t v___x_1299_; uint64_t v___x_1300_; uint64_t v___x_1301_; uint64_t v_fold_1302_; uint64_t v___x_1303_; uint64_t v___x_1304_; uint64_t v___x_1305_; size_t v___x_1306_; size_t v___x_1307_; size_t v___x_1308_; size_t v___x_1309_; size_t v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; 
v_buckets_1293_ = lean_ctor_get(v_m_1291_, 1);
v_fst_1294_ = lean_ctor_get(v_a_1292_, 0);
v_snd_1295_ = lean_ctor_get(v_a_1292_, 1);
v___x_1296_ = lean_array_get_size(v_buckets_1293_);
v___x_1297_ = l_Lean_instHashableFVarId_hash(v_fst_1294_);
v___x_1298_ = l_Lean_Expr_hash(v_snd_1295_);
v___x_1299_ = lean_uint64_mix_hash(v___x_1297_, v___x_1298_);
v___x_1300_ = 32ULL;
v___x_1301_ = lean_uint64_shift_right(v___x_1299_, v___x_1300_);
v_fold_1302_ = lean_uint64_xor(v___x_1299_, v___x_1301_);
v___x_1303_ = 16ULL;
v___x_1304_ = lean_uint64_shift_right(v_fold_1302_, v___x_1303_);
v___x_1305_ = lean_uint64_xor(v_fold_1302_, v___x_1304_);
v___x_1306_ = lean_uint64_to_usize(v___x_1305_);
v___x_1307_ = lean_usize_of_nat(v___x_1296_);
v___x_1308_ = ((size_t)1ULL);
v___x_1309_ = lean_usize_sub(v___x_1307_, v___x_1308_);
v___x_1310_ = lean_usize_land(v___x_1306_, v___x_1309_);
v___x_1311_ = lean_array_uget_borrowed(v_buckets_1293_, v___x_1310_);
v___x_1312_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1292_, v___x_1311_);
return v___x_1312_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg___boxed(lean_object* v_m_1313_, lean_object* v_a_1314_){
_start:
{
lean_object* v_res_1315_; 
v_res_1315_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_m_1313_, v_a_1314_);
lean_dec_ref(v_a_1314_);
lean_dec_ref(v_m_1313_);
return v_res_1315_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(lean_object* v_as_1316_, size_t v_sz_1317_, size_t v_i_1318_, lean_object* v_b_1319_){
_start:
{
lean_object* v_a_1321_; uint8_t v___x_1325_; 
v___x_1325_ = lean_usize_dec_lt(v_i_1318_, v_sz_1317_);
if (v___x_1325_ == 0)
{
return v_b_1319_;
}
else
{
lean_object* v_fst_1326_; lean_object* v_snd_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1363_; 
v_fst_1326_ = lean_ctor_get(v_b_1319_, 0);
v_snd_1327_ = lean_ctor_get(v_b_1319_, 1);
v_isSharedCheck_1363_ = !lean_is_exclusive(v_b_1319_);
if (v_isSharedCheck_1363_ == 0)
{
v___x_1329_ = v_b_1319_;
v_isShared_1330_ = v_isSharedCheck_1363_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_snd_1327_);
lean_inc(v_fst_1326_);
lean_dec(v_b_1319_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1363_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v_children_1333_; lean_object* v_a_1334_; lean_object* v___x_1335_; 
v___x_1331_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_1332_ = lean_array_get_borrowed(v___x_1331_, v_fst_1326_, v_snd_1327_);
v_children_1333_ = lean_ctor_get(v___x_1332_, 1);
v_a_1334_ = lean_array_uget_borrowed(v_as_1316_, v_i_1318_);
v___x_1335_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_children_1333_, v_a_1334_);
if (lean_obj_tag(v___x_1335_) == 1)
{
lean_object* v_val_1336_; lean_object* v___x_1338_; 
lean_dec(v_snd_1327_);
v_val_1336_ = lean_ctor_get(v___x_1335_, 0);
lean_inc(v_val_1336_);
lean_dec_ref_known(v___x_1335_, 1);
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 1, v_val_1336_);
v___x_1338_ = v___x_1329_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v_fst_1326_);
lean_ctor_set(v_reuseFailAlloc_1339_, 1, v_val_1336_);
v___x_1338_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
v_a_1321_ = v___x_1338_;
goto v___jp_1320_;
}
}
else
{
lean_object* v___x_1340_; lean_object* v___y_1342_; uint8_t v___x_1348_; 
lean_dec(v___x_1335_);
v___x_1340_ = lean_array_get_size(v_fst_1326_);
v___x_1348_ = lean_nat_dec_lt(v_snd_1327_, v___x_1340_);
if (v___x_1348_ == 0)
{
lean_dec(v_snd_1327_);
v___y_1342_ = v_fst_1326_;
goto v___jp_1341_;
}
else
{
lean_object* v_v_1349_; lean_object* v_hyps_1350_; lean_object* v_children_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1362_; 
v_v_1349_ = lean_array_fget(v_fst_1326_, v_snd_1327_);
v_hyps_1350_ = lean_ctor_get(v_v_1349_, 0);
v_children_1351_ = lean_ctor_get(v_v_1349_, 1);
v_isSharedCheck_1362_ = !lean_is_exclusive(v_v_1349_);
if (v_isSharedCheck_1362_ == 0)
{
v___x_1353_ = v_v_1349_;
v_isShared_1354_ = v_isSharedCheck_1362_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_children_1351_);
lean_inc(v_hyps_1350_);
lean_dec(v_v_1349_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1362_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v___x_1355_; lean_object* v_xs_x27_1356_; lean_object* v___x_1357_; lean_object* v___x_1359_; 
v___x_1355_ = lean_box(0);
v_xs_x27_1356_ = lean_array_fset(v_fst_1326_, v_snd_1327_, v___x_1355_);
lean_inc(v_a_1334_);
v___x_1357_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(v_children_1351_, v_a_1334_, v___x_1340_);
if (v_isShared_1354_ == 0)
{
lean_ctor_set(v___x_1353_, 1, v___x_1357_);
v___x_1359_ = v___x_1353_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1361_; 
v_reuseFailAlloc_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1361_, 0, v_hyps_1350_);
lean_ctor_set(v_reuseFailAlloc_1361_, 1, v___x_1357_);
v___x_1359_ = v_reuseFailAlloc_1361_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
lean_object* v___x_1360_; 
v___x_1360_ = lean_array_fset(v_xs_x27_1356_, v_snd_1327_, v___x_1359_);
lean_dec(v_snd_1327_);
v___y_1342_ = v___x_1360_;
goto v___jp_1341_;
}
}
}
v___jp_1341_:
{
lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1346_; 
v___x_1343_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3);
v___x_1344_ = lean_array_push(v___y_1342_, v___x_1343_);
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 1, v___x_1340_);
lean_ctor_set(v___x_1329_, 0, v___x_1344_);
v___x_1346_ = v___x_1329_;
goto v_reusejp_1345_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v___x_1344_);
lean_ctor_set(v_reuseFailAlloc_1347_, 1, v___x_1340_);
v___x_1346_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1345_;
}
v_reusejp_1345_:
{
v_a_1321_ = v___x_1346_;
goto v___jp_1320_;
}
}
}
}
}
v___jp_1320_:
{
size_t v___x_1322_; size_t v___x_1323_; 
v___x_1322_ = ((size_t)1ULL);
v___x_1323_ = lean_usize_add(v_i_1318_, v___x_1322_);
v_i_1318_ = v___x_1323_;
v_b_1319_ = v_a_1321_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2___boxed(lean_object* v_as_1364_, lean_object* v_sz_1365_, lean_object* v_i_1366_, lean_object* v_b_1367_){
_start:
{
size_t v_sz_boxed_1368_; size_t v_i_boxed_1369_; lean_object* v_res_1370_; 
v_sz_boxed_1368_ = lean_unbox_usize(v_sz_1365_);
lean_dec(v_sz_1365_);
v_i_boxed_1369_ = lean_unbox_usize(v_i_1366_);
lean_dec(v_i_1366_);
v_res_1370_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(v_as_1364_, v_sz_boxed_1368_, v_i_boxed_1369_, v_b_1367_);
lean_dec_ref(v_as_1364_);
return v_res_1370_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(lean_object* v_index_1371_, lean_object* v_fvarId_1372_, lean_object* v_tests_1373_){
_start:
{
lean_object* v_varPos_1374_; lean_object* v_nodes_1375_; lean_object* v_tests_1376_; lean_object* v_i_1377_; lean_object* v___x_1378_; size_t v_sz_1379_; size_t v___x_1380_; lean_object* v___x_1381_; lean_object* v_fst_1382_; lean_object* v_snd_1383_; lean_object* v___x_1385_; uint8_t v_isShared_1386_; uint8_t v_isSharedCheck_1409_; 
v_varPos_1374_ = lean_ctor_get(v_index_1371_, 0);
lean_inc_ref(v_varPos_1374_);
v_nodes_1375_ = lean_ctor_get(v_index_1371_, 1);
lean_inc_ref(v_nodes_1375_);
v_tests_1376_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(v_index_1371_, v_tests_1373_);
v_i_1377_ = lean_unsigned_to_nat(0u);
v___x_1378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1378_, 0, v_nodes_1375_);
lean_ctor_set(v___x_1378_, 1, v_i_1377_);
v_sz_1379_ = lean_array_size(v_tests_1376_);
v___x_1380_ = ((size_t)0ULL);
v___x_1381_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(v_tests_1376_, v_sz_1379_, v___x_1380_, v___x_1378_);
lean_dec_ref(v_tests_1376_);
v_fst_1382_ = lean_ctor_get(v___x_1381_, 0);
v_snd_1383_ = lean_ctor_get(v___x_1381_, 1);
v_isSharedCheck_1409_ = !lean_is_exclusive(v___x_1381_);
if (v_isSharedCheck_1409_ == 0)
{
v___x_1385_ = v___x_1381_;
v_isShared_1386_ = v_isSharedCheck_1409_;
goto v_resetjp_1384_;
}
else
{
lean_inc(v_snd_1383_);
lean_inc(v_fst_1382_);
lean_dec(v___x_1381_);
v___x_1385_ = lean_box(0);
v_isShared_1386_ = v_isSharedCheck_1409_;
goto v_resetjp_1384_;
}
v_resetjp_1384_:
{
lean_object* v___x_1387_; uint8_t v___x_1388_; 
v___x_1387_ = lean_array_get_size(v_fst_1382_);
v___x_1388_ = lean_nat_dec_lt(v_snd_1383_, v___x_1387_);
if (v___x_1388_ == 0)
{
lean_object* v___x_1390_; 
lean_dec(v_snd_1383_);
lean_dec(v_fvarId_1372_);
if (v_isShared_1386_ == 0)
{
lean_ctor_set(v___x_1385_, 1, v_fst_1382_);
lean_ctor_set(v___x_1385_, 0, v_varPos_1374_);
v___x_1390_ = v___x_1385_;
goto v_reusejp_1389_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v_varPos_1374_);
lean_ctor_set(v_reuseFailAlloc_1391_, 1, v_fst_1382_);
v___x_1390_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1389_;
}
v_reusejp_1389_:
{
return v___x_1390_;
}
}
else
{
lean_object* v_v_1392_; lean_object* v_hyps_1393_; lean_object* v_children_1394_; lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1408_; 
v_v_1392_ = lean_array_fget(v_fst_1382_, v_snd_1383_);
v_hyps_1393_ = lean_ctor_get(v_v_1392_, 0);
v_children_1394_ = lean_ctor_get(v_v_1392_, 1);
v_isSharedCheck_1408_ = !lean_is_exclusive(v_v_1392_);
if (v_isSharedCheck_1408_ == 0)
{
v___x_1396_ = v_v_1392_;
v_isShared_1397_ = v_isSharedCheck_1408_;
goto v_resetjp_1395_;
}
else
{
lean_inc(v_children_1394_);
lean_inc(v_hyps_1393_);
lean_dec(v_v_1392_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1408_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1398_; lean_object* v_xs_x27_1399_; lean_object* v___x_1400_; lean_object* v___x_1402_; 
v___x_1398_ = lean_box(0);
v_xs_x27_1399_ = lean_array_fset(v_fst_1382_, v_snd_1383_, v___x_1398_);
v___x_1400_ = lean_array_push(v_hyps_1393_, v_fvarId_1372_);
if (v_isShared_1397_ == 0)
{
lean_ctor_set(v___x_1396_, 0, v___x_1400_);
v___x_1402_ = v___x_1396_;
goto v_reusejp_1401_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v___x_1400_);
lean_ctor_set(v_reuseFailAlloc_1407_, 1, v_children_1394_);
v___x_1402_ = v_reuseFailAlloc_1407_;
goto v_reusejp_1401_;
}
v_reusejp_1401_:
{
lean_object* v___x_1403_; lean_object* v___x_1405_; 
v___x_1403_ = lean_array_fset(v_xs_x27_1399_, v_snd_1383_, v___x_1402_);
lean_dec(v_snd_1383_);
if (v_isShared_1386_ == 0)
{
lean_ctor_set(v___x_1385_, 1, v___x_1403_);
lean_ctor_set(v___x_1385_, 0, v_varPos_1374_);
v___x_1405_ = v___x_1385_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1406_; 
v_reuseFailAlloc_1406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1406_, 0, v_varPos_1374_);
lean_ctor_set(v_reuseFailAlloc_1406_, 1, v___x_1403_);
v___x_1405_ = v_reuseFailAlloc_1406_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
return v___x_1405_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0(lean_object* v_00_u03b2_1410_, lean_object* v_m_1411_, lean_object* v_a_1412_){
_start:
{
lean_object* v___x_1413_; 
v___x_1413_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_m_1411_, v_a_1412_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___boxed(lean_object* v_00_u03b2_1414_, lean_object* v_m_1415_, lean_object* v_a_1416_){
_start:
{
lean_object* v_res_1417_; 
v_res_1417_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0(v_00_u03b2_1414_, v_m_1415_, v_a_1416_);
lean_dec_ref(v_a_1416_);
lean_dec_ref(v_m_1415_);
return v_res_1417_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1(lean_object* v_00_u03b2_1418_, lean_object* v_m_1419_, lean_object* v_a_1420_, lean_object* v_b_1421_){
_start:
{
lean_object* v___x_1422_; 
v___x_1422_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(v_m_1419_, v_a_1420_, v_b_1421_);
return v___x_1422_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0(lean_object* v_00_u03b2_1423_, lean_object* v_a_1424_, lean_object* v_x_1425_){
_start:
{
lean_object* v___x_1426_; 
v___x_1426_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1424_, v_x_1425_);
return v___x_1426_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1427_, lean_object* v_a_1428_, lean_object* v_x_1429_){
_start:
{
lean_object* v_res_1430_; 
v_res_1430_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0(v_00_u03b2_1427_, v_a_1428_, v_x_1429_);
lean_dec(v_x_1429_);
lean_dec_ref(v_a_1428_);
return v_res_1430_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2(lean_object* v_00_u03b2_1431_, lean_object* v_a_1432_, lean_object* v_x_1433_){
_start:
{
uint8_t v___x_1434_; 
v___x_1434_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1432_, v_x_1433_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1435_, lean_object* v_a_1436_, lean_object* v_x_1437_){
_start:
{
uint8_t v_res_1438_; lean_object* v_r_1439_; 
v_res_1438_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2(v_00_u03b2_1435_, v_a_1436_, v_x_1437_);
lean_dec(v_x_1437_);
lean_dec_ref(v_a_1436_);
v_r_1439_ = lean_box(v_res_1438_);
return v_r_1439_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3(lean_object* v_00_u03b2_1440_, lean_object* v_data_1441_){
_start:
{
lean_object* v___x_1442_; 
v___x_1442_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(v_data_1441_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4(lean_object* v_00_u03b2_1443_, lean_object* v_a_1444_, lean_object* v_b_1445_, lean_object* v_x_1446_){
_start:
{
lean_object* v___x_1447_; 
v___x_1447_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1444_, v_b_1445_, v_x_1446_);
return v___x_1447_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_1448_, lean_object* v_i_1449_, lean_object* v_source_1450_, lean_object* v_target_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(v_i_1449_, v_source_1450_, v_target_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_1453_, lean_object* v_x_1454_, lean_object* v_x_1455_){
_start:
{
lean_object* v___x_1456_; 
v___x_1456_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(v_x_1454_, v_x_1455_);
return v___x_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(lean_object* v_e_1457_, lean_object* v___y_1458_){
_start:
{
uint8_t v___x_1460_; 
v___x_1460_ = l_Lean_Expr_hasMVar(v_e_1457_);
if (v___x_1460_ == 0)
{
lean_object* v___x_1461_; 
v___x_1461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1461_, 0, v_e_1457_);
return v___x_1461_;
}
else
{
lean_object* v___x_1462_; lean_object* v_mctx_1463_; lean_object* v___x_1464_; lean_object* v_fst_1465_; lean_object* v_snd_1466_; lean_object* v___x_1467_; lean_object* v_cache_1468_; lean_object* v_zetaDeltaFVarIds_1469_; lean_object* v_postponed_1470_; lean_object* v_diag_1471_; lean_object* v___x_1473_; uint8_t v_isShared_1474_; uint8_t v_isSharedCheck_1480_; 
v___x_1462_ = lean_st_ref_get(v___y_1458_);
v_mctx_1463_ = lean_ctor_get(v___x_1462_, 0);
lean_inc_ref(v_mctx_1463_);
lean_dec(v___x_1462_);
v___x_1464_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1457_, v_mctx_1463_);
v_fst_1465_ = lean_ctor_get(v___x_1464_, 0);
lean_inc(v_fst_1465_);
v_snd_1466_ = lean_ctor_get(v___x_1464_, 1);
lean_inc(v_snd_1466_);
lean_dec_ref(v___x_1464_);
v___x_1467_ = lean_st_ref_take(v___y_1458_);
v_cache_1468_ = lean_ctor_get(v___x_1467_, 1);
v_zetaDeltaFVarIds_1469_ = lean_ctor_get(v___x_1467_, 2);
v_postponed_1470_ = lean_ctor_get(v___x_1467_, 3);
v_diag_1471_ = lean_ctor_get(v___x_1467_, 4);
v_isSharedCheck_1480_ = !lean_is_exclusive(v___x_1467_);
if (v_isSharedCheck_1480_ == 0)
{
lean_object* v_unused_1481_; 
v_unused_1481_ = lean_ctor_get(v___x_1467_, 0);
lean_dec(v_unused_1481_);
v___x_1473_ = v___x_1467_;
v_isShared_1474_ = v_isSharedCheck_1480_;
goto v_resetjp_1472_;
}
else
{
lean_inc(v_diag_1471_);
lean_inc(v_postponed_1470_);
lean_inc(v_zetaDeltaFVarIds_1469_);
lean_inc(v_cache_1468_);
lean_dec(v___x_1467_);
v___x_1473_ = lean_box(0);
v_isShared_1474_ = v_isSharedCheck_1480_;
goto v_resetjp_1472_;
}
v_resetjp_1472_:
{
lean_object* v___x_1476_; 
if (v_isShared_1474_ == 0)
{
lean_ctor_set(v___x_1473_, 0, v_snd_1466_);
v___x_1476_ = v___x_1473_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v_snd_1466_);
lean_ctor_set(v_reuseFailAlloc_1479_, 1, v_cache_1468_);
lean_ctor_set(v_reuseFailAlloc_1479_, 2, v_zetaDeltaFVarIds_1469_);
lean_ctor_set(v_reuseFailAlloc_1479_, 3, v_postponed_1470_);
lean_ctor_set(v_reuseFailAlloc_1479_, 4, v_diag_1471_);
v___x_1476_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1477_ = lean_st_ref_put(v___y_1458_, v___x_1476_);
v___x_1478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1478_, 0, v_fst_1465_);
return v___x_1478_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg___boxed(lean_object* v_e_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_){
_start:
{
lean_object* v_res_1485_; 
v_res_1485_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v_e_1482_, v___y_1483_);
lean_dec(v___y_1483_);
return v_res_1485_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0(lean_object* v_e_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_){
_start:
{
lean_object* v___x_1492_; 
v___x_1492_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v_e_1486_, v___y_1488_);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___boxed(lean_object* v_e_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
lean_object* v_res_1499_; 
v_res_1499_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0(v_e_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_);
lean_dec(v___y_1497_);
lean_dec_ref(v___y_1496_);
lean_dec(v___y_1495_);
lean_dec_ref(v___y_1494_);
return v_res_1499_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(lean_object* v_as_1500_, size_t v_sz_1501_, size_t v_i_1502_, lean_object* v_b_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
uint8_t v___x_1509_; 
v___x_1509_ = lean_usize_dec_lt(v_i_1502_, v_sz_1501_);
if (v___x_1509_ == 0)
{
lean_object* v___x_1510_; 
v___x_1510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1510_, 0, v_b_1503_);
return v___x_1510_;
}
else
{
lean_object* v_snd_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1555_; 
v_snd_1511_ = lean_ctor_get(v_b_1503_, 1);
v_isSharedCheck_1555_ = !lean_is_exclusive(v_b_1503_);
if (v_isSharedCheck_1555_ == 0)
{
lean_object* v_unused_1556_; 
v_unused_1556_ = lean_ctor_get(v_b_1503_, 0);
lean_dec(v_unused_1556_);
v___x_1513_ = v_b_1503_;
v_isShared_1514_ = v_isSharedCheck_1555_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_snd_1511_);
lean_dec(v_b_1503_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1555_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___x_1515_; lean_object* v_a_1517_; lean_object* v_a_1524_; 
v___x_1515_ = lean_box(0);
v_a_1524_ = lean_array_uget_borrowed(v_as_1500_, v_i_1502_);
if (!lean_is_scalar(v_a_1524_))
{
lean_object* v_val_1525_; uint8_t v___x_1526_; 
v_val_1525_ = lean_ctor_get(v_a_1524_, 0);
v___x_1526_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1525_);
if (v___x_1526_ == 0)
{
lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1527_ = l_Lean_LocalDecl_type(v_val_1525_);
v___x_1528_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1527_, v___y_1505_);
if (lean_ptr_tag(v___x_1528_) == 0)
{
lean_object* v_a_1529_; uint8_t v___x_1530_; 
v_a_1529_ = lean_ctor_get(v___x_1528_, 0);
lean_inc(v_a_1529_);
lean_dec_ref_known(v___x_1528_, 1);
v___x_1530_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1529_);
if (v___x_1530_ == 0)
{
lean_dec(v_a_1529_);
v_a_1517_ = v_snd_1511_;
goto v___jp_1516_;
}
else
{
lean_object* v_varPos_1531_; lean_object* v___x_1532_; 
v_varPos_1531_ = lean_ctor_get(v_snd_1511_, 0);
v___x_1532_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1531_, v_a_1529_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
lean_dec(v_a_1529_);
if (lean_ptr_tag(v___x_1532_) == 0)
{
lean_object* v_a_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; uint8_t v___x_1536_; 
v_a_1533_ = lean_ctor_get(v___x_1532_, 0);
lean_inc(v_a_1533_);
lean_dec_ref_known(v___x_1532_, 1);
v___x_1534_ = lean_array_get_size(v_a_1533_);
v___x_1535_ = lean_unsigned_to_nat(0u);
v___x_1536_ = lean_nat_dec_eq(v___x_1534_, v___x_1535_);
if (v___x_1536_ == 0)
{
lean_object* v___x_1537_; lean_object* v___x_1538_; 
v___x_1537_ = l_Lean_LocalDecl_fvarId(v_val_1525_);
v___x_1538_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1511_, v___x_1537_, v_a_1533_);
v_a_1517_ = v___x_1538_;
goto v___jp_1516_;
}
else
{
lean_dec(v_a_1533_);
v_a_1517_ = v_snd_1511_;
goto v___jp_1516_;
}
}
else
{
lean_object* v_a_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1546_; 
lean_del_object(v___x_1513_);
lean_dec(v_snd_1511_);
v_a_1539_ = lean_ctor_get(v___x_1532_, 0);
v_isSharedCheck_1546_ = !lean_is_exclusive(v___x_1532_);
if (v_isSharedCheck_1546_ == 0)
{
v___x_1541_ = v___x_1532_;
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_a_1539_);
lean_dec(v___x_1532_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1544_; 
if (v_isShared_1542_ == 0)
{
v___x_1544_ = v___x_1541_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_a_1539_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
return v___x_1544_;
}
}
}
}
}
else
{
lean_object* v_a_1547_; lean_object* v___x_1549_; uint8_t v_isShared_1550_; uint8_t v_isSharedCheck_1554_; 
lean_del_object(v___x_1513_);
lean_dec(v_snd_1511_);
v_a_1547_ = lean_ctor_get(v___x_1528_, 0);
v_isSharedCheck_1554_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1554_ == 0)
{
v___x_1549_ = v___x_1528_;
v_isShared_1550_ = v_isSharedCheck_1554_;
goto v_resetjp_1548_;
}
else
{
lean_inc(v_a_1547_);
lean_dec(v___x_1528_);
v___x_1549_ = lean_box(0);
v_isShared_1550_ = v_isSharedCheck_1554_;
goto v_resetjp_1548_;
}
v_resetjp_1548_:
{
lean_object* v___x_1552_; 
if (v_isShared_1550_ == 0)
{
v___x_1552_ = v___x_1549_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1553_; 
v_reuseFailAlloc_1553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1553_, 0, v_a_1547_);
v___x_1552_ = v_reuseFailAlloc_1553_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
return v___x_1552_;
}
}
}
}
else
{
v_a_1517_ = v_snd_1511_;
goto v___jp_1516_;
}
}
else
{
v_a_1517_ = v_snd_1511_;
goto v___jp_1516_;
}
v___jp_1516_:
{
lean_object* v___x_1519_; 
if (v_isShared_1514_ == 0)
{
lean_ctor_set(v___x_1513_, 1, v_a_1517_);
lean_ctor_set(v___x_1513_, 0, v___x_1515_);
v___x_1519_ = v___x_1513_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1523_; 
v_reuseFailAlloc_1523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1523_, 0, v___x_1515_);
lean_ctor_set(v_reuseFailAlloc_1523_, 1, v_a_1517_);
v___x_1519_ = v_reuseFailAlloc_1523_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
size_t v___x_1520_; size_t v___x_1521_; 
v___x_1520_ = ((size_t)1ULL);
v___x_1521_ = lean_usize_add(v_i_1502_, v___x_1520_);
v_i_1502_ = v___x_1521_;
v_b_1503_ = v___x_1519_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4___boxed(lean_object* v_as_1557_, lean_object* v_sz_1558_, lean_object* v_i_1559_, lean_object* v_b_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
size_t v_sz_boxed_1566_; size_t v_i_boxed_1567_; lean_object* v_res_1568_; 
v_sz_boxed_1566_ = lean_unbox_usize(v_sz_1558_);
lean_dec(v_sz_1558_);
v_i_boxed_1567_ = lean_unbox_usize(v_i_1559_);
lean_dec(v_i_1559_);
v_res_1568_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(v_as_1557_, v_sz_boxed_1566_, v_i_boxed_1567_, v_b_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_);
lean_dec(v___y_1564_);
lean_dec_ref(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec_ref(v___y_1561_);
lean_dec_ref(v_as_1557_);
return v_res_1568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(lean_object* v_as_1569_, size_t v_sz_1570_, size_t v_i_1571_, lean_object* v_b_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_){
_start:
{
uint8_t v___x_1578_; 
v___x_1578_ = lean_usize_dec_lt(v_i_1571_, v_sz_1570_);
if (v___x_1578_ == 0)
{
lean_object* v___x_1579_; 
v___x_1579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1579_, 0, v_b_1572_);
return v___x_1579_;
}
else
{
lean_object* v_snd_1580_; lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1624_; 
v_snd_1580_ = lean_ctor_get(v_b_1572_, 1);
v_isSharedCheck_1624_ = !lean_is_exclusive(v_b_1572_);
if (v_isSharedCheck_1624_ == 0)
{
lean_object* v_unused_1625_; 
v_unused_1625_ = lean_ctor_get(v_b_1572_, 0);
lean_dec(v_unused_1625_);
v___x_1582_ = v_b_1572_;
v_isShared_1583_ = v_isSharedCheck_1624_;
goto v_resetjp_1581_;
}
else
{
lean_inc(v_snd_1580_);
lean_dec(v_b_1572_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1624_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
lean_object* v___x_1584_; lean_object* v_a_1586_; lean_object* v_a_1593_; 
v___x_1584_ = lean_box(0);
v_a_1593_ = lean_array_uget_borrowed(v_as_1569_, v_i_1571_);
if (!lean_is_scalar(v_a_1593_))
{
lean_object* v_val_1594_; uint8_t v___x_1595_; 
v_val_1594_ = lean_ctor_get(v_a_1593_, 0);
v___x_1595_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1594_);
if (v___x_1595_ == 0)
{
lean_object* v___x_1596_; lean_object* v___x_1597_; 
v___x_1596_ = l_Lean_LocalDecl_type(v_val_1594_);
v___x_1597_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1596_, v___y_1574_);
if (lean_ptr_tag(v___x_1597_) == 0)
{
lean_object* v_a_1598_; uint8_t v___x_1599_; 
v_a_1598_ = lean_ctor_get(v___x_1597_, 0);
lean_inc(v_a_1598_);
lean_dec_ref_known(v___x_1597_, 1);
v___x_1599_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1598_);
if (v___x_1599_ == 0)
{
lean_dec(v_a_1598_);
v_a_1586_ = v_snd_1580_;
goto v___jp_1585_;
}
else
{
lean_object* v_varPos_1600_; lean_object* v___x_1601_; 
v_varPos_1600_ = lean_ctor_get(v_snd_1580_, 0);
v___x_1601_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1600_, v_a_1598_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
lean_dec(v_a_1598_);
if (lean_ptr_tag(v___x_1601_) == 0)
{
lean_object* v_a_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; uint8_t v___x_1605_; 
v_a_1602_ = lean_ctor_get(v___x_1601_, 0);
lean_inc(v_a_1602_);
lean_dec_ref_known(v___x_1601_, 1);
v___x_1603_ = lean_array_get_size(v_a_1602_);
v___x_1604_ = lean_unsigned_to_nat(0u);
v___x_1605_ = lean_nat_dec_eq(v___x_1603_, v___x_1604_);
if (v___x_1605_ == 0)
{
lean_object* v___x_1606_; lean_object* v___x_1607_; 
v___x_1606_ = l_Lean_LocalDecl_fvarId(v_val_1594_);
v___x_1607_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1580_, v___x_1606_, v_a_1602_);
v_a_1586_ = v___x_1607_;
goto v___jp_1585_;
}
else
{
lean_dec(v_a_1602_);
v_a_1586_ = v_snd_1580_;
goto v___jp_1585_;
}
}
else
{
lean_object* v_a_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1615_; 
lean_del_object(v___x_1582_);
lean_dec(v_snd_1580_);
v_a_1608_ = lean_ctor_get(v___x_1601_, 0);
v_isSharedCheck_1615_ = !lean_is_exclusive(v___x_1601_);
if (v_isSharedCheck_1615_ == 0)
{
v___x_1610_ = v___x_1601_;
v_isShared_1611_ = v_isSharedCheck_1615_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_a_1608_);
lean_dec(v___x_1601_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1615_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1613_; 
if (v_isShared_1611_ == 0)
{
v___x_1613_ = v___x_1610_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v_a_1608_);
v___x_1613_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
return v___x_1613_;
}
}
}
}
}
else
{
lean_object* v_a_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1623_; 
lean_del_object(v___x_1582_);
lean_dec(v_snd_1580_);
v_a_1616_ = lean_ctor_get(v___x_1597_, 0);
v_isSharedCheck_1623_ = !lean_is_exclusive(v___x_1597_);
if (v_isSharedCheck_1623_ == 0)
{
v___x_1618_ = v___x_1597_;
v_isShared_1619_ = v_isSharedCheck_1623_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_a_1616_);
lean_dec(v___x_1597_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1623_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v___x_1621_; 
if (v_isShared_1619_ == 0)
{
v___x_1621_ = v___x_1618_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v_a_1616_);
v___x_1621_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
return v___x_1621_;
}
}
}
}
else
{
v_a_1586_ = v_snd_1580_;
goto v___jp_1585_;
}
}
else
{
v_a_1586_ = v_snd_1580_;
goto v___jp_1585_;
}
v___jp_1585_:
{
lean_object* v___x_1588_; 
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 1, v_a_1586_);
lean_ctor_set(v___x_1582_, 0, v___x_1584_);
v___x_1588_ = v___x_1582_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v___x_1584_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v_a_1586_);
v___x_1588_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
size_t v___x_1589_; size_t v___x_1590_; lean_object* v___x_1591_; 
v___x_1589_ = ((size_t)1ULL);
v___x_1590_ = lean_usize_add(v_i_1571_, v___x_1589_);
v___x_1591_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(v_as_1569_, v_sz_1570_, v___x_1590_, v___x_1588_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
return v___x_1591_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3___boxed(lean_object* v_as_1626_, lean_object* v_sz_1627_, lean_object* v_i_1628_, lean_object* v_b_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_){
_start:
{
size_t v_sz_boxed_1635_; size_t v_i_boxed_1636_; lean_object* v_res_1637_; 
v_sz_boxed_1635_ = lean_unbox_usize(v_sz_1627_);
lean_dec(v_sz_1627_);
v_i_boxed_1636_ = lean_unbox_usize(v_i_1628_);
lean_dec(v_i_1628_);
v_res_1637_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(v_as_1626_, v_sz_boxed_1635_, v_i_boxed_1636_, v_b_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_);
lean_dec(v___y_1633_);
lean_dec_ref(v___y_1632_);
lean_dec(v___y_1631_);
lean_dec_ref(v___y_1630_);
lean_dec_ref(v_as_1626_);
return v_res_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(lean_object* v_init_1638_, lean_object* v_n_1639_, lean_object* v_b_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_){
_start:
{
if (lean_ptr_tag(v_n_1639_) == 0)
{
lean_object* v_cs_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; size_t v_sz_1649_; size_t v___x_1650_; lean_object* v___x_1651_; 
v_cs_1646_ = lean_ctor_get(v_n_1639_, 0);
v___x_1647_ = lean_box(0);
v___x_1648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1648_, 0, v___x_1647_);
lean_ctor_set(v___x_1648_, 1, v_b_1640_);
v_sz_1649_ = lean_array_size(v_cs_1646_);
v___x_1650_ = ((size_t)0ULL);
v___x_1651_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(v_init_1638_, v_cs_1646_, v_sz_1649_, v___x_1650_, v___x_1648_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_);
if (lean_ptr_tag(v___x_1651_) == 0)
{
lean_object* v_a_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1666_; 
v_a_1652_ = lean_ctor_get(v___x_1651_, 0);
v_isSharedCheck_1666_ = !lean_is_exclusive(v___x_1651_);
if (v_isSharedCheck_1666_ == 0)
{
v___x_1654_ = v___x_1651_;
v_isShared_1655_ = v_isSharedCheck_1666_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_a_1652_);
lean_dec(v___x_1651_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1666_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
lean_object* v_fst_1656_; 
v_fst_1656_ = lean_ctor_get(v_a_1652_, 0);
if (!lean_is_scalar(v_fst_1656_))
{
lean_object* v_val_1662_; lean_object* v___x_1664_; 
lean_inc_ref(v_fst_1656_);
lean_dec(v_a_1652_);
v_val_1662_ = lean_ctor_get(v_fst_1656_, 0);
lean_inc(v_val_1662_);
lean_dec_ref_known(v_fst_1656_, 1);
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 0, v_val_1662_);
v___x_1664_ = v___x_1654_;
goto v_reusejp_1663_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v_val_1662_);
v___x_1664_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1663_;
}
v_reusejp_1663_:
{
return v___x_1664_;
}
}
else
{
lean_object* v_snd_1657_; lean_object* v___x_1658_; lean_object* v___x_1660_; 
v_snd_1657_ = lean_ctor_get(v_a_1652_, 1);
lean_inc(v_snd_1657_);
lean_dec(v_a_1652_);
v___x_1658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1658_, 0, v_snd_1657_);
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 0, v___x_1658_);
v___x_1660_ = v___x_1654_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v___x_1658_);
v___x_1660_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
return v___x_1660_;
}
}
}
}
else
{
lean_object* v_a_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1674_; 
v_a_1667_ = lean_ctor_get(v___x_1651_, 0);
v_isSharedCheck_1674_ = !lean_is_exclusive(v___x_1651_);
if (v_isSharedCheck_1674_ == 0)
{
v___x_1669_ = v___x_1651_;
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_a_1667_);
lean_dec(v___x_1651_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1672_; 
if (v_isShared_1670_ == 0)
{
v___x_1672_ = v___x_1669_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v_a_1667_);
v___x_1672_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
return v___x_1672_;
}
}
}
}
else
{
lean_object* v_vs_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; size_t v_sz_1678_; size_t v___x_1679_; lean_object* v___x_1680_; 
v_vs_1675_ = lean_ctor_get(v_n_1639_, 0);
v___x_1676_ = lean_box(0);
v___x_1677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1676_);
lean_ctor_set(v___x_1677_, 1, v_b_1640_);
v_sz_1678_ = lean_array_size(v_vs_1675_);
v___x_1679_ = ((size_t)0ULL);
v___x_1680_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(v_vs_1675_, v_sz_1678_, v___x_1679_, v___x_1677_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_);
if (lean_ptr_tag(v___x_1680_) == 0)
{
lean_object* v_a_1681_; lean_object* v___x_1683_; uint8_t v_isShared_1684_; uint8_t v_isSharedCheck_1695_; 
v_a_1681_ = lean_ctor_get(v___x_1680_, 0);
v_isSharedCheck_1695_ = !lean_is_exclusive(v___x_1680_);
if (v_isSharedCheck_1695_ == 0)
{
v___x_1683_ = v___x_1680_;
v_isShared_1684_ = v_isSharedCheck_1695_;
goto v_resetjp_1682_;
}
else
{
lean_inc(v_a_1681_);
lean_dec(v___x_1680_);
v___x_1683_ = lean_box(0);
v_isShared_1684_ = v_isSharedCheck_1695_;
goto v_resetjp_1682_;
}
v_resetjp_1682_:
{
lean_object* v_fst_1685_; 
v_fst_1685_ = lean_ctor_get(v_a_1681_, 0);
if (!lean_is_scalar(v_fst_1685_))
{
lean_object* v_val_1691_; lean_object* v___x_1693_; 
lean_inc_ref(v_fst_1685_);
lean_dec(v_a_1681_);
v_val_1691_ = lean_ctor_get(v_fst_1685_, 0);
lean_inc(v_val_1691_);
lean_dec_ref_known(v_fst_1685_, 1);
if (v_isShared_1684_ == 0)
{
lean_ctor_set(v___x_1683_, 0, v_val_1691_);
v___x_1693_ = v___x_1683_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1694_; 
v_reuseFailAlloc_1694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1694_, 0, v_val_1691_);
v___x_1693_ = v_reuseFailAlloc_1694_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
return v___x_1693_;
}
}
else
{
lean_object* v_snd_1686_; lean_object* v___x_1687_; lean_object* v___x_1689_; 
v_snd_1686_ = lean_ctor_get(v_a_1681_, 1);
lean_inc(v_snd_1686_);
lean_dec(v_a_1681_);
v___x_1687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1687_, 0, v_snd_1686_);
if (v_isShared_1684_ == 0)
{
lean_ctor_set(v___x_1683_, 0, v___x_1687_);
v___x_1689_ = v___x_1683_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v___x_1687_);
v___x_1689_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
return v___x_1689_;
}
}
}
}
else
{
lean_object* v_a_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1703_; 
v_a_1696_ = lean_ctor_get(v___x_1680_, 0);
v_isSharedCheck_1703_ = !lean_is_exclusive(v___x_1680_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1698_ = v___x_1680_;
v_isShared_1699_ = v_isSharedCheck_1703_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_a_1696_);
lean_dec(v___x_1680_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1703_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v___x_1701_; 
if (v_isShared_1699_ == 0)
{
v___x_1701_ = v___x_1698_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_a_1696_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(lean_object* v_init_1704_, lean_object* v_as_1705_, size_t v_sz_1706_, size_t v_i_1707_, lean_object* v_b_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_){
_start:
{
uint8_t v___x_1714_; 
v___x_1714_ = lean_usize_dec_lt(v_i_1707_, v_sz_1706_);
if (v___x_1714_ == 0)
{
lean_object* v___x_1715_; 
v___x_1715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1715_, 0, v_b_1708_);
return v___x_1715_;
}
else
{
lean_object* v_snd_1716_; lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_1750_; 
v_snd_1716_ = lean_ctor_get(v_b_1708_, 1);
v_isSharedCheck_1750_ = !lean_is_exclusive(v_b_1708_);
if (v_isSharedCheck_1750_ == 0)
{
lean_object* v_unused_1751_; 
v_unused_1751_ = lean_ctor_get(v_b_1708_, 0);
lean_dec(v_unused_1751_);
v___x_1718_ = v_b_1708_;
v_isShared_1719_ = v_isSharedCheck_1750_;
goto v_resetjp_1717_;
}
else
{
lean_inc(v_snd_1716_);
lean_dec(v_b_1708_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_1750_;
goto v_resetjp_1717_;
}
v_resetjp_1717_:
{
lean_object* v___x_1720_; lean_object* v_a_1721_; lean_object* v___x_1722_; 
v___x_1720_ = lean_box(0);
v_a_1721_ = lean_array_uget_borrowed(v_as_1705_, v_i_1707_);
lean_inc(v_snd_1716_);
v___x_1722_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1704_, v_a_1721_, v_snd_1716_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
if (lean_ptr_tag(v___x_1722_) == 0)
{
lean_object* v_a_1723_; lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1741_; 
v_a_1723_ = lean_ctor_get(v___x_1722_, 0);
v_isSharedCheck_1741_ = !lean_is_exclusive(v___x_1722_);
if (v_isSharedCheck_1741_ == 0)
{
v___x_1725_ = v___x_1722_;
v_isShared_1726_ = v_isSharedCheck_1741_;
goto v_resetjp_1724_;
}
else
{
lean_inc(v_a_1723_);
lean_dec(v___x_1722_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1741_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
if (lean_obj_tag(v_a_1723_) == 0)
{
lean_object* v___x_1727_; lean_object* v___x_1729_; 
v___x_1727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1727_, 0, v_a_1723_);
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 0, v___x_1727_);
v___x_1729_ = v___x_1718_;
goto v_reusejp_1728_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v___x_1727_);
lean_ctor_set(v_reuseFailAlloc_1733_, 1, v_snd_1716_);
v___x_1729_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1728_;
}
v_reusejp_1728_:
{
lean_object* v___x_1731_; 
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 0, v___x_1729_);
v___x_1731_ = v___x_1725_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v___x_1729_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
return v___x_1731_;
}
}
}
else
{
lean_object* v_a_1734_; lean_object* v___x_1736_; 
lean_del_object(v___x_1725_);
lean_dec(v_snd_1716_);
v_a_1734_ = lean_ctor_get(v_a_1723_, 0);
lean_inc(v_a_1734_);
lean_dec_ref_known(v_a_1723_, 1);
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 1, v_a_1734_);
lean_ctor_set(v___x_1718_, 0, v___x_1720_);
v___x_1736_ = v___x_1718_;
goto v_reusejp_1735_;
}
else
{
lean_object* v_reuseFailAlloc_1740_; 
v_reuseFailAlloc_1740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1740_, 0, v___x_1720_);
lean_ctor_set(v_reuseFailAlloc_1740_, 1, v_a_1734_);
v___x_1736_ = v_reuseFailAlloc_1740_;
goto v_reusejp_1735_;
}
v_reusejp_1735_:
{
size_t v___x_1737_; size_t v___x_1738_; 
v___x_1737_ = ((size_t)1ULL);
v___x_1738_ = lean_usize_add(v_i_1707_, v___x_1737_);
v_i_1707_ = v___x_1738_;
v_b_1708_ = v___x_1736_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1742_; lean_object* v___x_1744_; uint8_t v_isShared_1745_; uint8_t v_isSharedCheck_1749_; 
lean_del_object(v___x_1718_);
lean_dec(v_snd_1716_);
v_a_1742_ = lean_ctor_get(v___x_1722_, 0);
v_isSharedCheck_1749_ = !lean_is_exclusive(v___x_1722_);
if (v_isSharedCheck_1749_ == 0)
{
v___x_1744_ = v___x_1722_;
v_isShared_1745_ = v_isSharedCheck_1749_;
goto v_resetjp_1743_;
}
else
{
lean_inc(v_a_1742_);
lean_dec(v___x_1722_);
v___x_1744_ = lean_box(0);
v_isShared_1745_ = v_isSharedCheck_1749_;
goto v_resetjp_1743_;
}
v_resetjp_1743_:
{
lean_object* v___x_1747_; 
if (v_isShared_1745_ == 0)
{
v___x_1747_ = v___x_1744_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v_a_1742_);
v___x_1747_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
return v___x_1747_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2___boxed(lean_object* v_init_1752_, lean_object* v_as_1753_, lean_object* v_sz_1754_, lean_object* v_i_1755_, lean_object* v_b_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_){
_start:
{
size_t v_sz_boxed_1762_; size_t v_i_boxed_1763_; lean_object* v_res_1764_; 
v_sz_boxed_1762_ = lean_unbox_usize(v_sz_1754_);
lean_dec(v_sz_1754_);
v_i_boxed_1763_ = lean_unbox_usize(v_i_1755_);
lean_dec(v_i_1755_);
v_res_1764_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(v_init_1752_, v_as_1753_, v_sz_boxed_1762_, v_i_boxed_1763_, v_b_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_);
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
lean_dec(v___y_1758_);
lean_dec_ref(v___y_1757_);
lean_dec_ref(v_as_1753_);
lean_dec_ref(v_init_1752_);
return v_res_1764_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1___boxed(lean_object* v_init_1765_, lean_object* v_n_1766_, lean_object* v_b_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_){
_start:
{
lean_object* v_res_1773_; 
v_res_1773_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1765_, v_n_1766_, v_b_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_);
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
lean_dec_ref(v_n_1766_);
lean_dec_ref(v_init_1765_);
return v_res_1773_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(lean_object* v_as_1774_, size_t v_sz_1775_, size_t v_i_1776_, lean_object* v_b_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_){
_start:
{
uint8_t v___x_1783_; 
v___x_1783_ = lean_usize_dec_lt(v_i_1776_, v_sz_1775_);
if (v___x_1783_ == 0)
{
lean_object* v___x_1784_; 
v___x_1784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1784_, 0, v_b_1777_);
return v___x_1784_;
}
else
{
lean_object* v_snd_1785_; lean_object* v___x_1787_; uint8_t v_isShared_1788_; uint8_t v_isSharedCheck_1829_; 
v_snd_1785_ = lean_ctor_get(v_b_1777_, 1);
v_isSharedCheck_1829_ = !lean_is_exclusive(v_b_1777_);
if (v_isSharedCheck_1829_ == 0)
{
lean_object* v_unused_1830_; 
v_unused_1830_ = lean_ctor_get(v_b_1777_, 0);
lean_dec(v_unused_1830_);
v___x_1787_ = v_b_1777_;
v_isShared_1788_ = v_isSharedCheck_1829_;
goto v_resetjp_1786_;
}
else
{
lean_inc(v_snd_1785_);
lean_dec(v_b_1777_);
v___x_1787_ = lean_box(0);
v_isShared_1788_ = v_isSharedCheck_1829_;
goto v_resetjp_1786_;
}
v_resetjp_1786_:
{
lean_object* v___x_1789_; lean_object* v_a_1791_; lean_object* v_a_1798_; 
v___x_1789_ = lean_box(0);
v_a_1798_ = lean_array_uget_borrowed(v_as_1774_, v_i_1776_);
if (!lean_is_scalar(v_a_1798_))
{
lean_object* v_val_1799_; uint8_t v___x_1800_; 
v_val_1799_ = lean_ctor_get(v_a_1798_, 0);
v___x_1800_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1799_);
if (v___x_1800_ == 0)
{
lean_object* v___x_1801_; lean_object* v___x_1802_; 
v___x_1801_ = l_Lean_LocalDecl_type(v_val_1799_);
v___x_1802_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1801_, v___y_1779_);
if (lean_ptr_tag(v___x_1802_) == 0)
{
lean_object* v_a_1803_; uint8_t v___x_1804_; 
v_a_1803_ = lean_ctor_get(v___x_1802_, 0);
lean_inc(v_a_1803_);
lean_dec_ref_known(v___x_1802_, 1);
v___x_1804_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1803_);
if (v___x_1804_ == 0)
{
lean_dec(v_a_1803_);
v_a_1791_ = v_snd_1785_;
goto v___jp_1790_;
}
else
{
lean_object* v_varPos_1805_; lean_object* v___x_1806_; 
v_varPos_1805_ = lean_ctor_get(v_snd_1785_, 0);
v___x_1806_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1805_, v_a_1803_, v___y_1778_, v___y_1779_, v___y_1780_, v___y_1781_);
lean_dec(v_a_1803_);
if (lean_ptr_tag(v___x_1806_) == 0)
{
lean_object* v_a_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; uint8_t v___x_1810_; 
v_a_1807_ = lean_ctor_get(v___x_1806_, 0);
lean_inc(v_a_1807_);
lean_dec_ref_known(v___x_1806_, 1);
v___x_1808_ = lean_array_get_size(v_a_1807_);
v___x_1809_ = lean_unsigned_to_nat(0u);
v___x_1810_ = lean_nat_dec_eq(v___x_1808_, v___x_1809_);
if (v___x_1810_ == 0)
{
lean_object* v___x_1811_; lean_object* v___x_1812_; 
v___x_1811_ = l_Lean_LocalDecl_fvarId(v_val_1799_);
v___x_1812_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1785_, v___x_1811_, v_a_1807_);
v_a_1791_ = v___x_1812_;
goto v___jp_1790_;
}
else
{
lean_dec(v_a_1807_);
v_a_1791_ = v_snd_1785_;
goto v___jp_1790_;
}
}
else
{
lean_object* v_a_1813_; lean_object* v___x_1815_; uint8_t v_isShared_1816_; uint8_t v_isSharedCheck_1820_; 
lean_del_object(v___x_1787_);
lean_dec(v_snd_1785_);
v_a_1813_ = lean_ctor_get(v___x_1806_, 0);
v_isSharedCheck_1820_ = !lean_is_exclusive(v___x_1806_);
if (v_isSharedCheck_1820_ == 0)
{
v___x_1815_ = v___x_1806_;
v_isShared_1816_ = v_isSharedCheck_1820_;
goto v_resetjp_1814_;
}
else
{
lean_inc(v_a_1813_);
lean_dec(v___x_1806_);
v___x_1815_ = lean_box(0);
v_isShared_1816_ = v_isSharedCheck_1820_;
goto v_resetjp_1814_;
}
v_resetjp_1814_:
{
lean_object* v___x_1818_; 
if (v_isShared_1816_ == 0)
{
v___x_1818_ = v___x_1815_;
goto v_reusejp_1817_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v_a_1813_);
v___x_1818_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1817_;
}
v_reusejp_1817_:
{
return v___x_1818_;
}
}
}
}
}
else
{
lean_object* v_a_1821_; lean_object* v___x_1823_; uint8_t v_isShared_1824_; uint8_t v_isSharedCheck_1828_; 
lean_del_object(v___x_1787_);
lean_dec(v_snd_1785_);
v_a_1821_ = lean_ctor_get(v___x_1802_, 0);
v_isSharedCheck_1828_ = !lean_is_exclusive(v___x_1802_);
if (v_isSharedCheck_1828_ == 0)
{
v___x_1823_ = v___x_1802_;
v_isShared_1824_ = v_isSharedCheck_1828_;
goto v_resetjp_1822_;
}
else
{
lean_inc(v_a_1821_);
lean_dec(v___x_1802_);
v___x_1823_ = lean_box(0);
v_isShared_1824_ = v_isSharedCheck_1828_;
goto v_resetjp_1822_;
}
v_resetjp_1822_:
{
lean_object* v___x_1826_; 
if (v_isShared_1824_ == 0)
{
v___x_1826_ = v___x_1823_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1827_; 
v_reuseFailAlloc_1827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1827_, 0, v_a_1821_);
v___x_1826_ = v_reuseFailAlloc_1827_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
return v___x_1826_;
}
}
}
}
else
{
v_a_1791_ = v_snd_1785_;
goto v___jp_1790_;
}
}
else
{
v_a_1791_ = v_snd_1785_;
goto v___jp_1790_;
}
v___jp_1790_:
{
lean_object* v___x_1793_; 
if (v_isShared_1788_ == 0)
{
lean_ctor_set(v___x_1787_, 1, v_a_1791_);
lean_ctor_set(v___x_1787_, 0, v___x_1789_);
v___x_1793_ = v___x_1787_;
goto v_reusejp_1792_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v___x_1789_);
lean_ctor_set(v_reuseFailAlloc_1797_, 1, v_a_1791_);
v___x_1793_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1792_;
}
v_reusejp_1792_:
{
size_t v___x_1794_; size_t v___x_1795_; 
v___x_1794_ = ((size_t)1ULL);
v___x_1795_ = lean_usize_add(v_i_1776_, v___x_1794_);
v_i_1776_ = v___x_1795_;
v_b_1777_ = v___x_1793_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5___boxed(lean_object* v_as_1831_, lean_object* v_sz_1832_, lean_object* v_i_1833_, lean_object* v_b_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_){
_start:
{
size_t v_sz_boxed_1840_; size_t v_i_boxed_1841_; lean_object* v_res_1842_; 
v_sz_boxed_1840_ = lean_unbox_usize(v_sz_1832_);
lean_dec(v_sz_1832_);
v_i_boxed_1841_ = lean_unbox_usize(v_i_1833_);
lean_dec(v_i_1833_);
v_res_1842_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(v_as_1831_, v_sz_boxed_1840_, v_i_boxed_1841_, v_b_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_);
lean_dec(v___y_1838_);
lean_dec_ref(v___y_1837_);
lean_dec(v___y_1836_);
lean_dec_ref(v___y_1835_);
lean_dec_ref(v_as_1831_);
return v_res_1842_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(lean_object* v_as_1843_, size_t v_sz_1844_, size_t v_i_1845_, lean_object* v_b_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_){
_start:
{
uint8_t v___x_1852_; 
v___x_1852_ = lean_usize_dec_lt(v_i_1845_, v_sz_1844_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1853_; 
v___x_1853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1853_, 0, v_b_1846_);
return v___x_1853_;
}
else
{
lean_object* v_snd_1854_; lean_object* v___x_1856_; uint8_t v_isShared_1857_; uint8_t v_isSharedCheck_1898_; 
v_snd_1854_ = lean_ctor_get(v_b_1846_, 1);
v_isSharedCheck_1898_ = !lean_is_exclusive(v_b_1846_);
if (v_isSharedCheck_1898_ == 0)
{
lean_object* v_unused_1899_; 
v_unused_1899_ = lean_ctor_get(v_b_1846_, 0);
lean_dec(v_unused_1899_);
v___x_1856_ = v_b_1846_;
v_isShared_1857_ = v_isSharedCheck_1898_;
goto v_resetjp_1855_;
}
else
{
lean_inc(v_snd_1854_);
lean_dec(v_b_1846_);
v___x_1856_ = lean_box(0);
v_isShared_1857_ = v_isSharedCheck_1898_;
goto v_resetjp_1855_;
}
v_resetjp_1855_:
{
lean_object* v___x_1858_; lean_object* v_a_1860_; lean_object* v_a_1867_; 
v___x_1858_ = lean_box(0);
v_a_1867_ = lean_array_uget_borrowed(v_as_1843_, v_i_1845_);
if (!lean_is_scalar(v_a_1867_))
{
lean_object* v_val_1868_; uint8_t v___x_1869_; 
v_val_1868_ = lean_ctor_get(v_a_1867_, 0);
v___x_1869_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1868_);
if (v___x_1869_ == 0)
{
lean_object* v___x_1870_; lean_object* v___x_1871_; 
v___x_1870_ = l_Lean_LocalDecl_type(v_val_1868_);
v___x_1871_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1870_, v___y_1848_);
if (lean_ptr_tag(v___x_1871_) == 0)
{
lean_object* v_a_1872_; uint8_t v___x_1873_; 
v_a_1872_ = lean_ctor_get(v___x_1871_, 0);
lean_inc(v_a_1872_);
lean_dec_ref_known(v___x_1871_, 1);
v___x_1873_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1872_);
if (v___x_1873_ == 0)
{
lean_dec(v_a_1872_);
v_a_1860_ = v_snd_1854_;
goto v___jp_1859_;
}
else
{
lean_object* v_varPos_1874_; lean_object* v___x_1875_; 
v_varPos_1874_ = lean_ctor_get(v_snd_1854_, 0);
v___x_1875_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1874_, v_a_1872_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
lean_dec(v_a_1872_);
if (lean_ptr_tag(v___x_1875_) == 0)
{
lean_object* v_a_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; uint8_t v___x_1879_; 
v_a_1876_ = lean_ctor_get(v___x_1875_, 0);
lean_inc(v_a_1876_);
lean_dec_ref_known(v___x_1875_, 1);
v___x_1877_ = lean_array_get_size(v_a_1876_);
v___x_1878_ = lean_unsigned_to_nat(0u);
v___x_1879_ = lean_nat_dec_eq(v___x_1877_, v___x_1878_);
if (v___x_1879_ == 0)
{
lean_object* v___x_1880_; lean_object* v___x_1881_; 
v___x_1880_ = l_Lean_LocalDecl_fvarId(v_val_1868_);
v___x_1881_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1854_, v___x_1880_, v_a_1876_);
v_a_1860_ = v___x_1881_;
goto v___jp_1859_;
}
else
{
lean_dec(v_a_1876_);
v_a_1860_ = v_snd_1854_;
goto v___jp_1859_;
}
}
else
{
lean_object* v_a_1882_; lean_object* v___x_1884_; uint8_t v_isShared_1885_; uint8_t v_isSharedCheck_1889_; 
lean_del_object(v___x_1856_);
lean_dec(v_snd_1854_);
v_a_1882_ = lean_ctor_get(v___x_1875_, 0);
v_isSharedCheck_1889_ = !lean_is_exclusive(v___x_1875_);
if (v_isSharedCheck_1889_ == 0)
{
v___x_1884_ = v___x_1875_;
v_isShared_1885_ = v_isSharedCheck_1889_;
goto v_resetjp_1883_;
}
else
{
lean_inc(v_a_1882_);
lean_dec(v___x_1875_);
v___x_1884_ = lean_box(0);
v_isShared_1885_ = v_isSharedCheck_1889_;
goto v_resetjp_1883_;
}
v_resetjp_1883_:
{
lean_object* v___x_1887_; 
if (v_isShared_1885_ == 0)
{
v___x_1887_ = v___x_1884_;
goto v_reusejp_1886_;
}
else
{
lean_object* v_reuseFailAlloc_1888_; 
v_reuseFailAlloc_1888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1888_, 0, v_a_1882_);
v___x_1887_ = v_reuseFailAlloc_1888_;
goto v_reusejp_1886_;
}
v_reusejp_1886_:
{
return v___x_1887_;
}
}
}
}
}
else
{
lean_object* v_a_1890_; lean_object* v___x_1892_; uint8_t v_isShared_1893_; uint8_t v_isSharedCheck_1897_; 
lean_del_object(v___x_1856_);
lean_dec(v_snd_1854_);
v_a_1890_ = lean_ctor_get(v___x_1871_, 0);
v_isSharedCheck_1897_ = !lean_is_exclusive(v___x_1871_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1892_ = v___x_1871_;
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
else
{
lean_inc(v_a_1890_);
lean_dec(v___x_1871_);
v___x_1892_ = lean_box(0);
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
v_resetjp_1891_:
{
lean_object* v___x_1895_; 
if (v_isShared_1893_ == 0)
{
v___x_1895_ = v___x_1892_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v_a_1890_);
v___x_1895_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
return v___x_1895_;
}
}
}
}
else
{
v_a_1860_ = v_snd_1854_;
goto v___jp_1859_;
}
}
else
{
v_a_1860_ = v_snd_1854_;
goto v___jp_1859_;
}
v___jp_1859_:
{
lean_object* v___x_1862_; 
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 1, v_a_1860_);
lean_ctor_set(v___x_1856_, 0, v___x_1858_);
v___x_1862_ = v___x_1856_;
goto v_reusejp_1861_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v___x_1858_);
lean_ctor_set(v_reuseFailAlloc_1866_, 1, v_a_1860_);
v___x_1862_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1861_;
}
v_reusejp_1861_:
{
size_t v___x_1863_; size_t v___x_1864_; lean_object* v___x_1865_; 
v___x_1863_ = ((size_t)1ULL);
v___x_1864_ = lean_usize_add(v_i_1845_, v___x_1863_);
v___x_1865_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(v_as_1843_, v_sz_1844_, v___x_1864_, v___x_1862_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
return v___x_1865_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2___boxed(lean_object* v_as_1900_, lean_object* v_sz_1901_, lean_object* v_i_1902_, lean_object* v_b_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_){
_start:
{
size_t v_sz_boxed_1909_; size_t v_i_boxed_1910_; lean_object* v_res_1911_; 
v_sz_boxed_1909_ = lean_unbox_usize(v_sz_1901_);
lean_dec(v_sz_1901_);
v_i_boxed_1910_ = lean_unbox_usize(v_i_1902_);
lean_dec(v_i_1902_);
v_res_1911_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(v_as_1900_, v_sz_boxed_1909_, v_i_boxed_1910_, v_b_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_);
lean_dec(v___y_1907_);
lean_dec_ref(v___y_1906_);
lean_dec(v___y_1905_);
lean_dec_ref(v___y_1904_);
lean_dec_ref(v_as_1900_);
return v_res_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(lean_object* v_t_1912_, lean_object* v_init_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_){
_start:
{
lean_object* v_root_1919_; lean_object* v_tail_1920_; lean_object* v___x_1921_; 
v_root_1919_ = lean_ctor_get(v_t_1912_, 0);
v_tail_1920_ = lean_ctor_get(v_t_1912_, 1);
lean_inc_ref(v_init_1913_);
v___x_1921_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1913_, v_root_1919_, v_init_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_);
lean_dec_ref(v_init_1913_);
if (lean_ptr_tag(v___x_1921_) == 0)
{
lean_object* v_a_1922_; lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_1958_; 
v_a_1922_ = lean_ctor_get(v___x_1921_, 0);
v_isSharedCheck_1958_ = !lean_is_exclusive(v___x_1921_);
if (v_isSharedCheck_1958_ == 0)
{
v___x_1924_ = v___x_1921_;
v_isShared_1925_ = v_isSharedCheck_1958_;
goto v_resetjp_1923_;
}
else
{
lean_inc(v_a_1922_);
lean_dec(v___x_1921_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_1958_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
if (lean_obj_tag(v_a_1922_) == 0)
{
lean_object* v_a_1926_; lean_object* v___x_1928_; 
v_a_1926_ = lean_ctor_get(v_a_1922_, 0);
lean_inc(v_a_1926_);
lean_dec_ref_known(v_a_1922_, 1);
if (v_isShared_1925_ == 0)
{
lean_ctor_set(v___x_1924_, 0, v_a_1926_);
v___x_1928_ = v___x_1924_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1929_; 
v_reuseFailAlloc_1929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1929_, 0, v_a_1926_);
v___x_1928_ = v_reuseFailAlloc_1929_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
return v___x_1928_;
}
}
else
{
lean_object* v_a_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; size_t v_sz_1933_; size_t v___x_1934_; lean_object* v___x_1935_; 
lean_del_object(v___x_1924_);
v_a_1930_ = lean_ctor_get(v_a_1922_, 0);
lean_inc(v_a_1930_);
lean_dec_ref_known(v_a_1922_, 1);
v___x_1931_ = lean_box(0);
v___x_1932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
lean_ctor_set(v___x_1932_, 1, v_a_1930_);
v_sz_1933_ = lean_array_size(v_tail_1920_);
v___x_1934_ = ((size_t)0ULL);
v___x_1935_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(v_tail_1920_, v_sz_1933_, v___x_1934_, v___x_1932_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_);
if (lean_ptr_tag(v___x_1935_) == 0)
{
lean_object* v_a_1936_; lean_object* v___x_1938_; uint8_t v_isShared_1939_; uint8_t v_isSharedCheck_1949_; 
v_a_1936_ = lean_ctor_get(v___x_1935_, 0);
v_isSharedCheck_1949_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_1949_ == 0)
{
v___x_1938_ = v___x_1935_;
v_isShared_1939_ = v_isSharedCheck_1949_;
goto v_resetjp_1937_;
}
else
{
lean_inc(v_a_1936_);
lean_dec(v___x_1935_);
v___x_1938_ = lean_box(0);
v_isShared_1939_ = v_isSharedCheck_1949_;
goto v_resetjp_1937_;
}
v_resetjp_1937_:
{
lean_object* v_fst_1940_; 
v_fst_1940_ = lean_ctor_get(v_a_1936_, 0);
if (!lean_is_scalar(v_fst_1940_))
{
lean_object* v_val_1945_; lean_object* v___x_1947_; 
lean_inc_ref(v_fst_1940_);
lean_dec(v_a_1936_);
v_val_1945_ = lean_ctor_get(v_fst_1940_, 0);
lean_inc(v_val_1945_);
lean_dec_ref_known(v_fst_1940_, 1);
if (v_isShared_1939_ == 0)
{
lean_ctor_set(v___x_1938_, 0, v_val_1945_);
v___x_1947_ = v___x_1938_;
goto v_reusejp_1946_;
}
else
{
lean_object* v_reuseFailAlloc_1948_; 
v_reuseFailAlloc_1948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1948_, 0, v_val_1945_);
v___x_1947_ = v_reuseFailAlloc_1948_;
goto v_reusejp_1946_;
}
v_reusejp_1946_:
{
return v___x_1947_;
}
}
else
{
lean_object* v_snd_1941_; lean_object* v___x_1943_; 
v_snd_1941_ = lean_ctor_get(v_a_1936_, 1);
lean_inc(v_snd_1941_);
lean_dec(v_a_1936_);
if (v_isShared_1939_ == 0)
{
lean_ctor_set(v___x_1938_, 0, v_snd_1941_);
v___x_1943_ = v___x_1938_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v_snd_1941_);
v___x_1943_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
return v___x_1943_;
}
}
}
}
else
{
lean_object* v_a_1950_; lean_object* v___x_1952_; uint8_t v_isShared_1953_; uint8_t v_isSharedCheck_1957_; 
v_a_1950_ = lean_ctor_get(v___x_1935_, 0);
v_isSharedCheck_1957_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1952_ = v___x_1935_;
v_isShared_1953_ = v_isSharedCheck_1957_;
goto v_resetjp_1951_;
}
else
{
lean_inc(v_a_1950_);
lean_dec(v___x_1935_);
v___x_1952_ = lean_box(0);
v_isShared_1953_ = v_isSharedCheck_1957_;
goto v_resetjp_1951_;
}
v_resetjp_1951_:
{
lean_object* v___x_1955_; 
if (v_isShared_1953_ == 0)
{
v___x_1955_ = v___x_1952_;
goto v_reusejp_1954_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v_a_1950_);
v___x_1955_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1954_;
}
v_reusejp_1954_:
{
return v___x_1955_;
}
}
}
}
}
}
else
{
lean_object* v_a_1959_; lean_object* v___x_1961_; uint8_t v_isShared_1962_; uint8_t v_isSharedCheck_1966_; 
v_a_1959_ = lean_ctor_get(v___x_1921_, 0);
v_isSharedCheck_1966_ = !lean_is_exclusive(v___x_1921_);
if (v_isSharedCheck_1966_ == 0)
{
v___x_1961_ = v___x_1921_;
v_isShared_1962_ = v_isSharedCheck_1966_;
goto v_resetjp_1960_;
}
else
{
lean_inc(v_a_1959_);
lean_dec(v___x_1921_);
v___x_1961_ = lean_box(0);
v_isShared_1962_ = v_isSharedCheck_1966_;
goto v_resetjp_1960_;
}
v_resetjp_1960_:
{
lean_object* v___x_1964_; 
if (v_isShared_1962_ == 0)
{
v___x_1964_ = v___x_1961_;
goto v_reusejp_1963_;
}
else
{
lean_object* v_reuseFailAlloc_1965_; 
v_reuseFailAlloc_1965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1965_, 0, v_a_1959_);
v___x_1964_ = v_reuseFailAlloc_1965_;
goto v_reusejp_1963_;
}
v_reusejp_1963_:
{
return v___x_1964_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1___boxed(lean_object* v_t_1967_, lean_object* v_init_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_){
_start:
{
lean_object* v_res_1974_; 
v_res_1974_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(v_t_1967_, v_init_1968_, v___y_1969_, v___y_1970_, v___y_1971_, v___y_1972_);
lean_dec(v___y_1972_);
lean_dec_ref(v___y_1971_);
lean_dec(v___y_1970_);
lean_dec_ref(v___y_1969_);
lean_dec_ref(v_t_1967_);
return v_res_1974_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0(void){
_start:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; 
v___x_1975_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3);
v___x_1976_ = lean_unsigned_to_nat(1u);
v___x_1977_ = lean_mk_empty_array_with_capacity(v___x_1976_);
v___x_1978_ = lean_array_push(v___x_1977_, v___x_1975_);
return v___x_1978_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(lean_object* v_tree_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_){
_start:
{
lean_object* v___x_1985_; 
v___x_1985_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(v_tree_1979_, v_a_1980_, v_a_1981_, v_a_1982_, v_a_1983_);
if (lean_ptr_tag(v___x_1985_) == 0)
{
lean_object* v_lctx_1986_; lean_object* v_a_1987_; lean_object* v_decls_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; 
v_lctx_1986_ = lean_ctor_get(v_a_1980_, 2);
v_a_1987_ = lean_ctor_get(v___x_1985_, 0);
lean_inc(v_a_1987_);
lean_dec_ref_known(v___x_1985_, 1);
v_decls_1988_ = lean_ctor_get(v_lctx_1986_, 1);
v___x_1989_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0);
v___x_1990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1990_, 0, v_a_1987_);
lean_ctor_set(v___x_1990_, 1, v___x_1989_);
v___x_1991_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(v_decls_1988_, v___x_1990_, v_a_1980_, v_a_1981_, v_a_1982_, v_a_1983_);
return v___x_1991_;
}
else
{
lean_object* v_a_1992_; lean_object* v___x_1994_; uint8_t v_isShared_1995_; uint8_t v_isSharedCheck_1999_; 
v_a_1992_ = lean_ctor_get(v___x_1985_, 0);
v_isSharedCheck_1999_ = !lean_is_exclusive(v___x_1985_);
if (v_isSharedCheck_1999_ == 0)
{
v___x_1994_ = v___x_1985_;
v_isShared_1995_ = v_isSharedCheck_1999_;
goto v_resetjp_1993_;
}
else
{
lean_inc(v_a_1992_);
lean_dec(v___x_1985_);
v___x_1994_ = lean_box(0);
v_isShared_1995_ = v_isSharedCheck_1999_;
goto v_resetjp_1993_;
}
v_resetjp_1993_:
{
lean_object* v___x_1997_; 
if (v_isShared_1995_ == 0)
{
v___x_1997_ = v___x_1994_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v_a_1992_);
v___x_1997_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
return v___x_1997_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___boxed(lean_object* v_tree_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_){
_start:
{
lean_object* v_res_2006_; 
v_res_2006_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(v_tree_2000_, v_a_2001_, v_a_2002_, v_a_2003_, v_a_2004_);
lean_dec(v_a_2004_);
lean_dec_ref(v_a_2003_);
lean_dec(v_a_2002_);
lean_dec_ref(v_a_2001_);
return v_res_2006_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(lean_object* v_index_2007_, lean_object* v_as_2008_, size_t v_sz_2009_, size_t v_i_2010_, lean_object* v_b_2011_){
_start:
{
lean_object* v_a_2013_; uint8_t v___x_2017_; 
v___x_2017_ = lean_usize_dec_lt(v_i_2010_, v_sz_2009_);
if (v___x_2017_ == 0)
{
return v_b_2011_;
}
else
{
lean_object* v_a_2018_; lean_object* v_snd_2019_; uint8_t v___x_2020_; 
v_a_2018_ = lean_array_uget_borrowed(v_as_2008_, v_i_2010_);
v_snd_2019_ = lean_ctor_get(v_a_2018_, 1);
v___x_2020_ = lean_unbox(v_snd_2019_);
if (v___x_2020_ == 0)
{
v_a_2013_ = v_b_2011_;
goto v___jp_2012_;
}
else
{
lean_object* v_fst_2021_; lean_object* v_nodes_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v_hyps_2025_; lean_object* v___x_2026_; 
v_fst_2021_ = lean_ctor_get(v_a_2018_, 0);
v_nodes_2022_ = lean_ctor_get(v_index_2007_, 1);
v___x_2023_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_2024_ = lean_array_get_borrowed(v___x_2023_, v_nodes_2022_, v_fst_2021_);
v_hyps_2025_ = lean_ctor_get(v___x_2024_, 0);
v___x_2026_ = l_Array_append___redArg(v_b_2011_, v_hyps_2025_);
v_a_2013_ = v___x_2026_;
goto v___jp_2012_;
}
}
v___jp_2012_:
{
size_t v___x_2014_; size_t v___x_2015_; 
v___x_2014_ = ((size_t)1ULL);
v___x_2015_ = lean_usize_add(v_i_2010_, v___x_2014_);
v_i_2010_ = v___x_2015_;
v_b_2011_ = v_a_2013_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3___boxed(lean_object* v_index_2027_, lean_object* v_as_2028_, lean_object* v_sz_2029_, lean_object* v_i_2030_, lean_object* v_b_2031_){
_start:
{
size_t v_sz_boxed_2032_; size_t v_i_boxed_2033_; lean_object* v_res_2034_; 
v_sz_boxed_2032_ = lean_unbox_usize(v_sz_2029_);
lean_dec(v_sz_2029_);
v_i_boxed_2033_ = lean_unbox_usize(v_i_2030_);
lean_dec(v_i_2030_);
v_res_2034_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(v_index_2027_, v_as_2028_, v_sz_boxed_2032_, v_i_boxed_2033_, v_b_2031_);
lean_dec_ref(v_as_2028_);
lean_dec_ref(v_index_2027_);
return v_res_2034_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(lean_object* v_index_2035_, lean_object* v_a_2036_, uint8_t v___y_2037_, lean_object* v_as_2038_, size_t v_sz_2039_, size_t v_i_2040_, lean_object* v_b_2041_){
_start:
{
lean_object* v_a_2043_; uint8_t v___x_2047_; 
v___x_2047_ = lean_usize_dec_lt(v_i_2040_, v_sz_2039_);
if (v___x_2047_ == 0)
{
return v_b_2041_;
}
else
{
lean_object* v_a_2048_; lean_object* v_fst_2049_; lean_object* v_snd_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2069_; 
v_a_2048_ = lean_array_uget(v_as_2038_, v_i_2040_);
v_fst_2049_ = lean_ctor_get(v_a_2048_, 0);
v_snd_2050_ = lean_ctor_get(v_a_2048_, 1);
v_isSharedCheck_2069_ = !lean_is_exclusive(v_a_2048_);
if (v_isSharedCheck_2069_ == 0)
{
v___x_2052_ = v_a_2048_;
v_isShared_2053_ = v_isSharedCheck_2069_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_snd_2050_);
lean_inc(v_fst_2049_);
lean_dec(v_a_2048_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2069_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v_nodes_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v_children_2057_; lean_object* v___x_2058_; 
v_nodes_2054_ = lean_ctor_get(v_index_2035_, 1);
v___x_2055_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_2056_ = lean_array_get_borrowed(v___x_2055_, v_nodes_2054_, v_fst_2049_);
lean_dec(v_fst_2049_);
v_children_2057_ = lean_ctor_get(v___x_2056_, 1);
v___x_2058_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_children_2057_, v_a_2036_);
if (lean_obj_tag(v___x_2058_) == 1)
{
lean_object* v_val_2059_; uint8_t v___y_2061_; uint8_t v___x_2067_; 
v_val_2059_ = lean_ctor_get(v___x_2058_, 0);
lean_inc(v_val_2059_);
lean_dec_ref_known(v___x_2058_, 1);
v___x_2067_ = lean_unbox(v_snd_2050_);
if (v___x_2067_ == 0)
{
lean_dec(v_snd_2050_);
v___y_2061_ = v___y_2037_;
goto v___jp_2060_;
}
else
{
uint8_t v___x_2068_; 
v___x_2068_ = lean_unbox(v_snd_2050_);
lean_dec(v_snd_2050_);
v___y_2061_ = v___x_2068_;
goto v___jp_2060_;
}
v___jp_2060_:
{
lean_object* v___x_2062_; lean_object* v___x_2064_; 
v___x_2062_ = lean_box(v___y_2061_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set(v___x_2052_, 1, v___x_2062_);
lean_ctor_set(v___x_2052_, 0, v_val_2059_);
v___x_2064_ = v___x_2052_;
goto v_reusejp_2063_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v_val_2059_);
lean_ctor_set(v_reuseFailAlloc_2066_, 1, v___x_2062_);
v___x_2064_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2063_;
}
v_reusejp_2063_:
{
lean_object* v___x_2065_; 
v___x_2065_ = lean_array_push(v_b_2041_, v___x_2064_);
v_a_2043_ = v___x_2065_;
goto v___jp_2042_;
}
}
}
else
{
lean_dec(v___x_2058_);
lean_del_object(v___x_2052_);
lean_dec(v_snd_2050_);
v_a_2043_ = v_b_2041_;
goto v___jp_2042_;
}
}
}
v___jp_2042_:
{
size_t v___x_2044_; size_t v___x_2045_; 
v___x_2044_ = ((size_t)1ULL);
v___x_2045_ = lean_usize_add(v_i_2040_, v___x_2044_);
v_i_2040_ = v___x_2045_;
v_b_2041_ = v_a_2043_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0___boxed(lean_object* v_index_2070_, lean_object* v_a_2071_, lean_object* v___y_2072_, lean_object* v_as_2073_, lean_object* v_sz_2074_, lean_object* v_i_2075_, lean_object* v_b_2076_){
_start:
{
uint8_t v___y_1061__boxed_2077_; size_t v_sz_boxed_2078_; size_t v_i_boxed_2079_; lean_object* v_res_2080_; 
v___y_1061__boxed_2077_ = lean_unbox(v___y_2072_);
v_sz_boxed_2078_ = lean_unbox_usize(v_sz_2074_);
lean_dec(v_sz_2074_);
v_i_boxed_2079_ = lean_unbox_usize(v_i_2075_);
lean_dec(v_i_2075_);
v_res_2080_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(v_index_2070_, v_a_2071_, v___y_1061__boxed_2077_, v_as_2073_, v_sz_boxed_2078_, v_i_boxed_2079_, v_b_2076_);
lean_dec_ref(v_as_2073_);
lean_dec_ref(v_a_2071_);
lean_dec_ref(v_index_2070_);
return v_res_2080_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(lean_object* v_index_2081_, lean_object* v_test_2082_, lean_object* v_as_2083_, size_t v_sz_2084_, size_t v_i_2085_, lean_object* v_b_2086_){
_start:
{
uint8_t v___x_2087_; 
v___x_2087_ = lean_usize_dec_lt(v_i_2085_, v_sz_2084_);
if (v___x_2087_ == 0)
{
return v_b_2086_;
}
else
{
lean_object* v_a_2088_; uint8_t v___y_2090_; lean_object* v_fst_2097_; lean_object* v_snd_2098_; lean_object* v_fst_2099_; lean_object* v_snd_2100_; uint8_t v___x_2101_; 
v_a_2088_ = lean_array_uget_borrowed(v_as_2083_, v_i_2085_);
v_fst_2097_ = lean_ctor_get(v_a_2088_, 0);
v_snd_2098_ = lean_ctor_get(v_a_2088_, 1);
v_fst_2099_ = lean_ctor_get(v_test_2082_, 0);
v_snd_2100_ = lean_ctor_get(v_test_2082_, 1);
v___x_2101_ = l_Lean_instBEqFVarId_beq(v_fst_2097_, v_fst_2099_);
if (v___x_2101_ == 0)
{
v___y_2090_ = v___x_2101_;
goto v___jp_2089_;
}
else
{
uint8_t v___x_2102_; 
v___x_2102_ = lean_expr_eqv(v_snd_2098_, v_snd_2100_);
v___y_2090_ = v___x_2102_;
goto v___jp_2089_;
}
v___jp_2089_:
{
size_t v_sz_2091_; size_t v___x_2092_; lean_object* v___x_2093_; size_t v___x_2094_; size_t v___x_2095_; 
v_sz_2091_ = lean_array_size(v_b_2086_);
v___x_2092_ = ((size_t)0ULL);
lean_inc_ref(v_b_2086_);
v___x_2093_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(v_index_2081_, v_a_2088_, v___y_2090_, v_b_2086_, v_sz_2091_, v___x_2092_, v_b_2086_);
lean_dec_ref(v_b_2086_);
v___x_2094_ = ((size_t)1ULL);
v___x_2095_ = lean_usize_add(v_i_2085_, v___x_2094_);
v_i_2085_ = v___x_2095_;
v_b_2086_ = v___x_2093_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2___boxed(lean_object* v_index_2103_, lean_object* v_test_2104_, lean_object* v_as_2105_, lean_object* v_sz_2106_, lean_object* v_i_2107_, lean_object* v_b_2108_){
_start:
{
size_t v_sz_boxed_2109_; size_t v_i_boxed_2110_; lean_object* v_res_2111_; 
v_sz_boxed_2109_ = lean_unbox_usize(v_sz_2106_);
lean_dec(v_sz_2106_);
v_i_boxed_2110_ = lean_unbox_usize(v_i_2107_);
lean_dec(v_i_2107_);
v_res_2111_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(v_index_2103_, v_test_2104_, v_as_2105_, v_sz_boxed_2109_, v_i_boxed_2110_, v_b_2108_);
lean_dec_ref(v_as_2105_);
lean_dec_ref(v_test_2104_);
lean_dec_ref(v_index_2103_);
return v_res_2111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(lean_object* v_index_2112_, lean_object* v_as_2113_, size_t v_i_2114_, size_t v_stop_2115_, lean_object* v_b_2116_){
_start:
{
lean_object* v___y_2118_; uint8_t v___x_2122_; 
v___x_2122_ = lean_usize_dec_eq(v_i_2114_, v_stop_2115_);
if (v___x_2122_ == 0)
{
lean_object* v___x_2123_; lean_object* v_test_2124_; lean_object* v_varPos_2125_; lean_object* v_fst_2126_; uint8_t v___x_2127_; 
v___x_2123_ = lean_array_uget_borrowed(v_as_2113_, v_i_2114_);
v_test_2124_ = lean_ctor_get(v___x_2123_, 0);
v_varPos_2125_ = lean_ctor_get(v_index_2112_, 0);
v_fst_2126_ = lean_ctor_get(v_test_2124_, 0);
v___x_2127_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_varPos_2125_, v_fst_2126_);
if (v___x_2127_ == 0)
{
v___y_2118_ = v_b_2116_;
goto v___jp_2117_;
}
else
{
lean_object* v___x_2128_; 
lean_inc_ref(v_test_2124_);
v___x_2128_ = lean_array_push(v_b_2116_, v_test_2124_);
v___y_2118_ = v___x_2128_;
goto v___jp_2117_;
}
}
else
{
return v_b_2116_;
}
v___jp_2117_:
{
size_t v___x_2119_; size_t v___x_2120_; 
v___x_2119_ = ((size_t)1ULL);
v___x_2120_ = lean_usize_add(v_i_2114_, v___x_2119_);
v_i_2114_ = v___x_2120_;
v_b_2116_ = v___y_2118_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1___boxed(lean_object* v_index_2129_, lean_object* v_as_2130_, lean_object* v_i_2131_, lean_object* v_stop_2132_, lean_object* v_b_2133_){
_start:
{
size_t v_i_boxed_2134_; size_t v_stop_boxed_2135_; lean_object* v_res_2136_; 
v_i_boxed_2134_ = lean_unbox_usize(v_i_2131_);
lean_dec(v_i_2131_);
v_stop_boxed_2135_ = lean_unbox_usize(v_stop_2132_);
lean_dec(v_stop_2132_);
v_res_2136_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_2129_, v_as_2130_, v_i_boxed_2134_, v_stop_boxed_2135_, v_b_2133_);
lean_dec_ref(v_as_2130_);
lean_dec_ref(v_index_2129_);
return v_res_2136_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(lean_object* v_index_2137_, lean_object* v_as_2138_, lean_object* v_start_2139_, lean_object* v_stop_2140_){
_start:
{
lean_object* v___x_2141_; uint8_t v___x_2142_; 
v___x_2141_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0));
v___x_2142_ = lean_nat_dec_lt(v_start_2139_, v_stop_2140_);
if (v___x_2142_ == 0)
{
return v___x_2141_;
}
else
{
lean_object* v___x_2143_; uint8_t v___x_2144_; 
v___x_2143_ = lean_array_get_size(v_as_2138_);
v___x_2144_ = lean_nat_dec_le(v_stop_2140_, v___x_2143_);
if (v___x_2144_ == 0)
{
uint8_t v___x_2145_; 
v___x_2145_ = lean_nat_dec_lt(v_start_2139_, v___x_2143_);
if (v___x_2145_ == 0)
{
return v___x_2141_;
}
else
{
size_t v___x_2146_; size_t v___x_2147_; lean_object* v___x_2148_; 
v___x_2146_ = lean_usize_of_nat(v_start_2139_);
v___x_2147_ = lean_usize_of_nat(v___x_2143_);
v___x_2148_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_2137_, v_as_2138_, v___x_2146_, v___x_2147_, v___x_2141_);
return v___x_2148_;
}
}
else
{
size_t v___x_2149_; size_t v___x_2150_; lean_object* v___x_2151_; 
v___x_2149_ = lean_usize_of_nat(v_start_2139_);
v___x_2150_ = lean_usize_of_nat(v_stop_2140_);
v___x_2151_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_2137_, v_as_2138_, v___x_2149_, v___x_2150_, v___x_2141_);
return v___x_2151_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1___boxed(lean_object* v_index_2152_, lean_object* v_as_2153_, lean_object* v_start_2154_, lean_object* v_stop_2155_){
_start:
{
lean_object* v_res_2156_; 
v_res_2156_ = l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(v_index_2152_, v_as_2153_, v_start_2154_, v_stop_2155_);
lean_dec(v_stop_2155_);
lean_dec(v_start_2154_);
lean_dec_ref(v_as_2153_);
lean_dec_ref(v_index_2152_);
return v_res_2156_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(lean_object* v_index_2165_, lean_object* v_kept_2166_, lean_object* v_test_2167_){
_start:
{
lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v_tests_2170_; lean_object* v_active_2171_; lean_object* v___x_2172_; size_t v_sz_2173_; size_t v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; size_t v_sz_2177_; lean_object* v___x_2178_; 
v___x_2168_ = lean_unsigned_to_nat(0u);
v___x_2169_ = lean_array_get_size(v_kept_2166_);
v_tests_2170_ = l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(v_index_2165_, v_kept_2166_, v___x_2168_, v___x_2169_);
v_active_2171_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___closed__1));
lean_inc_ref(v_index_2165_);
v___x_2172_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(v_index_2165_, v_tests_2170_);
v_sz_2173_ = lean_array_size(v___x_2172_);
v___x_2174_ = ((size_t)0ULL);
v___x_2175_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(v_index_2165_, v_test_2167_, v___x_2172_, v_sz_2173_, v___x_2174_, v_active_2171_);
lean_dec_ref(v___x_2172_);
v___x_2176_ = ((lean_object*)(l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__0));
v_sz_2177_ = lean_array_size(v___x_2175_);
v___x_2178_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(v_index_2165_, v___x_2175_, v_sz_2177_, v___x_2174_, v___x_2176_);
lean_dec_ref(v___x_2175_);
lean_dec_ref(v_index_2165_);
return v___x_2178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___boxed(lean_object* v_index_2179_, lean_object* v_kept_2180_, lean_object* v_test_2181_){
_start:
{
lean_object* v_res_2182_; 
v_res_2182_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(v_index_2179_, v_kept_2180_, v_test_2181_);
lean_dec_ref(v_test_2181_);
lean_dec_ref(v_kept_2180_);
return v_res_2182_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(lean_object* v_mvarId_2183_, lean_object* v_x_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_){
_start:
{
lean_object* v___x_2190_; 
v___x_2190_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2183_, v_x_2184_, v___y_2185_, v___y_2186_, v___y_2187_, v___y_2188_);
if (lean_ptr_tag(v___x_2190_) == 0)
{
lean_object* v_a_2191_; lean_object* v___x_2193_; uint8_t v_isShared_2194_; uint8_t v_isSharedCheck_2198_; 
v_a_2191_ = lean_ctor_get(v___x_2190_, 0);
v_isSharedCheck_2198_ = !lean_is_exclusive(v___x_2190_);
if (v_isSharedCheck_2198_ == 0)
{
v___x_2193_ = v___x_2190_;
v_isShared_2194_ = v_isSharedCheck_2198_;
goto v_resetjp_2192_;
}
else
{
lean_inc(v_a_2191_);
lean_dec(v___x_2190_);
v___x_2193_ = lean_box(0);
v_isShared_2194_ = v_isSharedCheck_2198_;
goto v_resetjp_2192_;
}
v_resetjp_2192_:
{
lean_object* v___x_2196_; 
if (v_isShared_2194_ == 0)
{
v___x_2196_ = v___x_2193_;
goto v_reusejp_2195_;
}
else
{
lean_object* v_reuseFailAlloc_2197_; 
v_reuseFailAlloc_2197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2197_, 0, v_a_2191_);
v___x_2196_ = v_reuseFailAlloc_2197_;
goto v_reusejp_2195_;
}
v_reusejp_2195_:
{
return v___x_2196_;
}
}
}
else
{
lean_object* v_a_2199_; lean_object* v___x_2201_; uint8_t v_isShared_2202_; uint8_t v_isSharedCheck_2206_; 
v_a_2199_ = lean_ctor_get(v___x_2190_, 0);
v_isSharedCheck_2206_ = !lean_is_exclusive(v___x_2190_);
if (v_isSharedCheck_2206_ == 0)
{
v___x_2201_ = v___x_2190_;
v_isShared_2202_ = v_isSharedCheck_2206_;
goto v_resetjp_2200_;
}
else
{
lean_inc(v_a_2199_);
lean_dec(v___x_2190_);
v___x_2201_ = lean_box(0);
v_isShared_2202_ = v_isSharedCheck_2206_;
goto v_resetjp_2200_;
}
v_resetjp_2200_:
{
lean_object* v___x_2204_; 
if (v_isShared_2202_ == 0)
{
v___x_2204_ = v___x_2201_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2205_; 
v_reuseFailAlloc_2205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2205_, 0, v_a_2199_);
v___x_2204_ = v_reuseFailAlloc_2205_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
return v___x_2204_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg___boxed(lean_object* v_mvarId_2207_, lean_object* v_x_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_){
_start:
{
lean_object* v_res_2214_; 
v_res_2214_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2207_, v_x_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_);
lean_dec(v___y_2212_);
lean_dec_ref(v___y_2211_);
lean_dec(v___y_2210_);
lean_dec_ref(v___y_2209_);
return v_res_2214_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2(lean_object* v_00_u03b1_2215_, lean_object* v_mvarId_2216_, lean_object* v_x_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_){
_start:
{
lean_object* v___x_2223_; 
v___x_2223_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2216_, v_x_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_);
return v___x_2223_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___boxed(lean_object* v_00_u03b1_2224_, lean_object* v_mvarId_2225_, lean_object* v_x_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_){
_start:
{
lean_object* v_res_2232_; 
v_res_2232_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2(v_00_u03b1_2224_, v_mvarId_2225_, v_x_2226_, v___y_2227_, v___y_2228_, v___y_2229_, v___y_2230_);
lean_dec(v___y_2230_);
lean_dec_ref(v___y_2229_);
lean_dec(v___y_2228_);
lean_dec_ref(v___y_2227_);
return v_res_2232_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_2233_, lean_object* v_x_2234_, lean_object* v_x_2235_, lean_object* v_x_2236_){
_start:
{
lean_object* v_ks_2237_; lean_object* v_vs_2238_; lean_object* v___x_2240_; uint8_t v_isShared_2241_; uint8_t v_isSharedCheck_2262_; 
v_ks_2237_ = lean_ctor_get(v_x_2233_, 0);
v_vs_2238_ = lean_ctor_get(v_x_2233_, 1);
v_isSharedCheck_2262_ = !lean_is_exclusive(v_x_2233_);
if (v_isSharedCheck_2262_ == 0)
{
v___x_2240_ = v_x_2233_;
v_isShared_2241_ = v_isSharedCheck_2262_;
goto v_resetjp_2239_;
}
else
{
lean_inc(v_vs_2238_);
lean_inc(v_ks_2237_);
lean_dec(v_x_2233_);
v___x_2240_ = lean_box(0);
v_isShared_2241_ = v_isSharedCheck_2262_;
goto v_resetjp_2239_;
}
v_resetjp_2239_:
{
lean_object* v___x_2242_; uint8_t v___x_2243_; 
v___x_2242_ = lean_array_get_size(v_ks_2237_);
v___x_2243_ = lean_nat_dec_lt(v_x_2234_, v___x_2242_);
if (v___x_2243_ == 0)
{
lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2247_; 
lean_dec(v_x_2234_);
v___x_2244_ = lean_array_push(v_ks_2237_, v_x_2235_);
v___x_2245_ = lean_array_push(v_vs_2238_, v_x_2236_);
if (v_isShared_2241_ == 0)
{
lean_ctor_set(v___x_2240_, 1, v___x_2245_);
lean_ctor_set(v___x_2240_, 0, v___x_2244_);
v___x_2247_ = v___x_2240_;
goto v_reusejp_2246_;
}
else
{
lean_object* v_reuseFailAlloc_2248_; 
v_reuseFailAlloc_2248_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2248_, 0, v___x_2244_);
lean_ctor_set(v_reuseFailAlloc_2248_, 1, v___x_2245_);
v___x_2247_ = v_reuseFailAlloc_2248_;
goto v_reusejp_2246_;
}
v_reusejp_2246_:
{
return v___x_2247_;
}
}
else
{
lean_object* v_k_x27_2249_; uint8_t v___x_2250_; 
v_k_x27_2249_ = lean_array_fget_borrowed(v_ks_2237_, v_x_2234_);
v___x_2250_ = l_Lean_instBEqMVarId_beq(v_x_2235_, v_k_x27_2249_);
if (v___x_2250_ == 0)
{
lean_object* v___x_2252_; 
if (v_isShared_2241_ == 0)
{
v___x_2252_ = v___x_2240_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2256_; 
v_reuseFailAlloc_2256_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2256_, 0, v_ks_2237_);
lean_ctor_set(v_reuseFailAlloc_2256_, 1, v_vs_2238_);
v___x_2252_ = v_reuseFailAlloc_2256_;
goto v_reusejp_2251_;
}
v_reusejp_2251_:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; 
v___x_2253_ = lean_unsigned_to_nat(1u);
v___x_2254_ = lean_nat_add(v_x_2234_, v___x_2253_);
lean_dec(v_x_2234_);
v_x_2233_ = v___x_2252_;
v_x_2234_ = v___x_2254_;
goto _start;
}
}
else
{
lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2260_; 
v___x_2257_ = lean_array_fset(v_ks_2237_, v_x_2234_, v_x_2235_);
v___x_2258_ = lean_array_fset(v_vs_2238_, v_x_2234_, v_x_2236_);
lean_dec(v_x_2234_);
if (v_isShared_2241_ == 0)
{
lean_ctor_set(v___x_2240_, 1, v___x_2258_);
lean_ctor_set(v___x_2240_, 0, v___x_2257_);
v___x_2260_ = v___x_2240_;
goto v_reusejp_2259_;
}
else
{
lean_object* v_reuseFailAlloc_2261_; 
v_reuseFailAlloc_2261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2261_, 0, v___x_2257_);
lean_ctor_set(v_reuseFailAlloc_2261_, 1, v___x_2258_);
v___x_2260_ = v_reuseFailAlloc_2261_;
goto v_reusejp_2259_;
}
v_reusejp_2259_:
{
return v___x_2260_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(lean_object* v_n_2263_, lean_object* v_k_2264_, lean_object* v_v_2265_){
_start:
{
lean_object* v___x_2266_; lean_object* v___x_2267_; 
v___x_2266_ = lean_unsigned_to_nat(0u);
v___x_2267_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_n_2263_, v___x_2266_, v_k_2264_, v_v_2265_);
return v___x_2267_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2268_; 
v___x_2268_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(lean_object* v_x_2269_, size_t v_x_2270_, size_t v_x_2271_, lean_object* v_x_2272_, lean_object* v_x_2273_){
_start:
{
if (lean_ptr_tag(v_x_2269_) == 0)
{
lean_object* v_es_2274_; size_t v___x_2275_; size_t v___x_2276_; lean_object* v_j_2277_; lean_object* v___x_2278_; uint8_t v___x_2279_; 
v_es_2274_ = lean_ctor_get(v_x_2269_, 0);
v___x_2275_ = ((size_t)31ULL);
v___x_2276_ = lean_usize_land(v_x_2270_, v___x_2275_);
v_j_2277_ = lean_usize_to_nat(v___x_2276_);
v___x_2278_ = lean_array_get_size(v_es_2274_);
v___x_2279_ = lean_nat_dec_lt(v_j_2277_, v___x_2278_);
if (v___x_2279_ == 0)
{
lean_dec(v_j_2277_);
lean_dec(v_x_2273_);
lean_dec(v_x_2272_);
return v_x_2269_;
}
else
{
lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2319_; 
lean_inc_ref(v_es_2274_);
v_isSharedCheck_2319_ = !lean_is_exclusive(v_x_2269_);
if (v_isSharedCheck_2319_ == 0)
{
lean_object* v_unused_2320_; 
v_unused_2320_ = lean_ctor_get(v_x_2269_, 0);
lean_dec(v_unused_2320_);
v___x_2281_ = v_x_2269_;
v_isShared_2282_ = v_isSharedCheck_2319_;
goto v_resetjp_2280_;
}
else
{
lean_dec(v_x_2269_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2319_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v_xs_2283_; lean_object* v_v_2284_; lean_object* v___x_2285_; lean_object* v_xs_x27_2286_; lean_object* v___y_2288_; 
v_xs_2283_ = lean_ensure_exclusive_array(v_es_2274_);
v_v_2284_ = lean_array_fget_borrowed(v_xs_2283_, v_j_2277_);
v___x_2285_ = lean_box(0);
v_xs_x27_2286_ = lean_array_fset_exclusive_no_dec(v_xs_2283_, v_j_2277_, v___x_2285_);
switch(lean_obj_tag(v_v_2284_))
{
case 0:
{
lean_object* v_key_2293_; lean_object* v_val_2294_; lean_object* v___x_2296_; uint8_t v_isShared_2297_; uint8_t v_isSharedCheck_2304_; 
v_key_2293_ = lean_ctor_get(v_v_2284_, 0);
v_val_2294_ = lean_ctor_get(v_v_2284_, 1);
v_isSharedCheck_2304_ = !lean_is_exclusive(v_v_2284_);
if (v_isSharedCheck_2304_ == 0)
{
v___x_2296_ = v_v_2284_;
v_isShared_2297_ = v_isSharedCheck_2304_;
goto v_resetjp_2295_;
}
else
{
lean_inc(v_val_2294_);
lean_inc(v_key_2293_);
lean_dec(v_v_2284_);
v___x_2296_ = lean_box(0);
v_isShared_2297_ = v_isSharedCheck_2304_;
goto v_resetjp_2295_;
}
v_resetjp_2295_:
{
uint8_t v___x_2298_; 
v___x_2298_ = l_Lean_instBEqMVarId_beq(v_x_2272_, v_key_2293_);
if (v___x_2298_ == 0)
{
lean_object* v___x_2299_; lean_object* v___x_2300_; 
lean_del_object(v___x_2296_);
v___x_2299_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2293_, v_val_2294_, v_x_2272_, v_x_2273_);
v___x_2300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2300_, 0, v___x_2299_);
v___y_2288_ = v___x_2300_;
goto v___jp_2287_;
}
else
{
lean_object* v___x_2302_; 
lean_dec(v_val_2294_);
lean_dec(v_key_2293_);
if (v_isShared_2297_ == 0)
{
lean_ctor_set(v___x_2296_, 1, v_x_2273_);
lean_ctor_set(v___x_2296_, 0, v_x_2272_);
v___x_2302_ = v___x_2296_;
goto v_reusejp_2301_;
}
else
{
lean_object* v_reuseFailAlloc_2303_; 
v_reuseFailAlloc_2303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2303_, 0, v_x_2272_);
lean_ctor_set(v_reuseFailAlloc_2303_, 1, v_x_2273_);
v___x_2302_ = v_reuseFailAlloc_2303_;
goto v_reusejp_2301_;
}
v_reusejp_2301_:
{
v___y_2288_ = v___x_2302_;
goto v___jp_2287_;
}
}
}
}
case 1:
{
lean_object* v_node_2305_; lean_object* v___x_2307_; uint8_t v_isShared_2308_; uint8_t v_isSharedCheck_2317_; 
v_node_2305_ = lean_ctor_get(v_v_2284_, 0);
v_isSharedCheck_2317_ = !lean_is_exclusive(v_v_2284_);
if (v_isSharedCheck_2317_ == 0)
{
v___x_2307_ = v_v_2284_;
v_isShared_2308_ = v_isSharedCheck_2317_;
goto v_resetjp_2306_;
}
else
{
lean_inc(v_node_2305_);
lean_dec(v_v_2284_);
v___x_2307_ = lean_box(0);
v_isShared_2308_ = v_isSharedCheck_2317_;
goto v_resetjp_2306_;
}
v_resetjp_2306_:
{
size_t v___x_2309_; size_t v___x_2310_; size_t v___x_2311_; size_t v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2315_; 
v___x_2309_ = ((size_t)5ULL);
v___x_2310_ = lean_usize_shift_right(v_x_2270_, v___x_2309_);
v___x_2311_ = ((size_t)1ULL);
v___x_2312_ = lean_usize_add(v_x_2271_, v___x_2311_);
v___x_2313_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_node_2305_, v___x_2310_, v___x_2312_, v_x_2272_, v_x_2273_);
if (v_isShared_2308_ == 0)
{
lean_ctor_set(v___x_2307_, 0, v___x_2313_);
v___x_2315_ = v___x_2307_;
goto v_reusejp_2314_;
}
else
{
lean_object* v_reuseFailAlloc_2316_; 
v_reuseFailAlloc_2316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2316_, 0, v___x_2313_);
v___x_2315_ = v_reuseFailAlloc_2316_;
goto v_reusejp_2314_;
}
v_reusejp_2314_:
{
v___y_2288_ = v___x_2315_;
goto v___jp_2287_;
}
}
}
case 2:
{
lean_object* v___x_2318_; 
v___x_2318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2318_, 0, v_x_2272_);
lean_ctor_set(v___x_2318_, 1, v_x_2273_);
v___y_2288_ = v___x_2318_;
goto v___jp_2287_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2287_:
{
lean_object* v___x_2289_; lean_object* v___x_2291_; 
v___x_2289_ = lean_array_fset(v_xs_x27_2286_, v_j_2277_, v___y_2288_);
lean_dec(v_j_2277_);
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 0, v___x_2289_);
v___x_2291_ = v___x_2281_;
goto v_reusejp_2290_;
}
else
{
lean_object* v_reuseFailAlloc_2292_; 
v_reuseFailAlloc_2292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2292_, 0, v___x_2289_);
v___x_2291_ = v_reuseFailAlloc_2292_;
goto v_reusejp_2290_;
}
v_reusejp_2290_:
{
return v___x_2291_;
}
}
}
}
}
else
{
lean_object* v_ks_2321_; lean_object* v_vs_2322_; lean_object* v___x_2324_; uint8_t v_isShared_2325_; uint8_t v_isSharedCheck_2340_; 
v_ks_2321_ = lean_ctor_get(v_x_2269_, 0);
v_vs_2322_ = lean_ctor_get(v_x_2269_, 1);
v_isSharedCheck_2340_ = !lean_is_exclusive(v_x_2269_);
if (v_isSharedCheck_2340_ == 0)
{
v___x_2324_ = v_x_2269_;
v_isShared_2325_ = v_isSharedCheck_2340_;
goto v_resetjp_2323_;
}
else
{
lean_inc(v_vs_2322_);
lean_inc(v_ks_2321_);
lean_dec(v_x_2269_);
v___x_2324_ = lean_box(0);
v_isShared_2325_ = v_isSharedCheck_2340_;
goto v_resetjp_2323_;
}
v_resetjp_2323_:
{
lean_object* v___x_2327_; 
if (v_isShared_2325_ == 0)
{
v___x_2327_ = v___x_2324_;
goto v_reusejp_2326_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v_ks_2321_);
lean_ctor_set(v_reuseFailAlloc_2339_, 1, v_vs_2322_);
v___x_2327_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2326_;
}
v_reusejp_2326_:
{
lean_object* v_newNode_2328_; size_t v___x_2329_; uint8_t v___x_2330_; 
v_newNode_2328_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(v___x_2327_, v_x_2272_, v_x_2273_);
v___x_2329_ = ((size_t)7ULL);
v___x_2330_ = lean_usize_dec_le(v___x_2329_, v_x_2271_);
if (v___x_2330_ == 0)
{
lean_object* v___x_2331_; lean_object* v___x_2332_; uint8_t v___x_2333_; 
v___x_2331_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2328_);
v___x_2332_ = lean_unsigned_to_nat(4u);
v___x_2333_ = lean_nat_dec_lt(v___x_2331_, v___x_2332_);
lean_dec(v___x_2331_);
if (v___x_2333_ == 0)
{
lean_object* v_ks_2334_; lean_object* v_vs_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; 
v_ks_2334_ = lean_ctor_get(v_newNode_2328_, 0);
lean_inc_ref(v_ks_2334_);
v_vs_2335_ = lean_ctor_get(v_newNode_2328_, 1);
lean_inc_ref(v_vs_2335_);
lean_dec_ref(v_newNode_2328_);
v___x_2336_ = lean_unsigned_to_nat(0u);
v___x_2337_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_2338_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_x_2271_, v_ks_2334_, v_vs_2335_, v___x_2336_, v___x_2337_);
lean_dec_ref(v_vs_2335_);
lean_dec_ref(v_ks_2334_);
return v___x_2338_;
}
else
{
return v_newNode_2328_;
}
}
else
{
return v_newNode_2328_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(size_t v_depth_2341_, lean_object* v_keys_2342_, lean_object* v_vals_2343_, lean_object* v_i_2344_, lean_object* v_entries_2345_){
_start:
{
lean_object* v___x_2346_; uint8_t v___x_2347_; 
v___x_2346_ = lean_array_get_size(v_keys_2342_);
v___x_2347_ = lean_nat_dec_lt(v_i_2344_, v___x_2346_);
if (v___x_2347_ == 0)
{
lean_dec(v_i_2344_);
return v_entries_2345_;
}
else
{
lean_object* v_k_2348_; lean_object* v_v_2349_; uint64_t v___x_2350_; size_t v_h_2351_; size_t v___x_2352_; lean_object* v___x_2353_; size_t v___x_2354_; size_t v___x_2355_; size_t v___x_2356_; size_t v_h_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; 
v_k_2348_ = lean_array_fget_borrowed(v_keys_2342_, v_i_2344_);
v_v_2349_ = lean_array_fget_borrowed(v_vals_2343_, v_i_2344_);
v___x_2350_ = l_Lean_instHashableMVarId_hash(v_k_2348_);
v_h_2351_ = lean_uint64_to_usize(v___x_2350_);
v___x_2352_ = ((size_t)5ULL);
v___x_2353_ = lean_unsigned_to_nat(1u);
v___x_2354_ = ((size_t)1ULL);
v___x_2355_ = lean_usize_sub(v_depth_2341_, v___x_2354_);
v___x_2356_ = lean_usize_mul(v___x_2352_, v___x_2355_);
v_h_2357_ = lean_usize_shift_right(v_h_2351_, v___x_2356_);
v___x_2358_ = lean_nat_add(v_i_2344_, v___x_2353_);
lean_dec(v_i_2344_);
lean_inc(v_v_2349_);
lean_inc(v_k_2348_);
v___x_2359_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_entries_2345_, v_h_2357_, v_depth_2341_, v_k_2348_, v_v_2349_);
v_i_2344_ = v___x_2358_;
v_entries_2345_ = v___x_2359_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_depth_2361_, lean_object* v_keys_2362_, lean_object* v_vals_2363_, lean_object* v_i_2364_, lean_object* v_entries_2365_){
_start:
{
size_t v_depth_boxed_2366_; lean_object* v_res_2367_; 
v_depth_boxed_2366_ = lean_unbox_usize(v_depth_2361_);
lean_dec(v_depth_2361_);
v_res_2367_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_boxed_2366_, v_keys_2362_, v_vals_2363_, v_i_2364_, v_entries_2365_);
lean_dec_ref(v_vals_2363_);
lean_dec_ref(v_keys_2362_);
return v_res_2367_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_2368_, lean_object* v_x_2369_, lean_object* v_x_2370_, lean_object* v_x_2371_, lean_object* v_x_2372_){
_start:
{
size_t v_x_2291__boxed_2373_; size_t v_x_2292__boxed_2374_; lean_object* v_res_2375_; 
v_x_2291__boxed_2373_ = lean_unbox_usize(v_x_2369_);
lean_dec(v_x_2369_);
v_x_2292__boxed_2374_ = lean_unbox_usize(v_x_2370_);
lean_dec(v_x_2370_);
v_res_2375_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2368_, v_x_2291__boxed_2373_, v_x_2292__boxed_2374_, v_x_2371_, v_x_2372_);
return v_res_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(lean_object* v_x_2376_, lean_object* v_x_2377_, lean_object* v_x_2378_){
_start:
{
uint64_t v___x_2379_; size_t v___x_2380_; size_t v___x_2381_; lean_object* v___x_2382_; 
v___x_2379_ = l_Lean_instHashableMVarId_hash(v_x_2377_);
v___x_2380_ = lean_uint64_to_usize(v___x_2379_);
v___x_2381_ = ((size_t)1ULL);
v___x_2382_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2376_, v___x_2380_, v___x_2381_, v_x_2377_, v_x_2378_);
return v___x_2382_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(lean_object* v_mvarId_2383_, lean_object* v_val_2384_, lean_object* v___y_2385_){
_start:
{
lean_object* v___x_2387_; lean_object* v_mctx_2388_; lean_object* v_cache_2389_; lean_object* v_zetaDeltaFVarIds_2390_; lean_object* v_postponed_2391_; lean_object* v_diag_2392_; lean_object* v___x_2394_; uint8_t v_isShared_2395_; uint8_t v_isSharedCheck_2421_; 
v___x_2387_ = lean_st_ref_take(v___y_2385_);
v_mctx_2388_ = lean_ctor_get(v___x_2387_, 0);
v_cache_2389_ = lean_ctor_get(v___x_2387_, 1);
v_zetaDeltaFVarIds_2390_ = lean_ctor_get(v___x_2387_, 2);
v_postponed_2391_ = lean_ctor_get(v___x_2387_, 3);
v_diag_2392_ = lean_ctor_get(v___x_2387_, 4);
v_isSharedCheck_2421_ = !lean_is_exclusive(v___x_2387_);
if (v_isSharedCheck_2421_ == 0)
{
v___x_2394_ = v___x_2387_;
v_isShared_2395_ = v_isSharedCheck_2421_;
goto v_resetjp_2393_;
}
else
{
lean_inc(v_diag_2392_);
lean_inc(v_postponed_2391_);
lean_inc(v_zetaDeltaFVarIds_2390_);
lean_inc(v_cache_2389_);
lean_inc(v_mctx_2388_);
lean_dec(v___x_2387_);
v___x_2394_ = lean_box(0);
v_isShared_2395_ = v_isSharedCheck_2421_;
goto v_resetjp_2393_;
}
v_resetjp_2393_:
{
lean_object* v_depth_2396_; lean_object* v_levelAssignDepth_2397_; lean_object* v_lmvarCounter_2398_; lean_object* v_mvarCounter_2399_; lean_object* v_lDecls_2400_; lean_object* v_decls_2401_; lean_object* v_userNames_2402_; lean_object* v_lAssignment_2403_; lean_object* v_eAssignment_2404_; lean_object* v_dAssignment_2405_; lean_object* v_instanceTypedMVars_2406_; lean_object* v___x_2408_; uint8_t v_isShared_2409_; uint8_t v_isSharedCheck_2420_; 
v_depth_2396_ = lean_ctor_get(v_mctx_2388_, 0);
v_levelAssignDepth_2397_ = lean_ctor_get(v_mctx_2388_, 1);
v_lmvarCounter_2398_ = lean_ctor_get(v_mctx_2388_, 2);
v_mvarCounter_2399_ = lean_ctor_get(v_mctx_2388_, 3);
v_lDecls_2400_ = lean_ctor_get(v_mctx_2388_, 4);
v_decls_2401_ = lean_ctor_get(v_mctx_2388_, 5);
v_userNames_2402_ = lean_ctor_get(v_mctx_2388_, 6);
v_lAssignment_2403_ = lean_ctor_get(v_mctx_2388_, 7);
v_eAssignment_2404_ = lean_ctor_get(v_mctx_2388_, 8);
v_dAssignment_2405_ = lean_ctor_get(v_mctx_2388_, 9);
v_instanceTypedMVars_2406_ = lean_ctor_get(v_mctx_2388_, 10);
v_isSharedCheck_2420_ = !lean_is_exclusive(v_mctx_2388_);
if (v_isSharedCheck_2420_ == 0)
{
v___x_2408_ = v_mctx_2388_;
v_isShared_2409_ = v_isSharedCheck_2420_;
goto v_resetjp_2407_;
}
else
{
lean_inc(v_instanceTypedMVars_2406_);
lean_inc(v_dAssignment_2405_);
lean_inc(v_eAssignment_2404_);
lean_inc(v_lAssignment_2403_);
lean_inc(v_userNames_2402_);
lean_inc(v_decls_2401_);
lean_inc(v_lDecls_2400_);
lean_inc(v_mvarCounter_2399_);
lean_inc(v_lmvarCounter_2398_);
lean_inc(v_levelAssignDepth_2397_);
lean_inc(v_depth_2396_);
lean_dec(v_mctx_2388_);
v___x_2408_ = lean_box(0);
v_isShared_2409_ = v_isSharedCheck_2420_;
goto v_resetjp_2407_;
}
v_resetjp_2407_:
{
lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2413_; 
v___x_2410_ = lean_box(0);
v___x_2411_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(v_eAssignment_2404_, v_mvarId_2383_, v_val_2384_);
if (v_isShared_2409_ == 0)
{
lean_ctor_set(v___x_2408_, 8, v___x_2411_);
v___x_2413_ = v___x_2408_;
goto v_reusejp_2412_;
}
else
{
lean_object* v_reuseFailAlloc_2419_; 
v_reuseFailAlloc_2419_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2419_, 0, v_depth_2396_);
lean_ctor_set(v_reuseFailAlloc_2419_, 1, v_levelAssignDepth_2397_);
lean_ctor_set(v_reuseFailAlloc_2419_, 2, v_lmvarCounter_2398_);
lean_ctor_set(v_reuseFailAlloc_2419_, 3, v_mvarCounter_2399_);
lean_ctor_set(v_reuseFailAlloc_2419_, 4, v_lDecls_2400_);
lean_ctor_set(v_reuseFailAlloc_2419_, 5, v_decls_2401_);
lean_ctor_set(v_reuseFailAlloc_2419_, 6, v_userNames_2402_);
lean_ctor_set(v_reuseFailAlloc_2419_, 7, v_lAssignment_2403_);
lean_ctor_set(v_reuseFailAlloc_2419_, 8, v___x_2411_);
lean_ctor_set(v_reuseFailAlloc_2419_, 9, v_dAssignment_2405_);
lean_ctor_set(v_reuseFailAlloc_2419_, 10, v_instanceTypedMVars_2406_);
v___x_2413_ = v_reuseFailAlloc_2419_;
goto v_reusejp_2412_;
}
v_reusejp_2412_:
{
lean_object* v___x_2415_; 
if (v_isShared_2395_ == 0)
{
lean_ctor_set(v___x_2394_, 0, v___x_2413_);
v___x_2415_ = v___x_2394_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2418_; 
v_reuseFailAlloc_2418_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2418_, 0, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2418_, 1, v_cache_2389_);
lean_ctor_set(v_reuseFailAlloc_2418_, 2, v_zetaDeltaFVarIds_2390_);
lean_ctor_set(v_reuseFailAlloc_2418_, 3, v_postponed_2391_);
lean_ctor_set(v_reuseFailAlloc_2418_, 4, v_diag_2392_);
v___x_2415_ = v_reuseFailAlloc_2418_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2416_ = lean_st_ref_put(v___y_2385_, v___x_2415_);
v___x_2417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2417_, 0, v___x_2410_);
return v___x_2417_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg___boxed(lean_object* v_mvarId_2422_, lean_object* v_val_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_){
_start:
{
lean_object* v_res_2426_; 
v_res_2426_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2422_, v_val_2423_, v___y_2424_);
lean_dec(v___y_2424_);
return v_res_2426_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(lean_object* v_as_2430_, size_t v_sz_2431_, size_t v_i_2432_, lean_object* v_b_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_){
_start:
{
lean_object* v_a_2440_; uint8_t v___x_2444_; 
v___x_2444_ = lean_usize_dec_lt(v_i_2432_, v_sz_2431_);
if (v___x_2444_ == 0)
{
lean_object* v___x_2445_; 
v___x_2445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2445_, 0, v_b_2433_);
return v___x_2445_;
}
else
{
lean_object* v_a_2446_; lean_object* v_test_2447_; lean_object* v_v_2448_; lean_object* v_h_2449_; lean_object* v_fst_2450_; lean_object* v_fst_2451_; lean_object* v_snd_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2493_; 
v_a_2446_ = lean_array_uget_borrowed(v_as_2430_, v_i_2432_);
v_test_2447_ = lean_ctor_get(v_a_2446_, 0);
v_v_2448_ = lean_ctor_get(v_a_2446_, 1);
v_h_2449_ = lean_ctor_get(v_a_2446_, 2);
v_fst_2450_ = lean_ctor_get(v_test_2447_, 0);
v_fst_2451_ = lean_ctor_get(v_b_2433_, 0);
v_snd_2452_ = lean_ctor_get(v_b_2433_, 1);
v_isSharedCheck_2493_ = !lean_is_exclusive(v_b_2433_);
if (v_isSharedCheck_2493_ == 0)
{
v___x_2454_ = v_b_2433_;
v_isShared_2455_ = v_isSharedCheck_2493_;
goto v_resetjp_2453_;
}
else
{
lean_inc(v_snd_2452_);
lean_inc(v_fst_2451_);
lean_dec(v_b_2433_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2493_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
uint8_t v___x_2456_; 
lean_inc(v_fst_2450_);
v___x_2456_ = l_Lean_Expr_containsFVar(v_snd_2452_, v_fst_2450_);
if (v___x_2456_ == 0)
{
lean_object* v___x_2458_; 
if (v_isShared_2455_ == 0)
{
v___x_2458_ = v___x_2454_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2459_; 
v_reuseFailAlloc_2459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2459_, 0, v_fst_2451_);
lean_ctor_set(v_reuseFailAlloc_2459_, 1, v_snd_2452_);
v___x_2458_ = v_reuseFailAlloc_2459_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
v_a_2440_ = v___x_2458_;
goto v___jp_2439_;
}
}
else
{
lean_object* v___x_2460_; 
lean_inc(v_fst_2450_);
v___x_2460_ = l_Lean_FVarId_getType___redArg(v_fst_2450_, v___y_2434_, v___y_2436_, v___y_2437_);
if (lean_ptr_tag(v___x_2460_) == 0)
{
lean_object* v_a_2461_; lean_object* v___x_2462_; uint8_t v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; 
v_a_2461_ = lean_ctor_get(v___x_2460_, 0);
lean_inc(v_a_2461_);
lean_dec_ref_known(v___x_2460_, 1);
v___x_2462_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1));
v___x_2463_ = 0;
lean_inc(v_fst_2450_);
v___x_2464_ = l_Lean_mkFVar(v_fst_2450_);
v___x_2465_ = lean_unsigned_to_nat(1u);
v___x_2466_ = lean_mk_empty_array_with_capacity(v___x_2465_);
lean_inc_ref(v___x_2464_);
v___x_2467_ = lean_array_push(v___x_2466_, v___x_2464_);
v___x_2468_ = lean_expr_abstract(v_snd_2452_, v___x_2467_);
lean_dec_ref(v___x_2467_);
v___x_2469_ = l_Lean_mkLambda(v___x_2462_, v___x_2463_, v_a_2461_, v___x_2468_);
lean_inc(v_h_2449_);
v___x_2470_ = l_Lean_mkFVar(v_h_2449_);
v___x_2471_ = l_Lean_Meta_mkEqNDRec(v___x_2469_, v_fst_2451_, v___x_2470_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_);
if (lean_ptr_tag(v___x_2471_) == 0)
{
lean_object* v_a_2472_; lean_object* v___x_2473_; lean_object* v___x_2475_; 
v_a_2472_ = lean_ctor_get(v___x_2471_, 0);
lean_inc(v_a_2472_);
lean_dec_ref_known(v___x_2471_, 1);
v___x_2473_ = l_Lean_Expr_replaceFVar(v_snd_2452_, v___x_2464_, v_v_2448_);
lean_dec(v_snd_2452_);
if (v_isShared_2455_ == 0)
{
lean_ctor_set(v___x_2454_, 1, v___x_2473_);
lean_ctor_set(v___x_2454_, 0, v_a_2472_);
v___x_2475_ = v___x_2454_;
goto v_reusejp_2474_;
}
else
{
lean_object* v_reuseFailAlloc_2476_; 
v_reuseFailAlloc_2476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2476_, 0, v_a_2472_);
lean_ctor_set(v_reuseFailAlloc_2476_, 1, v___x_2473_);
v___x_2475_ = v_reuseFailAlloc_2476_;
goto v_reusejp_2474_;
}
v_reusejp_2474_:
{
v_a_2440_ = v___x_2475_;
goto v___jp_2439_;
}
}
else
{
lean_object* v_a_2477_; lean_object* v___x_2479_; uint8_t v_isShared_2480_; uint8_t v_isSharedCheck_2484_; 
lean_dec_ref(v___x_2464_);
lean_del_object(v___x_2454_);
lean_dec(v_snd_2452_);
v_a_2477_ = lean_ctor_get(v___x_2471_, 0);
v_isSharedCheck_2484_ = !lean_is_exclusive(v___x_2471_);
if (v_isSharedCheck_2484_ == 0)
{
v___x_2479_ = v___x_2471_;
v_isShared_2480_ = v_isSharedCheck_2484_;
goto v_resetjp_2478_;
}
else
{
lean_inc(v_a_2477_);
lean_dec(v___x_2471_);
v___x_2479_ = lean_box(0);
v_isShared_2480_ = v_isSharedCheck_2484_;
goto v_resetjp_2478_;
}
v_resetjp_2478_:
{
lean_object* v___x_2482_; 
if (v_isShared_2480_ == 0)
{
v___x_2482_ = v___x_2479_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v_a_2477_);
v___x_2482_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
return v___x_2482_;
}
}
}
}
else
{
lean_object* v_a_2485_; lean_object* v___x_2487_; uint8_t v_isShared_2488_; uint8_t v_isSharedCheck_2492_; 
lean_del_object(v___x_2454_);
lean_dec(v_snd_2452_);
lean_dec(v_fst_2451_);
v_a_2485_ = lean_ctor_get(v___x_2460_, 0);
v_isSharedCheck_2492_ = !lean_is_exclusive(v___x_2460_);
if (v_isSharedCheck_2492_ == 0)
{
v___x_2487_ = v___x_2460_;
v_isShared_2488_ = v_isSharedCheck_2492_;
goto v_resetjp_2486_;
}
else
{
lean_inc(v_a_2485_);
lean_dec(v___x_2460_);
v___x_2487_ = lean_box(0);
v_isShared_2488_ = v_isSharedCheck_2492_;
goto v_resetjp_2486_;
}
v_resetjp_2486_:
{
lean_object* v___x_2490_; 
if (v_isShared_2488_ == 0)
{
v___x_2490_ = v___x_2487_;
goto v_reusejp_2489_;
}
else
{
lean_object* v_reuseFailAlloc_2491_; 
v_reuseFailAlloc_2491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2491_, 0, v_a_2485_);
v___x_2490_ = v_reuseFailAlloc_2491_;
goto v_reusejp_2489_;
}
v_reusejp_2489_:
{
return v___x_2490_;
}
}
}
}
}
}
v___jp_2439_:
{
size_t v___x_2441_; size_t v___x_2442_; 
v___x_2441_ = ((size_t)1ULL);
v___x_2442_ = lean_usize_add(v_i_2432_, v___x_2441_);
v_i_2432_ = v___x_2442_;
v_b_2433_ = v_a_2440_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___boxed(lean_object* v_as_2494_, lean_object* v_sz_2495_, lean_object* v_i_2496_, lean_object* v_b_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_){
_start:
{
size_t v_sz_boxed_2503_; size_t v_i_boxed_2504_; lean_object* v_res_2505_; 
v_sz_boxed_2503_ = lean_unbox_usize(v_sz_2495_);
lean_dec(v_sz_2495_);
v_i_boxed_2504_ = lean_unbox_usize(v_i_2496_);
lean_dec(v_i_2496_);
v_res_2505_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(v_as_2494_, v_sz_boxed_2503_, v_i_boxed_2504_, v_b_2497_, v___y_2498_, v___y_2499_, v___y_2500_, v___y_2501_);
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
lean_dec(v___y_2499_);
lean_dec_ref(v___y_2498_);
lean_dec_ref(v_as_2494_);
return v_res_2505_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0(lean_object* v_hyp_2506_, lean_object* v_proof_2507_, lean_object* v_kept_2508_, lean_object* v_mvarId_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_){
_start:
{
lean_object* v___x_2515_; 
v___x_2515_ = l_Lean_FVarId_getType___redArg(v_hyp_2506_, v___y_2510_, v___y_2512_, v___y_2513_);
if (lean_ptr_tag(v___x_2515_) == 0)
{
lean_object* v_a_2516_; lean_object* v___x_2517_; lean_object* v_a_2518_; lean_object* v___x_2519_; size_t v_sz_2520_; size_t v___x_2521_; lean_object* v___x_2522_; 
v_a_2516_ = lean_ctor_get(v___x_2515_, 0);
lean_inc(v_a_2516_);
lean_dec_ref_known(v___x_2515_, 1);
v___x_2517_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v_a_2516_, v___y_2511_);
v_a_2518_ = lean_ctor_get(v___x_2517_, 0);
lean_inc(v_a_2518_);
lean_dec_ref(v___x_2517_);
v___x_2519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2519_, 0, v_proof_2507_);
lean_ctor_set(v___x_2519_, 1, v_a_2518_);
v_sz_2520_ = lean_array_size(v_kept_2508_);
v___x_2521_ = ((size_t)0ULL);
v___x_2522_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(v_kept_2508_, v_sz_2520_, v___x_2521_, v___x_2519_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
if (lean_ptr_tag(v___x_2522_) == 0)
{
lean_object* v_a_2523_; lean_object* v_fst_2524_; lean_object* v_snd_2525_; lean_object* v___x_2526_; 
v_a_2523_ = lean_ctor_get(v___x_2522_, 0);
lean_inc(v_a_2523_);
lean_dec_ref_known(v___x_2522_, 1);
v_fst_2524_ = lean_ctor_get(v_a_2523_, 0);
lean_inc(v_fst_2524_);
v_snd_2525_ = lean_ctor_get(v_a_2523_, 1);
lean_inc(v_snd_2525_);
lean_dec(v_a_2523_);
v___x_2526_ = l_Lean_Meta_mkGenDiseqFalseProof_x3f(v_fst_2524_, v_snd_2525_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
if (lean_ptr_tag(v___x_2526_) == 0)
{
lean_object* v_a_2527_; lean_object* v___x_2529_; uint8_t v_isShared_2530_; uint8_t v_isSharedCheck_2568_; 
v_a_2527_ = lean_ctor_get(v___x_2526_, 0);
v_isSharedCheck_2568_ = !lean_is_exclusive(v___x_2526_);
if (v_isSharedCheck_2568_ == 0)
{
v___x_2529_ = v___x_2526_;
v_isShared_2530_ = v_isSharedCheck_2568_;
goto v_resetjp_2528_;
}
else
{
lean_inc(v_a_2527_);
lean_dec(v___x_2526_);
v___x_2529_ = lean_box(0);
v_isShared_2530_ = v_isSharedCheck_2568_;
goto v_resetjp_2528_;
}
v_resetjp_2528_:
{
if (lean_obj_tag(v_a_2527_) == 1)
{
lean_object* v_val_2531_; lean_object* v___x_2532_; 
lean_del_object(v___x_2529_);
v_val_2531_ = lean_ctor_get(v_a_2527_, 0);
lean_inc(v_val_2531_);
lean_dec_ref_known(v_a_2527_, 1);
lean_inc(v_mvarId_2509_);
v___x_2532_ = l_Lean_MVarId_getType(v_mvarId_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
if (lean_ptr_tag(v___x_2532_) == 0)
{
lean_object* v_a_2533_; lean_object* v___x_2534_; 
v_a_2533_ = lean_ctor_get(v___x_2532_, 0);
lean_inc(v_a_2533_);
lean_dec_ref_known(v___x_2532_, 1);
v___x_2534_ = l_Lean_Meta_mkFalseElim(v_a_2533_, v_val_2531_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
if (lean_ptr_tag(v___x_2534_) == 0)
{
lean_object* v_a_2535_; lean_object* v___x_2536_; lean_object* v___x_2538_; uint8_t v_isShared_2539_; uint8_t v_isSharedCheck_2545_; 
v_a_2535_ = lean_ctor_get(v___x_2534_, 0);
lean_inc(v_a_2535_);
lean_dec_ref_known(v___x_2534_, 1);
v___x_2536_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2509_, v_a_2535_, v___y_2511_);
v_isSharedCheck_2545_ = !lean_is_exclusive(v___x_2536_);
if (v_isSharedCheck_2545_ == 0)
{
lean_object* v_unused_2546_; 
v_unused_2546_ = lean_ctor_get(v___x_2536_, 0);
lean_dec(v_unused_2546_);
v___x_2538_ = v___x_2536_;
v_isShared_2539_ = v_isSharedCheck_2545_;
goto v_resetjp_2537_;
}
else
{
lean_dec(v___x_2536_);
v___x_2538_ = lean_box(0);
v_isShared_2539_ = v_isSharedCheck_2545_;
goto v_resetjp_2537_;
}
v_resetjp_2537_:
{
uint8_t v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2543_; 
v___x_2540_ = 1;
v___x_2541_ = lean_box(v___x_2540_);
if (v_isShared_2539_ == 0)
{
lean_ctor_set(v___x_2538_, 0, v___x_2541_);
v___x_2543_ = v___x_2538_;
goto v_reusejp_2542_;
}
else
{
lean_object* v_reuseFailAlloc_2544_; 
v_reuseFailAlloc_2544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2544_, 0, v___x_2541_);
v___x_2543_ = v_reuseFailAlloc_2544_;
goto v_reusejp_2542_;
}
v_reusejp_2542_:
{
return v___x_2543_;
}
}
}
else
{
lean_object* v_a_2547_; lean_object* v___x_2549_; uint8_t v_isShared_2550_; uint8_t v_isSharedCheck_2554_; 
lean_dec(v_mvarId_2509_);
v_a_2547_ = lean_ctor_get(v___x_2534_, 0);
v_isSharedCheck_2554_ = !lean_is_exclusive(v___x_2534_);
if (v_isSharedCheck_2554_ == 0)
{
v___x_2549_ = v___x_2534_;
v_isShared_2550_ = v_isSharedCheck_2554_;
goto v_resetjp_2548_;
}
else
{
lean_inc(v_a_2547_);
lean_dec(v___x_2534_);
v___x_2549_ = lean_box(0);
v_isShared_2550_ = v_isSharedCheck_2554_;
goto v_resetjp_2548_;
}
v_resetjp_2548_:
{
lean_object* v___x_2552_; 
if (v_isShared_2550_ == 0)
{
v___x_2552_ = v___x_2549_;
goto v_reusejp_2551_;
}
else
{
lean_object* v_reuseFailAlloc_2553_; 
v_reuseFailAlloc_2553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2553_, 0, v_a_2547_);
v___x_2552_ = v_reuseFailAlloc_2553_;
goto v_reusejp_2551_;
}
v_reusejp_2551_:
{
return v___x_2552_;
}
}
}
}
else
{
lean_object* v_a_2555_; lean_object* v___x_2557_; uint8_t v_isShared_2558_; uint8_t v_isSharedCheck_2562_; 
lean_dec(v_val_2531_);
lean_dec(v_mvarId_2509_);
v_a_2555_ = lean_ctor_get(v___x_2532_, 0);
v_isSharedCheck_2562_ = !lean_is_exclusive(v___x_2532_);
if (v_isSharedCheck_2562_ == 0)
{
v___x_2557_ = v___x_2532_;
v_isShared_2558_ = v_isSharedCheck_2562_;
goto v_resetjp_2556_;
}
else
{
lean_inc(v_a_2555_);
lean_dec(v___x_2532_);
v___x_2557_ = lean_box(0);
v_isShared_2558_ = v_isSharedCheck_2562_;
goto v_resetjp_2556_;
}
v_resetjp_2556_:
{
lean_object* v___x_2560_; 
if (v_isShared_2558_ == 0)
{
v___x_2560_ = v___x_2557_;
goto v_reusejp_2559_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v_a_2555_);
v___x_2560_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2559_;
}
v_reusejp_2559_:
{
return v___x_2560_;
}
}
}
}
else
{
uint8_t v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2566_; 
lean_dec(v_a_2527_);
lean_dec(v_mvarId_2509_);
v___x_2563_ = 0;
v___x_2564_ = lean_box(v___x_2563_);
if (v_isShared_2530_ == 0)
{
lean_ctor_set(v___x_2529_, 0, v___x_2564_);
v___x_2566_ = v___x_2529_;
goto v_reusejp_2565_;
}
else
{
lean_object* v_reuseFailAlloc_2567_; 
v_reuseFailAlloc_2567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2567_, 0, v___x_2564_);
v___x_2566_ = v_reuseFailAlloc_2567_;
goto v_reusejp_2565_;
}
v_reusejp_2565_:
{
return v___x_2566_;
}
}
}
}
else
{
lean_object* v_a_2569_; lean_object* v___x_2571_; uint8_t v_isShared_2572_; uint8_t v_isSharedCheck_2576_; 
lean_dec(v_mvarId_2509_);
v_a_2569_ = lean_ctor_get(v___x_2526_, 0);
v_isSharedCheck_2576_ = !lean_is_exclusive(v___x_2526_);
if (v_isSharedCheck_2576_ == 0)
{
v___x_2571_ = v___x_2526_;
v_isShared_2572_ = v_isSharedCheck_2576_;
goto v_resetjp_2570_;
}
else
{
lean_inc(v_a_2569_);
lean_dec(v___x_2526_);
v___x_2571_ = lean_box(0);
v_isShared_2572_ = v_isSharedCheck_2576_;
goto v_resetjp_2570_;
}
v_resetjp_2570_:
{
lean_object* v___x_2574_; 
if (v_isShared_2572_ == 0)
{
v___x_2574_ = v___x_2571_;
goto v_reusejp_2573_;
}
else
{
lean_object* v_reuseFailAlloc_2575_; 
v_reuseFailAlloc_2575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2575_, 0, v_a_2569_);
v___x_2574_ = v_reuseFailAlloc_2575_;
goto v_reusejp_2573_;
}
v_reusejp_2573_:
{
return v___x_2574_;
}
}
}
}
else
{
lean_object* v_a_2577_; lean_object* v___x_2579_; uint8_t v_isShared_2580_; uint8_t v_isSharedCheck_2584_; 
lean_dec(v_mvarId_2509_);
v_a_2577_ = lean_ctor_get(v___x_2522_, 0);
v_isSharedCheck_2584_ = !lean_is_exclusive(v___x_2522_);
if (v_isSharedCheck_2584_ == 0)
{
v___x_2579_ = v___x_2522_;
v_isShared_2580_ = v_isSharedCheck_2584_;
goto v_resetjp_2578_;
}
else
{
lean_inc(v_a_2577_);
lean_dec(v___x_2522_);
v___x_2579_ = lean_box(0);
v_isShared_2580_ = v_isSharedCheck_2584_;
goto v_resetjp_2578_;
}
v_resetjp_2578_:
{
lean_object* v___x_2582_; 
if (v_isShared_2580_ == 0)
{
v___x_2582_ = v___x_2579_;
goto v_reusejp_2581_;
}
else
{
lean_object* v_reuseFailAlloc_2583_; 
v_reuseFailAlloc_2583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2583_, 0, v_a_2577_);
v___x_2582_ = v_reuseFailAlloc_2583_;
goto v_reusejp_2581_;
}
v_reusejp_2581_:
{
return v___x_2582_;
}
}
}
}
else
{
lean_object* v_a_2585_; lean_object* v___x_2587_; uint8_t v_isShared_2588_; uint8_t v_isSharedCheck_2592_; 
lean_dec(v_mvarId_2509_);
lean_dec_ref(v_proof_2507_);
v_a_2585_ = lean_ctor_get(v___x_2515_, 0);
v_isSharedCheck_2592_ = !lean_is_exclusive(v___x_2515_);
if (v_isSharedCheck_2592_ == 0)
{
v___x_2587_ = v___x_2515_;
v_isShared_2588_ = v_isSharedCheck_2592_;
goto v_resetjp_2586_;
}
else
{
lean_inc(v_a_2585_);
lean_dec(v___x_2515_);
v___x_2587_ = lean_box(0);
v_isShared_2588_ = v_isSharedCheck_2592_;
goto v_resetjp_2586_;
}
v_resetjp_2586_:
{
lean_object* v___x_2590_; 
if (v_isShared_2588_ == 0)
{
v___x_2590_ = v___x_2587_;
goto v_reusejp_2589_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v_a_2585_);
v___x_2590_ = v_reuseFailAlloc_2591_;
goto v_reusejp_2589_;
}
v_reusejp_2589_:
{
return v___x_2590_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0___boxed(lean_object* v_hyp_2593_, lean_object* v_proof_2594_, lean_object* v_kept_2595_, lean_object* v_mvarId_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_){
_start:
{
lean_object* v_res_2602_; 
v_res_2602_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0(v_hyp_2593_, v_proof_2594_, v_kept_2595_, v_mvarId_2596_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec(v___y_2598_);
lean_dec_ref(v___y_2597_);
lean_dec_ref(v_kept_2595_);
return v_res_2602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(lean_object* v_mvarId_2603_, lean_object* v_kept_2604_, lean_object* v_hyp_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_){
_start:
{
lean_object* v_proof_2611_; lean_object* v___f_2612_; lean_object* v___x_2613_; 
lean_inc(v_hyp_2605_);
v_proof_2611_ = l_Lean_mkFVar(v_hyp_2605_);
lean_inc(v_mvarId_2603_);
v___f_2612_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2612_, 0, v_hyp_2605_);
lean_closure_set(v___f_2612_, 1, v_proof_2611_);
lean_closure_set(v___f_2612_, 2, v_kept_2604_);
lean_closure_set(v___f_2612_, 3, v_mvarId_2603_);
v___x_2613_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2603_, v___f_2612_, v_a_2606_, v_a_2607_, v_a_2608_, v_a_2609_);
return v___x_2613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___boxed(lean_object* v_mvarId_2614_, lean_object* v_kept_2615_, lean_object* v_hyp_2616_, lean_object* v_a_2617_, lean_object* v_a_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_){
_start:
{
lean_object* v_res_2622_; 
v_res_2622_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(v_mvarId_2614_, v_kept_2615_, v_hyp_2616_, v_a_2617_, v_a_2618_, v_a_2619_, v_a_2620_);
lean_dec(v_a_2620_);
lean_dec_ref(v_a_2619_);
lean_dec(v_a_2618_);
lean_dec_ref(v_a_2617_);
return v_res_2622_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1(lean_object* v_mvarId_2623_, lean_object* v_val_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_){
_start:
{
lean_object* v___x_2630_; 
v___x_2630_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2623_, v_val_2624_, v___y_2626_);
return v___x_2630_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___boxed(lean_object* v_mvarId_2631_, lean_object* v_val_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_){
_start:
{
lean_object* v_res_2638_; 
v_res_2638_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1(v_mvarId_2631_, v_val_2632_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_);
lean_dec(v___y_2636_);
lean_dec_ref(v___y_2635_);
lean_dec(v___y_2634_);
lean_dec_ref(v___y_2633_);
return v_res_2638_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1(lean_object* v_00_u03b2_2639_, lean_object* v_x_2640_, lean_object* v_x_2641_, lean_object* v_x_2642_){
_start:
{
lean_object* v___x_2643_; 
v___x_2643_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(v_x_2640_, v_x_2641_, v_x_2642_);
return v___x_2643_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_2644_, lean_object* v_x_2645_, size_t v_x_2646_, size_t v_x_2647_, lean_object* v_x_2648_, lean_object* v_x_2649_){
_start:
{
lean_object* v___x_2650_; 
v___x_2650_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2645_, v_x_2646_, v_x_2647_, v_x_2648_, v_x_2649_);
return v___x_2650_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2651_, lean_object* v_x_2652_, lean_object* v_x_2653_, lean_object* v_x_2654_, lean_object* v_x_2655_, lean_object* v_x_2656_){
_start:
{
size_t v_x_2831__boxed_2657_; size_t v_x_2832__boxed_2658_; lean_object* v_res_2659_; 
v_x_2831__boxed_2657_ = lean_unbox_usize(v_x_2653_);
lean_dec(v_x_2653_);
v_x_2832__boxed_2658_ = lean_unbox_usize(v_x_2654_);
lean_dec(v_x_2654_);
v_res_2659_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3(v_00_u03b2_2651_, v_x_2652_, v_x_2831__boxed_2657_, v_x_2832__boxed_2658_, v_x_2655_, v_x_2656_);
return v_res_2659_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_2660_, lean_object* v_n_2661_, lean_object* v_k_2662_, lean_object* v_v_2663_){
_start:
{
lean_object* v___x_2664_; 
v___x_2664_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(v_n_2661_, v_k_2662_, v_v_2663_);
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_2665_, size_t v_depth_2666_, lean_object* v_keys_2667_, lean_object* v_vals_2668_, lean_object* v_heq_2669_, lean_object* v_i_2670_, lean_object* v_entries_2671_){
_start:
{
lean_object* v___x_2672_; 
v___x_2672_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_2666_, v_keys_2667_, v_vals_2668_, v_i_2670_, v_entries_2671_);
return v___x_2672_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b2_2673_, lean_object* v_depth_2674_, lean_object* v_keys_2675_, lean_object* v_vals_2676_, lean_object* v_heq_2677_, lean_object* v_i_2678_, lean_object* v_entries_2679_){
_start:
{
size_t v_depth_boxed_2680_; lean_object* v_res_2681_; 
v_depth_boxed_2680_ = lean_unbox_usize(v_depth_2674_);
lean_dec(v_depth_2674_);
v_res_2681_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5(v_00_u03b2_2673_, v_depth_boxed_2680_, v_keys_2675_, v_vals_2676_, v_heq_2677_, v_i_2678_, v_entries_2679_);
lean_dec_ref(v_vals_2676_);
lean_dec_ref(v_keys_2675_);
return v_res_2681_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_2682_, lean_object* v_x_2683_, lean_object* v_x_2684_, lean_object* v_x_2685_, lean_object* v_x_2686_){
_start:
{
lean_object* v___x_2687_; 
v___x_2687_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_x_2683_, v_x_2684_, v_x_2685_, v_x_2686_);
return v___x_2687_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(lean_object* v___x_2688_, lean_object* v___x_2689_, lean_object* v_lhs_2690_, lean_object* v_rhs_2691_, lean_object* v_type_2692_){
_start:
{
lean_object* v___x_2693_; lean_object* v___x_2694_; 
v___x_2693_ = l_Lean_mkConst(v___x_2688_, v___x_2689_);
v___x_2694_ = l_Lean_mkApp3(v___x_2693_, v_type_2692_, v_lhs_2690_, v_rhs_2691_);
return v___x_2694_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2(void){
_start:
{
lean_object* v___x_2699_; lean_object* v___x_2700_; 
v___x_2699_ = lean_unsigned_to_nat(0u);
v___x_2700_ = l_Lean_mkBVar(v___x_2699_);
return v___x_2700_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; 
v___x_2701_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2);
v___x_2702_ = lean_unsigned_to_nat(1u);
v___x_2703_ = lean_mk_empty_array_with_capacity(v___x_2702_);
v___x_2704_ = lean_array_push(v___x_2703_, v___x_2701_);
return v___x_2704_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1(lean_object* v_mvarId_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_){
_start:
{
lean_object* v___x_2726_; 
lean_inc(v_mvarId_2711_);
v___x_2726_ = l_Lean_MVarId_getType(v_mvarId_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
if (lean_ptr_tag(v___x_2726_) == 0)
{
lean_object* v_a_2727_; lean_object* v___x_2729_; uint8_t v_isShared_2730_; uint8_t v_isSharedCheck_2976_; 
v_a_2727_ = lean_ctor_get(v___x_2726_, 0);
v_isSharedCheck_2976_ = !lean_is_exclusive(v___x_2726_);
if (v_isSharedCheck_2976_ == 0)
{
v___x_2729_ = v___x_2726_;
v_isShared_2730_ = v_isSharedCheck_2976_;
goto v_resetjp_2728_;
}
else
{
lean_inc(v_a_2727_);
lean_dec(v___x_2726_);
v___x_2729_ = lean_box(0);
v_isShared_2730_ = v_isSharedCheck_2976_;
goto v_resetjp_2728_;
}
v_resetjp_2728_:
{
lean_object* v___x_2736_; lean_object* v___x_2737_; uint8_t v___x_2738_; 
v___x_2736_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_2737_ = lean_unsigned_to_nat(3u);
v___x_2738_ = l_Lean_Expr_isAppOfArity(v_a_2727_, v___x_2736_, v___x_2737_);
if (v___x_2738_ == 0)
{
lean_object* v___x_2739_; lean_object* v___x_2740_; 
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
v___x_2739_ = lean_box(0);
v___x_2740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2740_, 0, v___x_2739_);
return v___x_2740_;
}
else
{
lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; uint8_t v___x_2744_; 
v___x_2741_ = l_Lean_Expr_appFn_x21(v_a_2727_);
v___x_2742_ = l_Lean_Expr_appArg_x21(v___x_2741_);
lean_dec_ref(v___x_2741_);
v___x_2743_ = l_Lean_Expr_cleanupAnnotations(v___x_2742_);
lean_dec_ref(v___x_2742_);
v___x_2744_ = l_Lean_Expr_isApp(v___x_2743_);
if (v___x_2744_ == 0)
{
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2723_;
}
else
{
lean_object* v___x_2745_; uint8_t v___x_2746_; 
v___x_2745_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2743_);
v___x_2746_ = l_Lean_Expr_isApp(v___x_2745_);
if (v___x_2746_ == 0)
{
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2723_;
}
else
{
lean_object* v___x_2747_; uint8_t v___x_2748_; 
v___x_2747_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2745_);
v___x_2748_ = l_Lean_Expr_isApp(v___x_2747_);
if (v___x_2748_ == 0)
{
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2723_;
}
else
{
lean_object* v___x_2749_; uint8_t v___x_2750_; 
v___x_2749_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2747_);
v___x_2750_ = l_Lean_Expr_isApp(v___x_2749_);
if (v___x_2750_ == 0)
{
lean_dec_ref(v___x_2749_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2723_;
}
else
{
lean_object* v___x_2751_; uint8_t v___x_2752_; 
v___x_2751_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2749_);
v___x_2752_ = l_Lean_Expr_isApp(v___x_2751_);
if (v___x_2752_ == 0)
{
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2749_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2723_;
}
else
{
lean_object* v___x_2753_; lean_object* v___x_2754_; uint8_t v___x_2755_; 
v___x_2753_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2751_);
v___x_2754_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__1));
v___x_2755_ = l_Lean_Expr_isConstOf(v___x_2753_, v___x_2754_);
if (v___x_2755_ == 0)
{
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2749_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2723_;
}
else
{
lean_object* v_arg_2756_; lean_object* v___x_2757_; uint8_t v___x_2758_; 
v_arg_2756_ = lean_ctor_get(v___x_2749_, 1);
lean_inc_ref(v_arg_2756_);
lean_dec_ref(v___x_2749_);
v___x_2757_ = l_Lean_Expr_cleanupAnnotations(v_arg_2756_);
v___x_2758_ = l_Lean_Expr_isApp(v___x_2757_);
if (v___x_2758_ == 0)
{
lean_dec_ref(v___x_2757_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2720_;
}
else
{
lean_object* v___x_2759_; uint8_t v___x_2760_; 
v___x_2759_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2757_);
v___x_2760_ = l_Lean_Expr_isApp(v___x_2759_);
if (v___x_2760_ == 0)
{
lean_dec_ref(v___x_2759_);
lean_dec_ref(v___x_2757_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2720_;
}
else
{
lean_object* v___x_2761_; uint8_t v___x_2762_; 
v___x_2761_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2759_);
v___x_2762_ = l_Lean_Expr_isApp(v___x_2761_);
if (v___x_2762_ == 0)
{
lean_dec_ref(v___x_2761_);
lean_dec_ref(v___x_2759_);
lean_dec_ref(v___x_2757_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2720_;
}
else
{
lean_object* v___x_2763_; uint8_t v___x_2764_; 
v___x_2763_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2761_);
v___x_2764_ = l_Lean_Expr_isConstOf(v___x_2763_, v___x_2736_);
if (v___x_2764_ == 0)
{
lean_dec_ref(v___x_2763_);
lean_dec_ref(v___x_2761_);
lean_dec_ref(v___x_2759_);
lean_dec_ref(v___x_2757_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2720_;
}
else
{
lean_object* v_arg_2765_; 
v_arg_2765_ = lean_ctor_get(v___x_2759_, 1);
lean_inc_ref(v_arg_2765_);
lean_dec_ref(v___x_2759_);
if (lean_ptr_tag(v_arg_2765_) == 1)
{
lean_object* v_fvarId_2766_; lean_object* v_arg_2767_; uint8_t v___x_2768_; 
v_fvarId_2766_ = lean_ctor_get(v_arg_2765_, 0);
lean_inc(v_fvarId_2766_);
v_arg_2767_ = lean_ctor_get(v___x_2757_, 1);
lean_inc_ref(v_arg_2767_);
lean_dec_ref(v___x_2757_);
v___x_2768_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(v_arg_2767_);
if (v___x_2768_ == 0)
{
lean_object* v___x_2769_; lean_object* v___x_2770_; 
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v___x_2761_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
v___x_2769_ = lean_box(0);
v___x_2770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2770_, 0, v___x_2769_);
return v___x_2770_;
}
else
{
lean_object* v_arg_2771_; lean_object* v___x_2772_; uint8_t v___x_2773_; 
v_arg_2771_ = lean_ctor_get(v___x_2745_, 1);
lean_inc_ref(v_arg_2771_);
lean_dec_ref(v___x_2745_);
v___x_2772_ = l_Lean_Expr_cleanupAnnotations(v_arg_2771_);
lean_dec_ref(v_arg_2771_);
v___x_2773_ = l_Lean_Expr_isApp(v___x_2772_);
if (v___x_2773_ == 0)
{
lean_dec_ref(v___x_2772_);
lean_dec_ref(v_arg_2767_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec(v_fvarId_2766_);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v___x_2761_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2717_;
}
else
{
lean_object* v___x_2774_; uint8_t v___x_2775_; 
v___x_2774_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2772_);
v___x_2775_ = l_Lean_Expr_isApp(v___x_2774_);
if (v___x_2775_ == 0)
{
lean_dec_ref(v___x_2774_);
lean_dec_ref(v___x_2772_);
lean_dec_ref(v_arg_2767_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec(v_fvarId_2766_);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v___x_2761_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2717_;
}
else
{
lean_object* v___x_2776_; uint8_t v___x_2777_; 
v___x_2776_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2774_);
v___x_2777_ = l_Lean_Expr_isApp(v___x_2776_);
if (v___x_2777_ == 0)
{
lean_dec_ref(v___x_2776_);
lean_dec_ref(v___x_2774_);
lean_dec_ref(v___x_2772_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v___x_2761_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2717_;
}
else
{
lean_object* v___x_2778_; uint8_t v___x_2779_; 
v___x_2778_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2776_);
v___x_2779_ = l_Lean_Expr_isApp(v___x_2778_);
if (v___x_2779_ == 0)
{
lean_dec_ref(v___x_2778_);
lean_dec_ref(v___x_2776_);
lean_dec_ref(v___x_2774_);
lean_dec_ref(v___x_2772_);
lean_dec_ref(v_arg_2767_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec(v_fvarId_2766_);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v___x_2761_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2717_;
}
else
{
lean_object* v___x_2780_; uint8_t v___x_2781_; 
v___x_2780_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2778_);
v___x_2781_ = l_Lean_Expr_isApp(v___x_2780_);
if (v___x_2781_ == 0)
{
lean_dec_ref(v___x_2780_);
lean_dec_ref(v___x_2778_);
lean_dec_ref(v___x_2776_);
lean_dec_ref(v___x_2774_);
lean_dec_ref(v___x_2772_);
lean_dec_ref(v_arg_2767_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec(v_fvarId_2766_);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v___x_2761_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2717_;
}
else
{
lean_object* v___x_2782_; lean_object* v___x_2783_; uint8_t v___x_2784_; 
v___x_2782_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2780_);
lean_dec_ref(v___x_2780_);
v___x_2783_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__1));
v___x_2784_ = l_Lean_Expr_isConstOf(v___x_2782_, v___x_2783_);
lean_dec_ref(v___x_2782_);
if (v___x_2784_ == 0)
{
lean_dec_ref(v___x_2778_);
lean_dec_ref(v___x_2776_);
lean_dec_ref(v___x_2774_);
lean_dec_ref(v___x_2772_);
lean_dec_ref(v_arg_2767_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec(v_fvarId_2766_);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v___x_2761_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2717_;
}
else
{
lean_object* v_arg_2785_; uint8_t v___x_2786_; 
v_arg_2785_ = lean_ctor_get(v___x_2778_, 1);
lean_inc_ref(v_arg_2785_);
lean_dec_ref(v___x_2778_);
v___x_2786_ = lean_expr_eqv(v_arg_2785_, v_arg_2767_);
lean_dec_ref(v_arg_2785_);
if (v___x_2786_ == 0)
{
lean_dec_ref(v___x_2776_);
lean_dec_ref(v___x_2774_);
lean_dec_ref(v___x_2772_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v___x_2761_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2743_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2731_;
}
else
{
lean_object* v_arg_2787_; uint8_t v___x_2788_; 
v_arg_2787_ = lean_ctor_get(v___x_2772_, 1);
lean_inc_ref(v_arg_2787_);
lean_dec_ref(v___x_2772_);
v___x_2788_ = lean_expr_eqv(v_arg_2787_, v_arg_2765_);
lean_dec_ref(v_arg_2787_);
if (v___x_2788_ == 0)
{
lean_dec_ref(v___x_2776_);
lean_dec_ref(v___x_2774_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v___x_2761_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2743_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
goto v___jp_2731_;
}
else
{
lean_object* v_arg_2789_; lean_object* v_arg_2790_; lean_object* v_arg_2791_; lean_object* v_arg_2792_; lean_object* v_arg_2793_; lean_object* v_arg_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; uint8_t v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; 
lean_del_object(v___x_2729_);
v_arg_2789_ = lean_ctor_get(v___x_2743_, 1);
lean_inc_ref(v_arg_2789_);
lean_dec_ref(v___x_2743_);
v_arg_2790_ = lean_ctor_get(v___x_2747_, 1);
lean_inc_ref(v_arg_2790_);
lean_dec_ref(v___x_2747_);
v_arg_2791_ = lean_ctor_get(v___x_2751_, 1);
lean_inc_ref(v_arg_2791_);
lean_dec_ref(v___x_2751_);
v_arg_2792_ = lean_ctor_get(v___x_2761_, 1);
lean_inc_ref_n(v_arg_2792_, 2);
lean_dec_ref(v___x_2761_);
v_arg_2793_ = lean_ctor_get(v___x_2774_, 1);
lean_inc_ref(v_arg_2793_);
lean_dec_ref(v___x_2774_);
v_arg_2794_ = lean_ctor_get(v___x_2776_, 1);
lean_inc_ref(v_arg_2794_);
lean_dec_ref(v___x_2776_);
v___x_2795_ = l_Lean_Expr_appArg_x21(v_a_2727_);
lean_dec(v_a_2727_);
v___x_2796_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1));
v___x_2797_ = 0;
v___x_2798_ = lean_unsigned_to_nat(1u);
v___x_2799_ = lean_mk_empty_array_with_capacity(v___x_2798_);
lean_inc_ref(v_arg_2765_);
lean_inc_ref(v___x_2799_);
v___x_2800_ = lean_array_push(v___x_2799_, v_arg_2765_);
v___x_2801_ = lean_expr_abstract(v___x_2795_, v___x_2800_);
lean_dec_ref(v___x_2800_);
v___x_2802_ = l_Lean_mkLambda(v___x_2796_, v___x_2797_, v_arg_2792_, v___x_2801_);
lean_inc_ref(v___x_2802_);
v___x_2803_ = l_Lean_Meta_isTypeCorrect(v___x_2802_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
if (lean_ptr_tag(v___x_2803_) == 0)
{
lean_object* v_a_2804_; lean_object* v___x_2806_; uint8_t v_isShared_2807_; uint8_t v_isSharedCheck_2965_; 
v_a_2804_ = lean_ctor_get(v___x_2803_, 0);
v_isSharedCheck_2965_ = !lean_is_exclusive(v___x_2803_);
if (v_isSharedCheck_2965_ == 0)
{
v___x_2806_ = v___x_2803_;
v_isShared_2807_ = v_isSharedCheck_2965_;
goto v_resetjp_2805_;
}
else
{
lean_inc(v_a_2804_);
lean_dec(v___x_2803_);
v___x_2806_ = lean_box(0);
v_isShared_2807_ = v_isSharedCheck_2965_;
goto v_resetjp_2805_;
}
v_resetjp_2805_:
{
uint8_t v___x_2808_; 
v___x_2808_ = lean_unbox(v_a_2804_);
lean_dec(v_a_2804_);
if (v___x_2808_ == 0)
{
lean_object* v___x_2809_; lean_object* v___x_2811_; 
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2799_);
lean_dec_ref(v___x_2795_);
lean_dec_ref(v_arg_2794_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref(v_arg_2792_);
lean_dec_ref(v_arg_2791_);
lean_dec_ref(v_arg_2790_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec(v_mvarId_2711_);
v___x_2809_ = lean_box(0);
if (v_isShared_2807_ == 0)
{
lean_ctor_set(v___x_2806_, 0, v___x_2809_);
v___x_2811_ = v___x_2806_;
goto v_reusejp_2810_;
}
else
{
lean_object* v_reuseFailAlloc_2812_; 
v_reuseFailAlloc_2812_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2812_, 0, v___x_2809_);
v___x_2811_ = v_reuseFailAlloc_2812_;
goto v_reusejp_2810_;
}
v_reusejp_2810_:
{
return v___x_2811_;
}
}
else
{
lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; 
lean_del_object(v___x_2806_);
v___x_2813_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3);
lean_inc_ref(v_arg_2794_);
v___x_2814_ = l_Lean_Expr_beta(v_arg_2794_, v___x_2813_);
lean_inc_ref(v_arg_2792_);
v___x_2815_ = l_Lean_mkForall(v___x_2796_, v___x_2797_, v_arg_2792_, v___x_2814_);
lean_inc_ref(v___x_2802_);
v___x_2816_ = lean_infer_type(v___x_2802_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
if (lean_ptr_tag(v___x_2816_) == 0)
{
lean_object* v_a_2817_; lean_object* v___x_2818_; 
v_a_2817_ = lean_ctor_get(v___x_2816_, 0);
lean_inc(v_a_2817_);
lean_dec_ref_known(v___x_2816_, 1);
v___x_2818_ = l_Lean_Meta_isExprDefEq(v_a_2817_, v___x_2815_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
if (lean_ptr_tag(v___x_2818_) == 0)
{
lean_object* v_a_2819_; lean_object* v___x_2821_; uint8_t v_isShared_2822_; uint8_t v_isSharedCheck_2948_; 
v_a_2819_ = lean_ctor_get(v___x_2818_, 0);
v_isSharedCheck_2948_ = !lean_is_exclusive(v___x_2818_);
if (v_isSharedCheck_2948_ == 0)
{
v___x_2821_ = v___x_2818_;
v_isShared_2822_ = v_isSharedCheck_2948_;
goto v_resetjp_2820_;
}
else
{
lean_inc(v_a_2819_);
lean_dec(v___x_2818_);
v___x_2821_ = lean_box(0);
v_isShared_2822_ = v_isSharedCheck_2948_;
goto v_resetjp_2820_;
}
v_resetjp_2820_:
{
uint8_t v___x_2823_; 
v___x_2823_ = lean_unbox(v_a_2819_);
lean_dec(v_a_2819_);
if (v___x_2823_ == 0)
{
lean_object* v___x_2824_; lean_object* v___x_2826_; 
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2799_);
lean_dec_ref(v___x_2795_);
lean_dec_ref(v_arg_2794_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref(v_arg_2792_);
lean_dec_ref(v_arg_2791_);
lean_dec_ref(v_arg_2790_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec(v_mvarId_2711_);
v___x_2824_ = lean_box(0);
if (v_isShared_2822_ == 0)
{
lean_ctor_set(v___x_2821_, 0, v___x_2824_);
v___x_2826_ = v___x_2821_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2827_; 
v_reuseFailAlloc_2827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2827_, 0, v___x_2824_);
v___x_2826_ = v_reuseFailAlloc_2827_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
return v___x_2826_;
}
}
else
{
lean_object* v___x_2828_; lean_object* v___x_2829_; 
lean_del_object(v___x_2821_);
v___x_2828_ = l_Lean_Expr_constLevels_x21(v___x_2753_);
lean_dec_ref(v___x_2753_);
lean_inc(v_mvarId_2711_);
v___x_2829_ = l_Lean_MVarId_getTag(v_mvarId_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
if (lean_ptr_tag(v___x_2829_) == 0)
{
lean_object* v_a_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; 
v_a_2830_ = lean_ctor_get(v___x_2829_, 0);
lean_inc(v_a_2830_);
lean_dec_ref_known(v___x_2829_, 1);
lean_inc_ref(v_arg_2765_);
v___x_2831_ = l_Lean_Expr_replaceFVar(v___x_2795_, v_arg_2765_, v_arg_2767_);
lean_inc_ref(v_arg_2767_);
v___x_2832_ = lean_array_push(v___x_2799_, v_arg_2767_);
lean_inc_ref(v_arg_2794_);
v___x_2833_ = l_Lean_Expr_beta(v_arg_2794_, v___x_2832_);
lean_inc_ref(v_arg_2793_);
lean_inc(v___x_2828_);
v___x_2834_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(v___x_2736_, v___x_2828_, v_arg_2793_, v___x_2831_, v___x_2833_);
lean_inc_ref(v_arg_2756_);
v___x_2835_ = l_Lean_mkArrow(v_arg_2756_, v___x_2834_, v___y_2714_, v___y_2715_);
if (lean_ptr_tag(v___x_2835_) == 0)
{
lean_object* v_a_2836_; lean_object* v___x_2837_; 
v_a_2836_ = lean_ctor_get(v___x_2835_, 0);
lean_inc(v_a_2836_);
lean_dec_ref_known(v___x_2835_, 1);
lean_inc(v_a_2830_);
v___x_2837_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_2836_, v_a_2830_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
if (lean_ptr_tag(v___x_2837_) == 0)
{
lean_object* v_a_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; 
v_a_2838_ = lean_ctor_get(v___x_2837_, 0);
lean_inc(v_a_2838_);
lean_dec_ref_known(v___x_2837_, 1);
v___x_2839_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__5));
v___x_2840_ = l_Lean_mkNot(v_arg_2756_);
lean_inc_ref(v_arg_2789_);
v___x_2841_ = l_Lean_Expr_beta(v_arg_2789_, v___x_2813_);
lean_inc(v___x_2828_);
v___x_2842_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(v___x_2736_, v___x_2828_, v___x_2841_, v___x_2795_, v_arg_2791_);
v___x_2843_ = l_Lean_mkForall(v___x_2839_, v___x_2797_, v___x_2840_, v___x_2842_);
v___x_2844_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_2843_, v_a_2830_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
if (lean_ptr_tag(v___x_2844_) == 0)
{
lean_object* v_a_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2865_; uint8_t v_isShared_2866_; uint8_t v_isSharedCheck_2914_; 
v_a_2845_ = lean_ctor_get(v___x_2844_, 0);
lean_inc_n(v_a_2845_, 2);
lean_dec_ref_known(v___x_2844_, 1);
v___x_2846_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__7));
v___x_2847_ = l_Lean_Expr_constLevels_x21(v___x_2763_);
lean_dec_ref(v___x_2763_);
v___x_2848_ = l_List_appendTR___redArg(v___x_2847_, v___x_2828_);
v___x_2849_ = l_Lean_mkConst(v___x_2846_, v___x_2848_);
v___x_2850_ = lean_unsigned_to_nat(10u);
v___x_2851_ = lean_mk_empty_array_with_capacity(v___x_2850_);
v___x_2852_ = lean_array_push(v___x_2851_, v_arg_2792_);
lean_inc_ref(v_arg_2767_);
v___x_2853_ = lean_array_push(v___x_2852_, v_arg_2767_);
v___x_2854_ = lean_array_push(v___x_2853_, v_arg_2765_);
v___x_2855_ = lean_array_push(v___x_2854_, v_arg_2790_);
v___x_2856_ = lean_array_push(v___x_2855_, v_arg_2794_);
v___x_2857_ = lean_array_push(v___x_2856_, v_arg_2793_);
v___x_2858_ = lean_array_push(v___x_2857_, v_arg_2789_);
v___x_2859_ = lean_array_push(v___x_2858_, v___x_2802_);
lean_inc(v_a_2838_);
v___x_2860_ = lean_array_push(v___x_2859_, v_a_2838_);
v___x_2861_ = lean_array_push(v___x_2860_, v_a_2845_);
v___x_2862_ = l_Lean_mkAppN(v___x_2849_, v___x_2861_);
lean_dec_ref(v___x_2861_);
v___x_2863_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2711_, v___x_2862_, v___y_2713_);
v_isSharedCheck_2914_ = !lean_is_exclusive(v___x_2863_);
if (v_isSharedCheck_2914_ == 0)
{
lean_object* v_unused_2915_; 
v_unused_2915_ = lean_ctor_get(v___x_2863_, 0);
lean_dec(v_unused_2915_);
v___x_2865_ = v___x_2863_;
v_isShared_2866_ = v_isSharedCheck_2914_;
goto v_resetjp_2864_;
}
else
{
lean_dec(v___x_2863_);
v___x_2865_ = lean_box(0);
v_isShared_2866_ = v_isSharedCheck_2914_;
goto v_resetjp_2864_;
}
v_resetjp_2864_:
{
lean_object* v___x_2867_; uint8_t v___x_2868_; lean_object* v___x_2869_; 
v___x_2867_ = l_Lean_Expr_mvarId_x21(v_a_2838_);
lean_dec(v_a_2838_);
v___x_2868_ = 0;
v___x_2869_ = l_Lean_Meta_intro1Core(v___x_2867_, v___x_2868_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
if (lean_ptr_tag(v___x_2869_) == 0)
{
lean_object* v_a_2870_; lean_object* v_fst_2871_; lean_object* v_snd_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; 
v_a_2870_ = lean_ctor_get(v___x_2869_, 0);
lean_inc(v_a_2870_);
lean_dec_ref_known(v___x_2869_, 1);
v_fst_2871_ = lean_ctor_get(v_a_2870_, 0);
lean_inc(v_fst_2871_);
v_snd_2872_ = lean_ctor_get(v_a_2870_, 1);
lean_inc(v_snd_2872_);
lean_dec(v_a_2870_);
v___x_2873_ = l_Lean_Expr_mvarId_x21(v_a_2845_);
lean_dec(v_a_2845_);
v___x_2874_ = l_Lean_Meta_intro1Core(v___x_2873_, v___x_2868_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
if (lean_ptr_tag(v___x_2874_) == 0)
{
lean_object* v_a_2875_; lean_object* v_snd_2876_; lean_object* v___x_2877_; 
v_a_2875_ = lean_ctor_get(v___x_2874_, 0);
lean_inc(v_a_2875_);
lean_dec_ref_known(v___x_2874_, 1);
v_snd_2876_ = lean_ctor_get(v_a_2875_, 1);
lean_inc(v_snd_2876_);
lean_dec(v_a_2875_);
lean_inc_ref(v_arg_2767_);
v___x_2877_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(v_fvarId_2766_, v_arg_2767_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
if (lean_ptr_tag(v___x_2877_) == 0)
{
lean_object* v_a_2878_; lean_object* v___x_2880_; uint8_t v_isShared_2881_; uint8_t v_isSharedCheck_2889_; 
v_a_2878_ = lean_ctor_get(v___x_2877_, 0);
v_isSharedCheck_2889_ = !lean_is_exclusive(v___x_2877_);
if (v_isSharedCheck_2889_ == 0)
{
v___x_2880_ = v___x_2877_;
v_isShared_2881_ = v_isSharedCheck_2889_;
goto v_resetjp_2879_;
}
else
{
lean_inc(v_a_2878_);
lean_dec(v___x_2877_);
v___x_2880_ = lean_box(0);
v_isShared_2881_ = v_isSharedCheck_2889_;
goto v_resetjp_2879_;
}
v_resetjp_2879_:
{
lean_object* v___x_2882_; lean_object* v___x_2884_; 
v___x_2882_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2882_, 0, v_a_2878_);
lean_ctor_set(v___x_2882_, 1, v_arg_2767_);
lean_ctor_set(v___x_2882_, 2, v_snd_2872_);
lean_ctor_set(v___x_2882_, 3, v_fst_2871_);
lean_ctor_set(v___x_2882_, 4, v_snd_2876_);
if (v_isShared_2866_ == 0)
{
lean_ctor_set_tag(v___x_2865_, 1);
lean_ctor_set(v___x_2865_, 0, v___x_2882_);
v___x_2884_ = v___x_2865_;
goto v_reusejp_2883_;
}
else
{
lean_object* v_reuseFailAlloc_2888_; 
v_reuseFailAlloc_2888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2888_, 0, v___x_2882_);
v___x_2884_ = v_reuseFailAlloc_2888_;
goto v_reusejp_2883_;
}
v_reusejp_2883_:
{
lean_object* v___x_2886_; 
if (v_isShared_2881_ == 0)
{
lean_ctor_set(v___x_2880_, 0, v___x_2884_);
v___x_2886_ = v___x_2880_;
goto v_reusejp_2885_;
}
else
{
lean_object* v_reuseFailAlloc_2887_; 
v_reuseFailAlloc_2887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2887_, 0, v___x_2884_);
v___x_2886_ = v_reuseFailAlloc_2887_;
goto v_reusejp_2885_;
}
v_reusejp_2885_:
{
return v___x_2886_;
}
}
}
}
else
{
lean_object* v_a_2890_; lean_object* v___x_2892_; uint8_t v_isShared_2893_; uint8_t v_isSharedCheck_2897_; 
lean_dec(v_snd_2876_);
lean_dec(v_snd_2872_);
lean_dec(v_fst_2871_);
lean_del_object(v___x_2865_);
lean_dec_ref(v_arg_2767_);
v_a_2890_ = lean_ctor_get(v___x_2877_, 0);
v_isSharedCheck_2897_ = !lean_is_exclusive(v___x_2877_);
if (v_isSharedCheck_2897_ == 0)
{
v___x_2892_ = v___x_2877_;
v_isShared_2893_ = v_isSharedCheck_2897_;
goto v_resetjp_2891_;
}
else
{
lean_inc(v_a_2890_);
lean_dec(v___x_2877_);
v___x_2892_ = lean_box(0);
v_isShared_2893_ = v_isSharedCheck_2897_;
goto v_resetjp_2891_;
}
v_resetjp_2891_:
{
lean_object* v___x_2895_; 
if (v_isShared_2893_ == 0)
{
v___x_2895_ = v___x_2892_;
goto v_reusejp_2894_;
}
else
{
lean_object* v_reuseFailAlloc_2896_; 
v_reuseFailAlloc_2896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2896_, 0, v_a_2890_);
v___x_2895_ = v_reuseFailAlloc_2896_;
goto v_reusejp_2894_;
}
v_reusejp_2894_:
{
return v___x_2895_;
}
}
}
}
else
{
lean_object* v_a_2898_; lean_object* v___x_2900_; uint8_t v_isShared_2901_; uint8_t v_isSharedCheck_2905_; 
lean_dec(v_snd_2872_);
lean_dec(v_fst_2871_);
lean_del_object(v___x_2865_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
v_a_2898_ = lean_ctor_get(v___x_2874_, 0);
v_isSharedCheck_2905_ = !lean_is_exclusive(v___x_2874_);
if (v_isSharedCheck_2905_ == 0)
{
v___x_2900_ = v___x_2874_;
v_isShared_2901_ = v_isSharedCheck_2905_;
goto v_resetjp_2899_;
}
else
{
lean_inc(v_a_2898_);
lean_dec(v___x_2874_);
v___x_2900_ = lean_box(0);
v_isShared_2901_ = v_isSharedCheck_2905_;
goto v_resetjp_2899_;
}
v_resetjp_2899_:
{
lean_object* v___x_2903_; 
if (v_isShared_2901_ == 0)
{
v___x_2903_ = v___x_2900_;
goto v_reusejp_2902_;
}
else
{
lean_object* v_reuseFailAlloc_2904_; 
v_reuseFailAlloc_2904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2904_, 0, v_a_2898_);
v___x_2903_ = v_reuseFailAlloc_2904_;
goto v_reusejp_2902_;
}
v_reusejp_2902_:
{
return v___x_2903_;
}
}
}
}
else
{
lean_object* v_a_2906_; lean_object* v___x_2908_; uint8_t v_isShared_2909_; uint8_t v_isSharedCheck_2913_; 
lean_del_object(v___x_2865_);
lean_dec(v_a_2845_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
v_a_2906_ = lean_ctor_get(v___x_2869_, 0);
v_isSharedCheck_2913_ = !lean_is_exclusive(v___x_2869_);
if (v_isSharedCheck_2913_ == 0)
{
v___x_2908_ = v___x_2869_;
v_isShared_2909_ = v_isSharedCheck_2913_;
goto v_resetjp_2907_;
}
else
{
lean_inc(v_a_2906_);
lean_dec(v___x_2869_);
v___x_2908_ = lean_box(0);
v_isShared_2909_ = v_isSharedCheck_2913_;
goto v_resetjp_2907_;
}
v_resetjp_2907_:
{
lean_object* v___x_2911_; 
if (v_isShared_2909_ == 0)
{
v___x_2911_ = v___x_2908_;
goto v_reusejp_2910_;
}
else
{
lean_object* v_reuseFailAlloc_2912_; 
v_reuseFailAlloc_2912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2912_, 0, v_a_2906_);
v___x_2911_ = v_reuseFailAlloc_2912_;
goto v_reusejp_2910_;
}
v_reusejp_2910_:
{
return v___x_2911_;
}
}
}
}
}
else
{
lean_object* v_a_2916_; lean_object* v___x_2918_; uint8_t v_isShared_2919_; uint8_t v_isSharedCheck_2923_; 
lean_dec(v_a_2838_);
lean_dec(v___x_2828_);
lean_dec_ref(v___x_2802_);
lean_dec_ref(v_arg_2794_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref(v_arg_2792_);
lean_dec_ref(v_arg_2790_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec(v_mvarId_2711_);
v_a_2916_ = lean_ctor_get(v___x_2844_, 0);
v_isSharedCheck_2923_ = !lean_is_exclusive(v___x_2844_);
if (v_isSharedCheck_2923_ == 0)
{
v___x_2918_ = v___x_2844_;
v_isShared_2919_ = v_isSharedCheck_2923_;
goto v_resetjp_2917_;
}
else
{
lean_inc(v_a_2916_);
lean_dec(v___x_2844_);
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
else
{
lean_object* v_a_2924_; lean_object* v___x_2926_; uint8_t v_isShared_2927_; uint8_t v_isSharedCheck_2931_; 
lean_dec(v_a_2830_);
lean_dec(v___x_2828_);
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2795_);
lean_dec_ref(v_arg_2794_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref(v_arg_2792_);
lean_dec_ref(v_arg_2791_);
lean_dec_ref(v_arg_2790_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v_arg_2756_);
lean_dec(v_mvarId_2711_);
v_a_2924_ = lean_ctor_get(v___x_2837_, 0);
v_isSharedCheck_2931_ = !lean_is_exclusive(v___x_2837_);
if (v_isSharedCheck_2931_ == 0)
{
v___x_2926_ = v___x_2837_;
v_isShared_2927_ = v_isSharedCheck_2931_;
goto v_resetjp_2925_;
}
else
{
lean_inc(v_a_2924_);
lean_dec(v___x_2837_);
v___x_2926_ = lean_box(0);
v_isShared_2927_ = v_isSharedCheck_2931_;
goto v_resetjp_2925_;
}
v_resetjp_2925_:
{
lean_object* v___x_2929_; 
if (v_isShared_2927_ == 0)
{
v___x_2929_ = v___x_2926_;
goto v_reusejp_2928_;
}
else
{
lean_object* v_reuseFailAlloc_2930_; 
v_reuseFailAlloc_2930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2930_, 0, v_a_2924_);
v___x_2929_ = v_reuseFailAlloc_2930_;
goto v_reusejp_2928_;
}
v_reusejp_2928_:
{
return v___x_2929_;
}
}
}
}
else
{
lean_object* v_a_2932_; lean_object* v___x_2934_; uint8_t v_isShared_2935_; uint8_t v_isSharedCheck_2939_; 
lean_dec(v_a_2830_);
lean_dec(v___x_2828_);
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2795_);
lean_dec_ref(v_arg_2794_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref(v_arg_2792_);
lean_dec_ref(v_arg_2791_);
lean_dec_ref(v_arg_2790_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v_arg_2756_);
lean_dec(v_mvarId_2711_);
v_a_2932_ = lean_ctor_get(v___x_2835_, 0);
v_isSharedCheck_2939_ = !lean_is_exclusive(v___x_2835_);
if (v_isSharedCheck_2939_ == 0)
{
v___x_2934_ = v___x_2835_;
v_isShared_2935_ = v_isSharedCheck_2939_;
goto v_resetjp_2933_;
}
else
{
lean_inc(v_a_2932_);
lean_dec(v___x_2835_);
v___x_2934_ = lean_box(0);
v_isShared_2935_ = v_isSharedCheck_2939_;
goto v_resetjp_2933_;
}
v_resetjp_2933_:
{
lean_object* v___x_2937_; 
if (v_isShared_2935_ == 0)
{
v___x_2937_ = v___x_2934_;
goto v_reusejp_2936_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v_a_2932_);
v___x_2937_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2936_;
}
v_reusejp_2936_:
{
return v___x_2937_;
}
}
}
}
else
{
lean_object* v_a_2940_; lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_2947_; 
lean_dec(v___x_2828_);
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2799_);
lean_dec_ref(v___x_2795_);
lean_dec_ref(v_arg_2794_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref(v_arg_2792_);
lean_dec_ref(v_arg_2791_);
lean_dec_ref(v_arg_2790_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v_arg_2756_);
lean_dec(v_mvarId_2711_);
v_a_2940_ = lean_ctor_get(v___x_2829_, 0);
v_isSharedCheck_2947_ = !lean_is_exclusive(v___x_2829_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2942_ = v___x_2829_;
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
else
{
lean_inc(v_a_2940_);
lean_dec(v___x_2829_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
lean_object* v___x_2945_; 
if (v_isShared_2943_ == 0)
{
v___x_2945_ = v___x_2942_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v_a_2940_);
v___x_2945_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
return v___x_2945_;
}
}
}
}
}
}
else
{
lean_object* v_a_2949_; lean_object* v___x_2951_; uint8_t v_isShared_2952_; uint8_t v_isSharedCheck_2956_; 
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2799_);
lean_dec_ref(v___x_2795_);
lean_dec_ref(v_arg_2794_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref(v_arg_2792_);
lean_dec_ref(v_arg_2791_);
lean_dec_ref(v_arg_2790_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec(v_mvarId_2711_);
v_a_2949_ = lean_ctor_get(v___x_2818_, 0);
v_isSharedCheck_2956_ = !lean_is_exclusive(v___x_2818_);
if (v_isSharedCheck_2956_ == 0)
{
v___x_2951_ = v___x_2818_;
v_isShared_2952_ = v_isSharedCheck_2956_;
goto v_resetjp_2950_;
}
else
{
lean_inc(v_a_2949_);
lean_dec(v___x_2818_);
v___x_2951_ = lean_box(0);
v_isShared_2952_ = v_isSharedCheck_2956_;
goto v_resetjp_2950_;
}
v_resetjp_2950_:
{
lean_object* v___x_2954_; 
if (v_isShared_2952_ == 0)
{
v___x_2954_ = v___x_2951_;
goto v_reusejp_2953_;
}
else
{
lean_object* v_reuseFailAlloc_2955_; 
v_reuseFailAlloc_2955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2955_, 0, v_a_2949_);
v___x_2954_ = v_reuseFailAlloc_2955_;
goto v_reusejp_2953_;
}
v_reusejp_2953_:
{
return v___x_2954_;
}
}
}
}
else
{
lean_object* v_a_2957_; lean_object* v___x_2959_; uint8_t v_isShared_2960_; uint8_t v_isSharedCheck_2964_; 
lean_dec_ref(v___x_2815_);
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2799_);
lean_dec_ref(v___x_2795_);
lean_dec_ref(v_arg_2794_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref(v_arg_2792_);
lean_dec_ref(v_arg_2791_);
lean_dec_ref(v_arg_2790_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec(v_mvarId_2711_);
v_a_2957_ = lean_ctor_get(v___x_2816_, 0);
v_isSharedCheck_2964_ = !lean_is_exclusive(v___x_2816_);
if (v_isSharedCheck_2964_ == 0)
{
v___x_2959_ = v___x_2816_;
v_isShared_2960_ = v_isSharedCheck_2964_;
goto v_resetjp_2958_;
}
else
{
lean_inc(v_a_2957_);
lean_dec(v___x_2816_);
v___x_2959_ = lean_box(0);
v_isShared_2960_ = v_isSharedCheck_2964_;
goto v_resetjp_2958_;
}
v_resetjp_2958_:
{
lean_object* v___x_2962_; 
if (v_isShared_2960_ == 0)
{
v___x_2962_ = v___x_2959_;
goto v_reusejp_2961_;
}
else
{
lean_object* v_reuseFailAlloc_2963_; 
v_reuseFailAlloc_2963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2963_, 0, v_a_2957_);
v___x_2962_ = v_reuseFailAlloc_2963_;
goto v_reusejp_2961_;
}
v_reusejp_2961_:
{
return v___x_2962_;
}
}
}
}
}
}
else
{
lean_object* v_a_2966_; lean_object* v___x_2968_; uint8_t v_isShared_2969_; uint8_t v_isSharedCheck_2973_; 
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2799_);
lean_dec_ref(v___x_2795_);
lean_dec_ref(v_arg_2794_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref(v_arg_2792_);
lean_dec_ref(v_arg_2791_);
lean_dec_ref(v_arg_2790_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref(v_arg_2767_);
lean_dec(v_fvarId_2766_);
lean_dec_ref_known(v_arg_2765_, 1);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec(v_mvarId_2711_);
v_a_2966_ = lean_ctor_get(v___x_2803_, 0);
v_isSharedCheck_2973_ = !lean_is_exclusive(v___x_2803_);
if (v_isSharedCheck_2973_ == 0)
{
v___x_2968_ = v___x_2803_;
v_isShared_2969_ = v_isSharedCheck_2973_;
goto v_resetjp_2967_;
}
else
{
lean_inc(v_a_2966_);
lean_dec(v___x_2803_);
v___x_2968_ = lean_box(0);
v_isShared_2969_ = v_isSharedCheck_2973_;
goto v_resetjp_2967_;
}
v_resetjp_2967_:
{
lean_object* v___x_2971_; 
if (v_isShared_2969_ == 0)
{
v___x_2971_ = v___x_2968_;
goto v_reusejp_2970_;
}
else
{
lean_object* v_reuseFailAlloc_2972_; 
v_reuseFailAlloc_2972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2972_, 0, v_a_2966_);
v___x_2971_ = v_reuseFailAlloc_2972_;
goto v_reusejp_2970_;
}
v_reusejp_2970_:
{
return v___x_2971_;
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
lean_object* v___x_2974_; lean_object* v___x_2975_; 
lean_dec_ref(v_arg_2765_);
lean_dec_ref(v___x_2763_);
lean_dec_ref(v___x_2761_);
lean_dec_ref(v___x_2757_);
lean_dec_ref(v_arg_2756_);
lean_dec_ref(v___x_2753_);
lean_dec_ref(v___x_2751_);
lean_dec_ref(v___x_2747_);
lean_dec_ref(v___x_2745_);
lean_dec_ref(v___x_2743_);
lean_del_object(v___x_2729_);
lean_dec(v_a_2727_);
lean_dec(v_mvarId_2711_);
v___x_2974_ = lean_box(0);
v___x_2975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2975_, 0, v___x_2974_);
return v___x_2975_;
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
v___jp_2731_:
{
lean_object* v___x_2732_; lean_object* v___x_2734_; 
v___x_2732_ = lean_box(0);
if (v_isShared_2730_ == 0)
{
lean_ctor_set(v___x_2729_, 0, v___x_2732_);
v___x_2734_ = v___x_2729_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2735_; 
v_reuseFailAlloc_2735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2735_, 0, v___x_2732_);
v___x_2734_ = v_reuseFailAlloc_2735_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
return v___x_2734_;
}
}
}
}
else
{
lean_object* v_a_2977_; lean_object* v___x_2979_; uint8_t v_isShared_2980_; uint8_t v_isSharedCheck_2984_; 
lean_dec(v_mvarId_2711_);
v_a_2977_ = lean_ctor_get(v___x_2726_, 0);
v_isSharedCheck_2984_ = !lean_is_exclusive(v___x_2726_);
if (v_isSharedCheck_2984_ == 0)
{
v___x_2979_ = v___x_2726_;
v_isShared_2980_ = v_isSharedCheck_2984_;
goto v_resetjp_2978_;
}
else
{
lean_inc(v_a_2977_);
lean_dec(v___x_2726_);
v___x_2979_ = lean_box(0);
v_isShared_2980_ = v_isSharedCheck_2984_;
goto v_resetjp_2978_;
}
v_resetjp_2978_:
{
lean_object* v___x_2982_; 
if (v_isShared_2980_ == 0)
{
v___x_2982_ = v___x_2979_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2983_; 
v_reuseFailAlloc_2983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2983_, 0, v_a_2977_);
v___x_2982_ = v_reuseFailAlloc_2983_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
return v___x_2982_;
}
}
}
v___jp_2717_:
{
lean_object* v___x_2718_; lean_object* v___x_2719_; 
v___x_2718_ = lean_box(0);
v___x_2719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2719_, 0, v___x_2718_);
return v___x_2719_;
}
v___jp_2720_:
{
lean_object* v___x_2721_; lean_object* v___x_2722_; 
v___x_2721_ = lean_box(0);
v___x_2722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2722_, 0, v___x_2721_);
return v___x_2722_;
}
v___jp_2723_:
{
lean_object* v___x_2724_; lean_object* v___x_2725_; 
v___x_2724_ = lean_box(0);
v___x_2725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2725_, 0, v___x_2724_);
return v___x_2725_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___boxed(lean_object* v_mvarId_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_){
_start:
{
lean_object* v_res_2991_; 
v_res_2991_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1(v_mvarId_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_);
lean_dec(v___y_2989_);
lean_dec_ref(v___y_2988_);
lean_dec(v___y_2987_);
lean_dec_ref(v___y_2986_);
return v_res_2991_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(lean_object* v_mvarId_2992_, lean_object* v_a_2993_, lean_object* v_a_2994_, lean_object* v_a_2995_, lean_object* v_a_2996_){
_start:
{
lean_object* v___f_2998_; lean_object* v___x_2999_; 
lean_inc(v_mvarId_2992_);
v___f_2998_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___boxed), 6, 1);
lean_closure_set(v___f_2998_, 0, v_mvarId_2992_);
v___x_2999_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2992_, v___f_2998_, v_a_2993_, v_a_2994_, v_a_2995_, v_a_2996_);
return v___x_2999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___boxed(lean_object* v_mvarId_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_, lean_object* v_a_3004_, lean_object* v_a_3005_){
_start:
{
lean_object* v_res_3006_; 
v_res_3006_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v_mvarId_3000_, v_a_3001_, v_a_3002_, v_a_3003_, v_a_3004_);
lean_dec(v_a_3004_);
lean_dec_ref(v_a_3003_);
lean_dec(v_a_3002_);
lean_dec_ref(v_a_3001_);
return v_res_3006_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(lean_object* v_as_3007_, size_t v_sz_3008_, size_t v_i_3009_, lean_object* v_b_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_){
_start:
{
uint8_t v___x_3016_; 
v___x_3016_ = lean_usize_dec_lt(v_i_3009_, v_sz_3008_);
if (v___x_3016_ == 0)
{
lean_object* v___x_3017_; 
v___x_3017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3017_, 0, v_b_3010_);
return v___x_3017_;
}
else
{
lean_object* v_a_3018_; lean_object* v_h_3019_; lean_object* v_fst_3020_; lean_object* v_snd_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; uint8_t v___x_3024_; lean_object* v___x_3025_; 
v_a_3018_ = lean_array_uget_borrowed(v_as_3007_, v_i_3009_);
v_h_3019_ = lean_ctor_get(v_a_3018_, 2);
v_fst_3020_ = lean_ctor_get(v_b_3010_, 0);
lean_inc(v_fst_3020_);
v_snd_3021_ = lean_ctor_get(v_b_3010_, 1);
lean_inc(v_snd_3021_);
lean_dec_ref(v_b_3010_);
lean_inc(v_h_3019_);
v___x_3022_ = l_Lean_Meta_FVarSubst_get(v_snd_3021_, v_h_3019_);
v___x_3023_ = l_Lean_Expr_fvarId_x21(v___x_3022_);
lean_dec_ref(v___x_3022_);
v___x_3024_ = 0;
v___x_3025_ = l_Lean_Meta_substCore(v_fst_3020_, v___x_3023_, v___x_3024_, v_snd_3021_, v___x_3016_, v___x_3024_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_);
if (lean_ptr_tag(v___x_3025_) == 0)
{
lean_object* v_a_3026_; lean_object* v_fst_3027_; lean_object* v_snd_3028_; lean_object* v___x_3030_; uint8_t v_isShared_3031_; uint8_t v_isSharedCheck_3038_; 
v_a_3026_ = lean_ctor_get(v___x_3025_, 0);
lean_inc(v_a_3026_);
lean_dec_ref_known(v___x_3025_, 1);
v_fst_3027_ = lean_ctor_get(v_a_3026_, 0);
v_snd_3028_ = lean_ctor_get(v_a_3026_, 1);
v_isSharedCheck_3038_ = !lean_is_exclusive(v_a_3026_);
if (v_isSharedCheck_3038_ == 0)
{
v___x_3030_ = v_a_3026_;
v_isShared_3031_ = v_isSharedCheck_3038_;
goto v_resetjp_3029_;
}
else
{
lean_inc(v_snd_3028_);
lean_inc(v_fst_3027_);
lean_dec(v_a_3026_);
v___x_3030_ = lean_box(0);
v_isShared_3031_ = v_isSharedCheck_3038_;
goto v_resetjp_3029_;
}
v_resetjp_3029_:
{
lean_object* v___x_3033_; 
if (v_isShared_3031_ == 0)
{
lean_ctor_set(v___x_3030_, 1, v_fst_3027_);
lean_ctor_set(v___x_3030_, 0, v_snd_3028_);
v___x_3033_ = v___x_3030_;
goto v_reusejp_3032_;
}
else
{
lean_object* v_reuseFailAlloc_3037_; 
v_reuseFailAlloc_3037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3037_, 0, v_snd_3028_);
lean_ctor_set(v_reuseFailAlloc_3037_, 1, v_fst_3027_);
v___x_3033_ = v_reuseFailAlloc_3037_;
goto v_reusejp_3032_;
}
v_reusejp_3032_:
{
size_t v___x_3034_; size_t v___x_3035_; 
v___x_3034_ = ((size_t)1ULL);
v___x_3035_ = lean_usize_add(v_i_3009_, v___x_3034_);
v_i_3009_ = v___x_3035_;
v_b_3010_ = v___x_3033_;
goto _start;
}
}
}
else
{
lean_object* v_a_3039_; lean_object* v___x_3041_; uint8_t v_isShared_3042_; uint8_t v_isSharedCheck_3046_; 
v_a_3039_ = lean_ctor_get(v___x_3025_, 0);
v_isSharedCheck_3046_ = !lean_is_exclusive(v___x_3025_);
if (v_isSharedCheck_3046_ == 0)
{
v___x_3041_ = v___x_3025_;
v_isShared_3042_ = v_isSharedCheck_3046_;
goto v_resetjp_3040_;
}
else
{
lean_inc(v_a_3039_);
lean_dec(v___x_3025_);
v___x_3041_ = lean_box(0);
v_isShared_3042_ = v_isSharedCheck_3046_;
goto v_resetjp_3040_;
}
v_resetjp_3040_:
{
lean_object* v___x_3044_; 
if (v_isShared_3042_ == 0)
{
v___x_3044_ = v___x_3041_;
goto v_reusejp_3043_;
}
else
{
lean_object* v_reuseFailAlloc_3045_; 
v_reuseFailAlloc_3045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3045_, 0, v_a_3039_);
v___x_3044_ = v_reuseFailAlloc_3045_;
goto v_reusejp_3043_;
}
v_reusejp_3043_:
{
return v___x_3044_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0___boxed(lean_object* v_as_3047_, lean_object* v_sz_3048_, lean_object* v_i_3049_, lean_object* v_b_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_){
_start:
{
size_t v_sz_boxed_3056_; size_t v_i_boxed_3057_; lean_object* v_res_3058_; 
v_sz_boxed_3056_ = lean_unbox_usize(v_sz_3048_);
lean_dec(v_sz_3048_);
v_i_boxed_3057_ = lean_unbox_usize(v_i_3049_);
lean_dec(v_i_3049_);
v_res_3058_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(v_as_3047_, v_sz_boxed_3056_, v_i_boxed_3057_, v_b_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_);
lean_dec(v___y_3054_);
lean_dec_ref(v___y_3053_);
lean_dec(v___y_3052_);
lean_dec_ref(v___y_3051_);
lean_dec_ref(v_as_3047_);
return v_res_3058_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(lean_object* v_mvarId_3059_, lean_object* v_kept_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_){
_start:
{
lean_object* v_fvarSubst_3066_; lean_object* v___x_3067_; size_t v_sz_3068_; size_t v___x_3069_; lean_object* v___x_3070_; 
v_fvarSubst_3066_ = lean_box(0);
v___x_3067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3067_, 0, v_mvarId_3059_);
lean_ctor_set(v___x_3067_, 1, v_fvarSubst_3066_);
v_sz_3068_ = lean_array_size(v_kept_3060_);
v___x_3069_ = ((size_t)0ULL);
v___x_3070_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(v_kept_3060_, v_sz_3068_, v___x_3069_, v___x_3067_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_);
if (lean_ptr_tag(v___x_3070_) == 0)
{
lean_object* v_a_3071_; lean_object* v___x_3073_; uint8_t v_isShared_3074_; uint8_t v_isSharedCheck_3079_; 
v_a_3071_ = lean_ctor_get(v___x_3070_, 0);
v_isSharedCheck_3079_ = !lean_is_exclusive(v___x_3070_);
if (v_isSharedCheck_3079_ == 0)
{
v___x_3073_ = v___x_3070_;
v_isShared_3074_ = v_isSharedCheck_3079_;
goto v_resetjp_3072_;
}
else
{
lean_inc(v_a_3071_);
lean_dec(v___x_3070_);
v___x_3073_ = lean_box(0);
v_isShared_3074_ = v_isSharedCheck_3079_;
goto v_resetjp_3072_;
}
v_resetjp_3072_:
{
lean_object* v_fst_3075_; lean_object* v___x_3077_; 
v_fst_3075_ = lean_ctor_get(v_a_3071_, 0);
lean_inc(v_fst_3075_);
lean_dec(v_a_3071_);
if (v_isShared_3074_ == 0)
{
lean_ctor_set(v___x_3073_, 0, v_fst_3075_);
v___x_3077_ = v___x_3073_;
goto v_reusejp_3076_;
}
else
{
lean_object* v_reuseFailAlloc_3078_; 
v_reuseFailAlloc_3078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3078_, 0, v_fst_3075_);
v___x_3077_ = v_reuseFailAlloc_3078_;
goto v_reusejp_3076_;
}
v_reusejp_3076_:
{
return v___x_3077_;
}
}
}
else
{
lean_object* v_a_3080_; lean_object* v___x_3082_; uint8_t v_isShared_3083_; uint8_t v_isSharedCheck_3087_; 
v_a_3080_ = lean_ctor_get(v___x_3070_, 0);
v_isSharedCheck_3087_ = !lean_is_exclusive(v___x_3070_);
if (v_isSharedCheck_3087_ == 0)
{
v___x_3082_ = v___x_3070_;
v_isShared_3083_ = v_isSharedCheck_3087_;
goto v_resetjp_3081_;
}
else
{
lean_inc(v_a_3080_);
lean_dec(v___x_3070_);
v___x_3082_ = lean_box(0);
v_isShared_3083_ = v_isSharedCheck_3087_;
goto v_resetjp_3081_;
}
v_resetjp_3081_:
{
lean_object* v___x_3085_; 
if (v_isShared_3083_ == 0)
{
v___x_3085_ = v___x_3082_;
goto v_reusejp_3084_;
}
else
{
lean_object* v_reuseFailAlloc_3086_; 
v_reuseFailAlloc_3086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3086_, 0, v_a_3080_);
v___x_3085_ = v_reuseFailAlloc_3086_;
goto v_reusejp_3084_;
}
v_reusejp_3084_:
{
return v___x_3085_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept___boxed(lean_object* v_mvarId_3088_, lean_object* v_kept_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_){
_start:
{
lean_object* v_res_3095_; 
v_res_3095_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(v_mvarId_3088_, v_kept_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_);
lean_dec(v_a_3093_);
lean_dec_ref(v_a_3092_);
lean_dec(v_a_3091_);
lean_dec_ref(v_a_3090_);
lean_dec_ref(v_kept_3089_);
return v_res_3095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(lean_object* v_s_3096_, lean_object* v_keptTrue_3097_, lean_object* v_as_3098_, size_t v_i_3099_, size_t v_stop_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_){
_start:
{
uint8_t v___x_3106_; 
v___x_3106_ = lean_usize_dec_eq(v_i_3099_, v_stop_3100_);
if (v___x_3106_ == 0)
{
lean_object* v_mvarIdTrue_3107_; uint8_t v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; 
v_mvarIdTrue_3107_ = lean_ctor_get(v_s_3096_, 2);
v___x_3108_ = 1;
v___x_3109_ = lean_array_uget_borrowed(v_as_3098_, v_i_3099_);
lean_inc(v___x_3109_);
lean_inc_ref(v_keptTrue_3097_);
lean_inc(v_mvarIdTrue_3107_);
v___x_3110_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(v_mvarIdTrue_3107_, v_keptTrue_3097_, v___x_3109_, v___y_3101_, v___y_3102_, v___y_3103_, v___y_3104_);
if (lean_ptr_tag(v___x_3110_) == 0)
{
lean_object* v_a_3111_; lean_object* v___x_3113_; uint8_t v_isShared_3114_; uint8_t v_isSharedCheck_3123_; 
v_a_3111_ = lean_ctor_get(v___x_3110_, 0);
v_isSharedCheck_3123_ = !lean_is_exclusive(v___x_3110_);
if (v_isSharedCheck_3123_ == 0)
{
v___x_3113_ = v___x_3110_;
v_isShared_3114_ = v_isSharedCheck_3123_;
goto v_resetjp_3112_;
}
else
{
lean_inc(v_a_3111_);
lean_dec(v___x_3110_);
v___x_3113_ = lean_box(0);
v_isShared_3114_ = v_isSharedCheck_3123_;
goto v_resetjp_3112_;
}
v_resetjp_3112_:
{
uint8_t v___x_3115_; 
v___x_3115_ = lean_unbox(v_a_3111_);
lean_dec(v_a_3111_);
if (v___x_3115_ == 0)
{
size_t v___x_3116_; size_t v___x_3117_; 
lean_del_object(v___x_3113_);
v___x_3116_ = ((size_t)1ULL);
v___x_3117_ = lean_usize_add(v_i_3099_, v___x_3116_);
v_i_3099_ = v___x_3117_;
goto _start;
}
else
{
lean_object* v___x_3119_; lean_object* v___x_3121_; 
lean_dec_ref(v_keptTrue_3097_);
lean_dec_ref(v_s_3096_);
v___x_3119_ = lean_box(v___x_3108_);
if (v_isShared_3114_ == 0)
{
lean_ctor_set(v___x_3113_, 0, v___x_3119_);
v___x_3121_ = v___x_3113_;
goto v_reusejp_3120_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v___x_3119_);
v___x_3121_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3120_;
}
v_reusejp_3120_:
{
return v___x_3121_;
}
}
}
}
else
{
lean_dec_ref(v_keptTrue_3097_);
lean_dec_ref(v_s_3096_);
return v___x_3110_;
}
}
else
{
uint8_t v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; 
lean_dec_ref(v_keptTrue_3097_);
lean_dec_ref(v_s_3096_);
v___x_3124_ = 0;
v___x_3125_ = lean_box(v___x_3124_);
v___x_3126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3126_, 0, v___x_3125_);
return v___x_3126_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg___boxed(lean_object* v_s_3127_, lean_object* v_keptTrue_3128_, lean_object* v_as_3129_, lean_object* v_i_3130_, lean_object* v_stop_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_){
_start:
{
size_t v_i_boxed_3137_; size_t v_stop_boxed_3138_; lean_object* v_res_3139_; 
v_i_boxed_3137_ = lean_unbox_usize(v_i_3130_);
lean_dec(v_i_3130_);
v_stop_boxed_3138_ = lean_unbox_usize(v_stop_3131_);
lean_dec(v_stop_3131_);
v_res_3139_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_3127_, v_keptTrue_3128_, v_as_3129_, v_i_boxed_3137_, v_stop_boxed_3138_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_);
lean_dec(v___y_3135_);
lean_dec_ref(v___y_3134_);
lean_dec(v___y_3133_);
lean_dec_ref(v___y_3132_);
lean_dec_ref(v_as_3129_);
return v_res_3139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(lean_object* v_index_3141_, lean_object* v_mvarId_3142_, lean_object* v_kept_3143_, lean_object* v_a_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_){
_start:
{
lean_object* v___x_3150_; lean_object* v___x_3151_; 
v___x_3150_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___closed__0));
v___x_3151_ = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_3142_, v___x_3150_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_);
if (lean_ptr_tag(v___x_3151_) == 0)
{
lean_object* v_a_3152_; lean_object* v___x_3153_; 
v_a_3152_ = lean_ctor_get(v___x_3151_, 0);
lean_inc_n(v_a_3152_, 2);
lean_dec_ref_known(v___x_3151_, 1);
v___x_3153_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v_a_3152_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_);
if (lean_ptr_tag(v___x_3153_) == 0)
{
lean_object* v_a_3154_; 
v_a_3154_ = lean_ctor_get(v___x_3153_, 0);
lean_inc(v_a_3154_);
lean_dec_ref_known(v___x_3153_, 1);
if (lean_obj_tag(v_a_3154_) == 1)
{
lean_object* v_val_3155_; lean_object* v___x_3156_; 
lean_dec(v_a_3152_);
v_val_3155_ = lean_ctor_get(v_a_3154_, 0);
lean_inc(v_val_3155_);
lean_dec_ref_known(v_a_3154_, 1);
v___x_3156_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v_index_3141_, v_val_3155_, v_kept_3143_, v_a_3144_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_);
return v___x_3156_;
}
else
{
uint8_t v___x_3157_; lean_object* v___x_3158_; 
lean_dec(v_a_3154_);
lean_dec_ref(v_index_3141_);
v___x_3157_ = 1;
v___x_3158_ = l_Lean_Meta_saveState___redArg(v_a_3146_, v_a_3148_);
if (lean_ptr_tag(v___x_3158_) == 0)
{
lean_object* v_a_3159_; lean_object* v___x_3160_; 
v_a_3159_ = lean_ctor_get(v___x_3158_, 0);
lean_inc(v_a_3159_);
lean_dec_ref_known(v___x_3158_, 1);
lean_inc(v_a_3152_);
v___x_3160_ = l_Lean_MVarId_refl(v_a_3152_, v___x_3157_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_);
if (lean_ptr_tag(v___x_3160_) == 0)
{
lean_object* v___x_3162_; uint8_t v_isShared_3163_; uint8_t v_isSharedCheck_3168_; 
lean_dec(v_a_3159_);
lean_dec(v_a_3152_);
lean_dec_ref(v_kept_3143_);
v_isSharedCheck_3168_ = !lean_is_exclusive(v___x_3160_);
if (v_isSharedCheck_3168_ == 0)
{
lean_object* v_unused_3169_; 
v_unused_3169_ = lean_ctor_get(v___x_3160_, 0);
lean_dec(v_unused_3169_);
v___x_3162_ = v___x_3160_;
v_isShared_3163_ = v_isSharedCheck_3168_;
goto v_resetjp_3161_;
}
else
{
lean_dec(v___x_3160_);
v___x_3162_ = lean_box(0);
v_isShared_3163_ = v_isSharedCheck_3168_;
goto v_resetjp_3161_;
}
v_resetjp_3161_:
{
lean_object* v___x_3164_; lean_object* v___x_3166_; 
v___x_3164_ = lean_box(0);
if (v_isShared_3163_ == 0)
{
lean_ctor_set(v___x_3162_, 0, v___x_3164_);
v___x_3166_ = v___x_3162_;
goto v_reusejp_3165_;
}
else
{
lean_object* v_reuseFailAlloc_3167_; 
v_reuseFailAlloc_3167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3167_, 0, v___x_3164_);
v___x_3166_ = v_reuseFailAlloc_3167_;
goto v_reusejp_3165_;
}
v_reusejp_3165_:
{
return v___x_3166_;
}
}
}
else
{
lean_object* v_a_3170_; uint8_t v___x_3171_; 
v_a_3170_ = lean_ctor_get(v___x_3160_, 0);
v___x_3171_ = l_Lean_Exception_isInterrupt(v_a_3170_);
if (v___x_3171_ == 0)
{
uint8_t v___x_3172_; 
lean_inc(v_a_3170_);
v___x_3172_ = l_Lean_Exception_isRuntime(v_a_3170_);
if (v___x_3172_ == 0)
{
lean_object* v___x_3173_; 
lean_dec_ref_known(v___x_3160_, 1);
v___x_3173_ = l_Lean_Meta_SavedState_restore___redArg(v_a_3159_, v_a_3146_, v_a_3148_);
if (lean_ptr_tag(v___x_3173_) == 0)
{
lean_object* v___x_3174_; 
lean_dec_ref_known(v___x_3173_, 1);
v___x_3174_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(v_a_3152_, v_kept_3143_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_);
lean_dec_ref(v_kept_3143_);
if (lean_ptr_tag(v___x_3174_) == 0)
{
lean_object* v_a_3175_; lean_object* v___x_3177_; uint8_t v_isShared_3178_; uint8_t v_isSharedCheck_3186_; 
v_a_3175_ = lean_ctor_get(v___x_3174_, 0);
v_isSharedCheck_3186_ = !lean_is_exclusive(v___x_3174_);
if (v_isSharedCheck_3186_ == 0)
{
v___x_3177_ = v___x_3174_;
v_isShared_3178_ = v_isSharedCheck_3186_;
goto v_resetjp_3176_;
}
else
{
lean_inc(v_a_3175_);
lean_dec(v___x_3174_);
v___x_3177_ = lean_box(0);
v_isShared_3178_ = v_isSharedCheck_3186_;
goto v_resetjp_3176_;
}
v_resetjp_3176_:
{
lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3184_; 
v___x_3179_ = lean_st_ref_take(v_a_3144_);
v___x_3180_ = lean_box(0);
v___x_3181_ = lean_array_push(v___x_3179_, v_a_3175_);
v___x_3182_ = lean_st_ref_put(v_a_3144_, v___x_3181_);
if (v_isShared_3178_ == 0)
{
lean_ctor_set(v___x_3177_, 0, v___x_3180_);
v___x_3184_ = v___x_3177_;
goto v_reusejp_3183_;
}
else
{
lean_object* v_reuseFailAlloc_3185_; 
v_reuseFailAlloc_3185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3185_, 0, v___x_3180_);
v___x_3184_ = v_reuseFailAlloc_3185_;
goto v_reusejp_3183_;
}
v_reusejp_3183_:
{
return v___x_3184_;
}
}
}
else
{
lean_object* v_a_3187_; lean_object* v___x_3189_; uint8_t v_isShared_3190_; uint8_t v_isSharedCheck_3194_; 
v_a_3187_ = lean_ctor_get(v___x_3174_, 0);
v_isSharedCheck_3194_ = !lean_is_exclusive(v___x_3174_);
if (v_isSharedCheck_3194_ == 0)
{
v___x_3189_ = v___x_3174_;
v_isShared_3190_ = v_isSharedCheck_3194_;
goto v_resetjp_3188_;
}
else
{
lean_inc(v_a_3187_);
lean_dec(v___x_3174_);
v___x_3189_ = lean_box(0);
v_isShared_3190_ = v_isSharedCheck_3194_;
goto v_resetjp_3188_;
}
v_resetjp_3188_:
{
lean_object* v___x_3192_; 
if (v_isShared_3190_ == 0)
{
v___x_3192_ = v___x_3189_;
goto v_reusejp_3191_;
}
else
{
lean_object* v_reuseFailAlloc_3193_; 
v_reuseFailAlloc_3193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3193_, 0, v_a_3187_);
v___x_3192_ = v_reuseFailAlloc_3193_;
goto v_reusejp_3191_;
}
v_reusejp_3191_:
{
return v___x_3192_;
}
}
}
}
else
{
lean_dec(v_a_3152_);
lean_dec_ref(v_kept_3143_);
return v___x_3173_;
}
}
else
{
lean_dec(v_a_3159_);
lean_dec(v_a_3152_);
lean_dec_ref(v_kept_3143_);
return v___x_3160_;
}
}
else
{
lean_dec(v_a_3159_);
lean_dec(v_a_3152_);
lean_dec_ref(v_kept_3143_);
return v___x_3160_;
}
}
}
else
{
lean_object* v_a_3195_; lean_object* v___x_3197_; uint8_t v_isShared_3198_; uint8_t v_isSharedCheck_3202_; 
lean_dec(v_a_3152_);
lean_dec_ref(v_kept_3143_);
v_a_3195_ = lean_ctor_get(v___x_3158_, 0);
v_isSharedCheck_3202_ = !lean_is_exclusive(v___x_3158_);
if (v_isSharedCheck_3202_ == 0)
{
v___x_3197_ = v___x_3158_;
v_isShared_3198_ = v_isSharedCheck_3202_;
goto v_resetjp_3196_;
}
else
{
lean_inc(v_a_3195_);
lean_dec(v___x_3158_);
v___x_3197_ = lean_box(0);
v_isShared_3198_ = v_isSharedCheck_3202_;
goto v_resetjp_3196_;
}
v_resetjp_3196_:
{
lean_object* v___x_3200_; 
if (v_isShared_3198_ == 0)
{
v___x_3200_ = v___x_3197_;
goto v_reusejp_3199_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v_a_3195_);
v___x_3200_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3199_;
}
v_reusejp_3199_:
{
return v___x_3200_;
}
}
}
}
}
else
{
lean_object* v_a_3203_; lean_object* v___x_3205_; uint8_t v_isShared_3206_; uint8_t v_isSharedCheck_3210_; 
lean_dec(v_a_3152_);
lean_dec_ref(v_kept_3143_);
lean_dec_ref(v_index_3141_);
v_a_3203_ = lean_ctor_get(v___x_3153_, 0);
v_isSharedCheck_3210_ = !lean_is_exclusive(v___x_3153_);
if (v_isSharedCheck_3210_ == 0)
{
v___x_3205_ = v___x_3153_;
v_isShared_3206_ = v_isSharedCheck_3210_;
goto v_resetjp_3204_;
}
else
{
lean_inc(v_a_3203_);
lean_dec(v___x_3153_);
v___x_3205_ = lean_box(0);
v_isShared_3206_ = v_isSharedCheck_3210_;
goto v_resetjp_3204_;
}
v_resetjp_3204_:
{
lean_object* v___x_3208_; 
if (v_isShared_3206_ == 0)
{
v___x_3208_ = v___x_3205_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3209_; 
v_reuseFailAlloc_3209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3209_, 0, v_a_3203_);
v___x_3208_ = v_reuseFailAlloc_3209_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
return v___x_3208_;
}
}
}
}
else
{
lean_object* v_a_3211_; lean_object* v___x_3213_; uint8_t v_isShared_3214_; uint8_t v_isSharedCheck_3218_; 
lean_dec_ref(v_kept_3143_);
lean_dec_ref(v_index_3141_);
v_a_3211_ = lean_ctor_get(v___x_3151_, 0);
v_isSharedCheck_3218_ = !lean_is_exclusive(v___x_3151_);
if (v_isSharedCheck_3218_ == 0)
{
v___x_3213_ = v___x_3151_;
v_isShared_3214_ = v_isSharedCheck_3218_;
goto v_resetjp_3212_;
}
else
{
lean_inc(v_a_3211_);
lean_dec(v___x_3151_);
v___x_3213_ = lean_box(0);
v_isShared_3214_ = v_isSharedCheck_3218_;
goto v_resetjp_3212_;
}
v_resetjp_3212_:
{
lean_object* v___x_3216_; 
if (v_isShared_3214_ == 0)
{
v___x_3216_ = v___x_3213_;
goto v_reusejp_3215_;
}
else
{
lean_object* v_reuseFailAlloc_3217_; 
v_reuseFailAlloc_3217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3217_, 0, v_a_3211_);
v___x_3216_ = v_reuseFailAlloc_3217_;
goto v_reusejp_3215_;
}
v_reusejp_3215_:
{
return v___x_3216_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(lean_object* v_index_3219_, lean_object* v_s_3220_, lean_object* v_kept_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_, lean_object* v_a_3224_, lean_object* v_a_3225_, lean_object* v_a_3226_){
_start:
{
lean_object* v_test_3228_; lean_object* v_v_3229_; lean_object* v_mvarIdTrue_3230_; lean_object* v_h_3231_; lean_object* v_mvarIdFalse_3232_; lean_object* v___x_3233_; lean_object* v_keptTrue_3234_; lean_object* v_hyps_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; uint8_t v___x_3241_; 
v_test_3228_ = lean_ctor_get(v_s_3220_, 0);
v_v_3229_ = lean_ctor_get(v_s_3220_, 1);
v_mvarIdTrue_3230_ = lean_ctor_get(v_s_3220_, 2);
lean_inc(v_mvarIdTrue_3230_);
v_h_3231_ = lean_ctor_get(v_s_3220_, 3);
v_mvarIdFalse_3232_ = lean_ctor_get(v_s_3220_, 4);
lean_inc(v_mvarIdFalse_3232_);
lean_inc(v_h_3231_);
lean_inc_ref(v_v_3229_);
lean_inc_ref(v_test_3228_);
v___x_3233_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3233_, 0, v_test_3228_);
lean_ctor_set(v___x_3233_, 1, v_v_3229_);
lean_ctor_set(v___x_3233_, 2, v_h_3231_);
lean_inc_ref(v_kept_3221_);
v_keptTrue_3234_ = lean_array_push(v_kept_3221_, v___x_3233_);
lean_inc_ref(v_index_3219_);
v_hyps_3238_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(v_index_3219_, v_keptTrue_3234_, v_test_3228_);
v___x_3239_ = lean_unsigned_to_nat(0u);
v___x_3240_ = lean_array_get_size(v_hyps_3238_);
v___x_3241_ = lean_nat_dec_lt(v___x_3239_, v___x_3240_);
if (v___x_3241_ == 0)
{
lean_dec_ref(v_hyps_3238_);
lean_dec_ref(v_s_3220_);
goto v___jp_3235_;
}
else
{
if (v___x_3241_ == 0)
{
lean_dec_ref(v_hyps_3238_);
lean_dec_ref(v_s_3220_);
goto v___jp_3235_;
}
else
{
size_t v___x_3242_; size_t v___x_3243_; lean_object* v___x_3244_; 
v___x_3242_ = ((size_t)0ULL);
v___x_3243_ = lean_usize_of_nat(v___x_3240_);
lean_inc_ref(v_keptTrue_3234_);
v___x_3244_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_3220_, v_keptTrue_3234_, v_hyps_3238_, v___x_3242_, v___x_3243_, v_a_3223_, v_a_3224_, v_a_3225_, v_a_3226_);
lean_dec_ref(v_hyps_3238_);
if (lean_ptr_tag(v___x_3244_) == 0)
{
lean_object* v_a_3245_; uint8_t v___x_3246_; 
v_a_3245_ = lean_ctor_get(v___x_3244_, 0);
lean_inc(v_a_3245_);
lean_dec_ref_known(v___x_3244_, 1);
v___x_3246_ = lean_unbox(v_a_3245_);
lean_dec(v_a_3245_);
if (v___x_3246_ == 0)
{
goto v___jp_3235_;
}
else
{
lean_object* v___x_3247_; 
lean_dec_ref(v_keptTrue_3234_);
lean_dec(v_mvarIdTrue_3230_);
v___x_3247_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3219_, v_mvarIdFalse_3232_, v_kept_3221_, v_a_3222_, v_a_3223_, v_a_3224_, v_a_3225_, v_a_3226_);
return v___x_3247_;
}
}
else
{
lean_object* v_a_3248_; lean_object* v___x_3250_; uint8_t v_isShared_3251_; uint8_t v_isSharedCheck_3255_; 
lean_dec_ref(v_keptTrue_3234_);
lean_dec(v_mvarIdFalse_3232_);
lean_dec(v_mvarIdTrue_3230_);
lean_dec_ref(v_kept_3221_);
lean_dec_ref(v_index_3219_);
v_a_3248_ = lean_ctor_get(v___x_3244_, 0);
v_isSharedCheck_3255_ = !lean_is_exclusive(v___x_3244_);
if (v_isSharedCheck_3255_ == 0)
{
v___x_3250_ = v___x_3244_;
v_isShared_3251_ = v_isSharedCheck_3255_;
goto v_resetjp_3249_;
}
else
{
lean_inc(v_a_3248_);
lean_dec(v___x_3244_);
v___x_3250_ = lean_box(0);
v_isShared_3251_ = v_isSharedCheck_3255_;
goto v_resetjp_3249_;
}
v_resetjp_3249_:
{
lean_object* v___x_3253_; 
if (v_isShared_3251_ == 0)
{
v___x_3253_ = v___x_3250_;
goto v_reusejp_3252_;
}
else
{
lean_object* v_reuseFailAlloc_3254_; 
v_reuseFailAlloc_3254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3254_, 0, v_a_3248_);
v___x_3253_ = v_reuseFailAlloc_3254_;
goto v_reusejp_3252_;
}
v_reusejp_3252_:
{
return v___x_3253_;
}
}
}
}
}
v___jp_3235_:
{
lean_object* v___x_3236_; 
lean_inc_ref(v_index_3219_);
v___x_3236_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3219_, v_mvarIdTrue_3230_, v_keptTrue_3234_, v_a_3222_, v_a_3223_, v_a_3224_, v_a_3225_, v_a_3226_);
if (lean_ptr_tag(v___x_3236_) == 0)
{
lean_object* v___x_3237_; 
lean_dec_ref_known(v___x_3236_, 1);
v___x_3237_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3219_, v_mvarIdFalse_3232_, v_kept_3221_, v_a_3222_, v_a_3223_, v_a_3224_, v_a_3225_, v_a_3226_);
return v___x_3237_;
}
else
{
lean_dec(v_mvarIdFalse_3232_);
lean_dec_ref(v_kept_3221_);
lean_dec_ref(v_index_3219_);
return v___x_3236_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit___boxed(lean_object* v_index_3256_, lean_object* v_s_3257_, lean_object* v_kept_3258_, lean_object* v_a_3259_, lean_object* v_a_3260_, lean_object* v_a_3261_, lean_object* v_a_3262_, lean_object* v_a_3263_, lean_object* v_a_3264_){
_start:
{
lean_object* v_res_3265_; 
v_res_3265_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v_index_3256_, v_s_3257_, v_kept_3258_, v_a_3259_, v_a_3260_, v_a_3261_, v_a_3262_, v_a_3263_);
lean_dec(v_a_3263_);
lean_dec_ref(v_a_3262_);
lean_dec(v_a_3261_);
lean_dec_ref(v_a_3260_);
lean_dec(v_a_3259_);
return v_res_3265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___boxed(lean_object* v_index_3266_, lean_object* v_mvarId_3267_, lean_object* v_kept_3268_, lean_object* v_a_3269_, lean_object* v_a_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_, lean_object* v_a_3274_){
_start:
{
lean_object* v_res_3275_; 
v_res_3275_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3266_, v_mvarId_3267_, v_kept_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_);
lean_dec(v_a_3273_);
lean_dec_ref(v_a_3272_);
lean_dec(v_a_3271_);
lean_dec_ref(v_a_3270_);
lean_dec(v_a_3269_);
return v_res_3275_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1(lean_object* v_s_3276_, lean_object* v_keptTrue_3277_, lean_object* v_as_3278_, size_t v_i_3279_, size_t v_stop_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_){
_start:
{
lean_object* v___x_3287_; 
v___x_3287_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_3276_, v_keptTrue_3277_, v_as_3278_, v_i_3279_, v_stop_3280_, v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_);
return v___x_3287_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___boxed(lean_object* v_s_3288_, lean_object* v_keptTrue_3289_, lean_object* v_as_3290_, lean_object* v_i_3291_, lean_object* v_stop_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_){
_start:
{
size_t v_i_boxed_3299_; size_t v_stop_boxed_3300_; lean_object* v_res_3301_; 
v_i_boxed_3299_ = lean_unbox_usize(v_i_3291_);
lean_dec(v_i_3291_);
v_stop_boxed_3300_ = lean_unbox_usize(v_stop_3292_);
lean_dec(v_stop_3292_);
v_res_3301_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1(v_s_3288_, v_keptTrue_3289_, v_as_3290_, v_i_boxed_3299_, v_stop_boxed_3300_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_);
lean_dec(v___y_3297_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3295_);
lean_dec_ref(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec_ref(v_as_3290_);
return v_res_3301_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(lean_object* v_msgData_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_){
_start:
{
lean_object* v___x_3308_; lean_object* v_env_3309_; uint8_t v___x_3310_; lean_object* v_env_3311_; lean_object* v___x_3312_; lean_object* v_toCold_3313_; lean_object* v_mctx_3314_; lean_object* v_lctx_3315_; lean_object* v_options_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; 
v___x_3308_ = lean_st_ref_get(v___y_3306_);
v_env_3309_ = lean_ctor_get(v___x_3308_, 0);
lean_inc_ref(v_env_3309_);
lean_dec(v___x_3308_);
v___x_3310_ = 0;
v_env_3311_ = l_Lean_Environment_setRecordingDeps(v_env_3309_, v___x_3310_);
v___x_3312_ = lean_st_ref_get(v___y_3304_);
v_toCold_3313_ = lean_ctor_get(v___y_3305_, 0);
v_mctx_3314_ = lean_ctor_get(v___x_3312_, 0);
lean_inc_ref(v_mctx_3314_);
lean_dec(v___x_3312_);
v_lctx_3315_ = lean_ctor_get(v___y_3303_, 2);
v_options_3316_ = lean_ctor_get(v_toCold_3313_, 2);
lean_inc_ref(v_options_3316_);
lean_inc_ref(v_lctx_3315_);
v___x_3317_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3317_, 0, v_env_3311_);
lean_ctor_set(v___x_3317_, 1, v_mctx_3314_);
lean_ctor_set(v___x_3317_, 2, v_lctx_3315_);
lean_ctor_set(v___x_3317_, 3, v_options_3316_);
v___x_3318_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3318_, 0, v___x_3317_);
lean_ctor_set(v___x_3318_, 1, v_msgData_3302_);
v___x_3319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3319_, 0, v___x_3318_);
return v___x_3319_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0___boxed(lean_object* v_msgData_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_){
_start:
{
lean_object* v_res_3326_; 
v_res_3326_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(v_msgData_3320_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_);
lean_dec(v___y_3324_);
lean_dec_ref(v___y_3323_);
lean_dec(v___y_3322_);
lean_dec_ref(v___y_3321_);
return v_res_3326_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(lean_object* v_msg_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_){
_start:
{
lean_object* v_ref_3333_; lean_object* v___x_3334_; lean_object* v_a_3335_; lean_object* v___x_3337_; uint8_t v_isShared_3338_; uint8_t v_isSharedCheck_3343_; 
v_ref_3333_ = lean_ctor_get(v___y_3330_, 2);
v___x_3334_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(v_msg_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_);
v_a_3335_ = lean_ctor_get(v___x_3334_, 0);
v_isSharedCheck_3343_ = !lean_is_exclusive(v___x_3334_);
if (v_isSharedCheck_3343_ == 0)
{
v___x_3337_ = v___x_3334_;
v_isShared_3338_ = v_isSharedCheck_3343_;
goto v_resetjp_3336_;
}
else
{
lean_inc(v_a_3335_);
lean_dec(v___x_3334_);
v___x_3337_ = lean_box(0);
v_isShared_3338_ = v_isSharedCheck_3343_;
goto v_resetjp_3336_;
}
v_resetjp_3336_:
{
lean_object* v___x_3339_; lean_object* v___x_3341_; 
lean_inc(v_ref_3333_);
v___x_3339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3339_, 0, v_ref_3333_);
lean_ctor_set(v___x_3339_, 1, v_a_3335_);
if (v_isShared_3338_ == 0)
{
lean_ctor_set_tag(v___x_3337_, 1);
lean_ctor_set(v___x_3337_, 0, v___x_3339_);
v___x_3341_ = v___x_3337_;
goto v_reusejp_3340_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v___x_3339_);
v___x_3341_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3340_;
}
v_reusejp_3340_:
{
return v___x_3341_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg___boxed(lean_object* v_msg_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_, lean_object* v___y_3349_){
_start:
{
lean_object* v_res_3350_; 
v_res_3350_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v_msg_3344_, v___y_3345_, v___y_3346_, v___y_3347_, v___y_3348_);
lean_dec(v___y_3348_);
lean_dec_ref(v___y_3347_);
lean_dec(v___y_3346_);
lean_dec_ref(v___y_3345_);
return v_res_3350_;
}
}
static lean_object* _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3352_; lean_object* v___x_3353_; 
v___x_3352_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__0));
v___x_3353_ = l_Lean_stringToMessageData(v___x_3352_);
return v___x_3353_;
}
}
static lean_object* _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4(void){
_start:
{
lean_object* v___x_3357_; lean_object* v___x_3358_; 
v___x_3357_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__3));
v___x_3358_ = l_Lean_stringToMessageData(v___x_3357_);
return v___x_3358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0(lean_object* v_mvarId_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_){
_start:
{
lean_object* v___x_3365_; 
lean_inc(v_mvarId_3359_);
v___x_3365_ = l_Lean_MVarId_getType(v_mvarId_3359_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
if (lean_ptr_tag(v___x_3365_) == 0)
{
lean_object* v_a_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; uint8_t v___x_3369_; 
v_a_3366_ = lean_ctor_get(v___x_3365_, 0);
lean_inc(v_a_3366_);
lean_dec_ref_known(v___x_3365_, 1);
v___x_3367_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_3368_ = lean_unsigned_to_nat(3u);
v___x_3369_ = l_Lean_Expr_isAppOfArity(v_a_3366_, v___x_3367_, v___x_3368_);
if (v___x_3369_ == 0)
{
lean_object* v___x_3370_; lean_object* v___x_3371_; 
lean_dec(v_a_3366_);
lean_dec(v_mvarId_3359_);
v___x_3370_ = lean_obj_once(&l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1, &l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1_once, _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1);
v___x_3371_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v___x_3370_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
return v___x_3371_;
}
else
{
lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; 
v___x_3372_ = l_Lean_Expr_appFn_x21(v_a_3366_);
lean_dec(v_a_3366_);
v___x_3373_ = l_Lean_Expr_appArg_x21(v___x_3372_);
lean_dec_ref(v___x_3372_);
v___x_3374_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v_mvarId_3359_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
if (lean_ptr_tag(v___x_3374_) == 0)
{
lean_object* v_a_3375_; 
v_a_3375_ = lean_ctor_get(v___x_3374_, 0);
lean_inc(v_a_3375_);
lean_dec_ref_known(v___x_3374_, 1);
if (lean_obj_tag(v_a_3375_) == 1)
{
lean_object* v_val_3376_; lean_object* v___x_3377_; 
v_val_3376_ = lean_ctor_get(v_a_3375_, 0);
lean_inc(v_val_3376_);
lean_dec_ref_known(v_a_3375_, 1);
v___x_3377_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(v___x_3373_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
if (lean_ptr_tag(v___x_3377_) == 0)
{
lean_object* v_a_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; 
v_a_3378_ = lean_ctor_get(v___x_3377_, 0);
lean_inc(v_a_3378_);
lean_dec_ref_known(v___x_3377_, 1);
v___x_3379_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__2));
v___x_3380_ = lean_st_mk_ref(v___x_3379_);
v___x_3381_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v_a_3378_, v_val_3376_, v___x_3379_, v___x_3380_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
if (lean_ptr_tag(v___x_3381_) == 0)
{
lean_object* v___x_3383_; uint8_t v_isShared_3384_; uint8_t v_isSharedCheck_3389_; 
v_isSharedCheck_3389_ = !lean_is_exclusive(v___x_3381_);
if (v_isSharedCheck_3389_ == 0)
{
lean_object* v_unused_3390_; 
v_unused_3390_ = lean_ctor_get(v___x_3381_, 0);
lean_dec(v_unused_3390_);
v___x_3383_ = v___x_3381_;
v_isShared_3384_ = v_isSharedCheck_3389_;
goto v_resetjp_3382_;
}
else
{
lean_dec(v___x_3381_);
v___x_3383_ = lean_box(0);
v_isShared_3384_ = v_isSharedCheck_3389_;
goto v_resetjp_3382_;
}
v_resetjp_3382_:
{
lean_object* v___x_3385_; lean_object* v___x_3387_; 
v___x_3385_ = lean_st_ref_get(v___x_3380_);
lean_dec(v___x_3380_);
if (v_isShared_3384_ == 0)
{
lean_ctor_set(v___x_3383_, 0, v___x_3385_);
v___x_3387_ = v___x_3383_;
goto v_reusejp_3386_;
}
else
{
lean_object* v_reuseFailAlloc_3388_; 
v_reuseFailAlloc_3388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3388_, 0, v___x_3385_);
v___x_3387_ = v_reuseFailAlloc_3388_;
goto v_reusejp_3386_;
}
v_reusejp_3386_:
{
return v___x_3387_;
}
}
}
else
{
lean_object* v_a_3391_; lean_object* v___x_3393_; uint8_t v_isShared_3394_; uint8_t v_isSharedCheck_3398_; 
lean_dec(v___x_3380_);
v_a_3391_ = lean_ctor_get(v___x_3381_, 0);
v_isSharedCheck_3398_ = !lean_is_exclusive(v___x_3381_);
if (v_isSharedCheck_3398_ == 0)
{
v___x_3393_ = v___x_3381_;
v_isShared_3394_ = v_isSharedCheck_3398_;
goto v_resetjp_3392_;
}
else
{
lean_inc(v_a_3391_);
lean_dec(v___x_3381_);
v___x_3393_ = lean_box(0);
v_isShared_3394_ = v_isSharedCheck_3398_;
goto v_resetjp_3392_;
}
v_resetjp_3392_:
{
lean_object* v___x_3396_; 
if (v_isShared_3394_ == 0)
{
v___x_3396_ = v___x_3393_;
goto v_reusejp_3395_;
}
else
{
lean_object* v_reuseFailAlloc_3397_; 
v_reuseFailAlloc_3397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3397_, 0, v_a_3391_);
v___x_3396_ = v_reuseFailAlloc_3397_;
goto v_reusejp_3395_;
}
v_reusejp_3395_:
{
return v___x_3396_;
}
}
}
}
else
{
lean_object* v_a_3399_; lean_object* v___x_3401_; uint8_t v_isShared_3402_; uint8_t v_isSharedCheck_3406_; 
lean_dec(v_val_3376_);
v_a_3399_ = lean_ctor_get(v___x_3377_, 0);
v_isSharedCheck_3406_ = !lean_is_exclusive(v___x_3377_);
if (v_isSharedCheck_3406_ == 0)
{
v___x_3401_ = v___x_3377_;
v_isShared_3402_ = v_isSharedCheck_3406_;
goto v_resetjp_3400_;
}
else
{
lean_inc(v_a_3399_);
lean_dec(v___x_3377_);
v___x_3401_ = lean_box(0);
v_isShared_3402_ = v_isSharedCheck_3406_;
goto v_resetjp_3400_;
}
v_resetjp_3400_:
{
lean_object* v___x_3404_; 
if (v_isShared_3402_ == 0)
{
v___x_3404_ = v___x_3401_;
goto v_reusejp_3403_;
}
else
{
lean_object* v_reuseFailAlloc_3405_; 
v_reuseFailAlloc_3405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3405_, 0, v_a_3399_);
v___x_3404_ = v_reuseFailAlloc_3405_;
goto v_reusejp_3403_;
}
v_reusejp_3403_:
{
return v___x_3404_;
}
}
}
}
else
{
lean_object* v___x_3407_; lean_object* v___x_3408_; 
lean_dec(v_a_3375_);
lean_dec_ref(v___x_3373_);
v___x_3407_ = lean_obj_once(&l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4, &l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4_once, _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4);
v___x_3408_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v___x_3407_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
return v___x_3408_;
}
}
else
{
lean_object* v_a_3409_; lean_object* v___x_3411_; uint8_t v_isShared_3412_; uint8_t v_isSharedCheck_3416_; 
lean_dec_ref(v___x_3373_);
v_a_3409_ = lean_ctor_get(v___x_3374_, 0);
v_isSharedCheck_3416_ = !lean_is_exclusive(v___x_3374_);
if (v_isSharedCheck_3416_ == 0)
{
v___x_3411_ = v___x_3374_;
v_isShared_3412_ = v_isSharedCheck_3416_;
goto v_resetjp_3410_;
}
else
{
lean_inc(v_a_3409_);
lean_dec(v___x_3374_);
v___x_3411_ = lean_box(0);
v_isShared_3412_ = v_isSharedCheck_3416_;
goto v_resetjp_3410_;
}
v_resetjp_3410_:
{
lean_object* v___x_3414_; 
if (v_isShared_3412_ == 0)
{
v___x_3414_ = v___x_3411_;
goto v_reusejp_3413_;
}
else
{
lean_object* v_reuseFailAlloc_3415_; 
v_reuseFailAlloc_3415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3415_, 0, v_a_3409_);
v___x_3414_ = v_reuseFailAlloc_3415_;
goto v_reusejp_3413_;
}
v_reusejp_3413_:
{
return v___x_3414_;
}
}
}
}
}
else
{
lean_object* v_a_3417_; lean_object* v___x_3419_; uint8_t v_isShared_3420_; uint8_t v_isSharedCheck_3424_; 
lean_dec(v_mvarId_3359_);
v_a_3417_ = lean_ctor_get(v___x_3365_, 0);
v_isSharedCheck_3424_ = !lean_is_exclusive(v___x_3365_);
if (v_isSharedCheck_3424_ == 0)
{
v___x_3419_ = v___x_3365_;
v_isShared_3420_ = v_isSharedCheck_3424_;
goto v_resetjp_3418_;
}
else
{
lean_inc(v_a_3417_);
lean_dec(v___x_3365_);
v___x_3419_ = lean_box(0);
v_isShared_3420_ = v_isSharedCheck_3424_;
goto v_resetjp_3418_;
}
v_resetjp_3418_:
{
lean_object* v___x_3422_; 
if (v_isShared_3420_ == 0)
{
v___x_3422_ = v___x_3419_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3423_; 
v_reuseFailAlloc_3423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3423_, 0, v_a_3417_);
v___x_3422_ = v_reuseFailAlloc_3423_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
return v___x_3422_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0___boxed(lean_object* v_mvarId_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_){
_start:
{
lean_object* v_res_3431_; 
v_res_3431_ = l_Lean_Meta_Match_splitDiteTree___lam__0(v_mvarId_3425_, v___y_3426_, v___y_3427_, v___y_3428_, v___y_3429_);
lean_dec(v___y_3429_);
lean_dec_ref(v___y_3428_);
lean_dec(v___y_3427_);
lean_dec_ref(v___y_3426_);
return v_res_3431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree(lean_object* v_mvarId_3432_, lean_object* v_a_3433_, lean_object* v_a_3434_, lean_object* v_a_3435_, lean_object* v_a_3436_){
_start:
{
lean_object* v___f_3438_; lean_object* v___x_3439_; 
lean_inc(v_mvarId_3432_);
v___f_3438_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_splitDiteTree___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3438_, 0, v_mvarId_3432_);
v___x_3439_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_3432_, v___f_3438_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_3439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___boxed(lean_object* v_mvarId_3440_, lean_object* v_a_3441_, lean_object* v_a_3442_, lean_object* v_a_3443_, lean_object* v_a_3444_, lean_object* v_a_3445_){
_start:
{
lean_object* v_res_3446_; 
v_res_3446_ = l_Lean_Meta_Match_splitDiteTree(v_mvarId_3440_, v_a_3441_, v_a_3442_, v_a_3443_, v_a_3444_);
lean_dec(v_a_3444_);
lean_dec_ref(v_a_3443_);
lean_dec(v_a_3442_);
lean_dec_ref(v_a_3441_);
return v_res_3446_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0(lean_object* v_00_u03b1_3447_, lean_object* v_msg_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_){
_start:
{
lean_object* v___x_3454_; 
v___x_3454_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v_msg_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_);
return v___x_3454_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___boxed(lean_object* v_00_u03b1_3455_, lean_object* v_msg_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_){
_start:
{
lean_object* v_res_3462_; 
v_res_3462_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0(v_00_u03b1_3455_, v_msg_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_);
lean_dec(v___y_3460_);
lean_dec_ref(v___y_3459_);
lean_dec(v___y_3458_);
lean_dec_ref(v___y_3457_);
return v_res_3462_;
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
