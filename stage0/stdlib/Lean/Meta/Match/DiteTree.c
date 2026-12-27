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
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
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
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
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
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg(lean_object* v_index_1005_, lean_object* v_hi_1006_, lean_object* v_pivot_1007_, lean_object* v_as_1008_, lean_object* v_i_1009_, lean_object* v_k_1010_){
_start:
{
uint8_t v___x_1011_; 
v___x_1011_ = lean_nat_dec_lt(v_k_1010_, v_hi_1006_);
if (v___x_1011_ == 0)
{
lean_object* v___x_1012_; lean_object* v___x_1013_; 
lean_dec(v_k_1010_);
v___x_1012_ = lean_array_fswap(v_as_1008_, v_i_1009_, v_hi_1006_);
v___x_1013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1013_, 0, v_i_1009_);
lean_ctor_set(v___x_1013_, 1, v___x_1012_);
return v___x_1013_;
}
else
{
lean_object* v___x_1014_; lean_object* v_fst_1015_; lean_object* v_fst_1016_; lean_object* v_varPos_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; uint8_t v___x_1020_; 
v___x_1014_ = lean_array_fget_borrowed(v_as_1008_, v_k_1010_);
v_fst_1015_ = lean_ctor_get(v___x_1014_, 0);
v_fst_1016_ = lean_ctor_get(v_pivot_1007_, 0);
v_varPos_1017_ = lean_ctor_get(v_index_1005_, 0);
v___x_1018_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_1017_, v_fst_1015_);
v___x_1019_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_1017_, v_fst_1016_);
v___x_1020_ = lean_nat_dec_lt(v___x_1018_, v___x_1019_);
lean_dec(v___x_1019_);
lean_dec(v___x_1018_);
if (v___x_1020_ == 0)
{
lean_object* v___x_1021_; lean_object* v___x_1022_; 
v___x_1021_ = lean_unsigned_to_nat(1u);
v___x_1022_ = lean_nat_add(v_k_1010_, v___x_1021_);
lean_dec(v_k_1010_);
v_k_1010_ = v___x_1022_;
goto _start;
}
else
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1024_ = lean_array_fswap(v_as_1008_, v_i_1009_, v_k_1010_);
v___x_1025_ = lean_unsigned_to_nat(1u);
v___x_1026_ = lean_nat_add(v_i_1009_, v___x_1025_);
lean_dec(v_i_1009_);
v___x_1027_ = lean_nat_add(v_k_1010_, v___x_1025_);
lean_dec(v_k_1010_);
v_as_1008_ = v___x_1024_;
v_i_1009_ = v___x_1026_;
v_k_1010_ = v___x_1027_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg___boxed(lean_object* v_index_1029_, lean_object* v_hi_1030_, lean_object* v_pivot_1031_, lean_object* v_as_1032_, lean_object* v_i_1033_, lean_object* v_k_1034_){
_start:
{
lean_object* v_res_1035_; 
v_res_1035_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg(v_index_1029_, v_hi_1030_, v_pivot_1031_, v_as_1032_, v_i_1033_, v_k_1034_);
lean_dec_ref(v_pivot_1031_);
lean_dec(v_hi_1030_);
lean_dec_ref(v_index_1029_);
return v_res_1035_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0(lean_object* v_index_1036_, lean_object* v_x_1037_, lean_object* v_x_1038_){
_start:
{
lean_object* v_fst_1039_; lean_object* v_fst_1040_; lean_object* v_varPos_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; uint8_t v___x_1044_; 
v_fst_1039_ = lean_ctor_get(v_x_1037_, 0);
v_fst_1040_ = lean_ctor_get(v_x_1038_, 0);
v_varPos_1041_ = lean_ctor_get(v_index_1036_, 0);
v___x_1042_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_1041_, v_fst_1039_);
v___x_1043_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_1041_, v_fst_1040_);
v___x_1044_ = lean_nat_dec_lt(v___x_1042_, v___x_1043_);
lean_dec(v___x_1043_);
lean_dec(v___x_1042_);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0___boxed(lean_object* v_index_1045_, lean_object* v_x_1046_, lean_object* v_x_1047_){
_start:
{
uint8_t v_res_1048_; lean_object* v_r_1049_; 
v_res_1048_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0(v_index_1045_, v_x_1046_, v_x_1047_);
lean_dec_ref(v_x_1047_);
lean_dec_ref(v_x_1046_);
lean_dec_ref(v_index_1045_);
v_r_1049_ = lean_box(v_res_1048_);
return v_r_1049_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(lean_object* v_index_1050_, lean_object* v_n_1051_, lean_object* v_as_1052_, lean_object* v_lo_1053_, lean_object* v_hi_1054_){
_start:
{
lean_object* v___y_1056_; uint8_t v___x_1066_; 
v___x_1066_ = lean_nat_dec_lt(v_lo_1053_, v_hi_1054_);
if (v___x_1066_ == 0)
{
lean_dec(v_lo_1053_);
return v_as_1052_;
}
else
{
lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v_mid_1069_; lean_object* v___y_1071_; lean_object* v___y_1077_; lean_object* v___x_1082_; lean_object* v___x_1083_; uint8_t v___x_1084_; 
v___x_1067_ = lean_nat_add(v_lo_1053_, v_hi_1054_);
v___x_1068_ = lean_unsigned_to_nat(1u);
v_mid_1069_ = lean_nat_shiftr(v___x_1067_, v___x_1068_);
lean_dec(v___x_1067_);
v___x_1082_ = lean_array_fget_borrowed(v_as_1052_, v_mid_1069_);
v___x_1083_ = lean_array_fget_borrowed(v_as_1052_, v_lo_1053_);
v___x_1084_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0(v_index_1050_, v___x_1082_, v___x_1083_);
if (v___x_1084_ == 0)
{
v___y_1077_ = v_as_1052_;
goto v___jp_1076_;
}
else
{
lean_object* v___x_1085_; 
v___x_1085_ = lean_array_fswap(v_as_1052_, v_lo_1053_, v_mid_1069_);
v___y_1077_ = v___x_1085_;
goto v___jp_1076_;
}
v___jp_1070_:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; uint8_t v___x_1074_; 
v___x_1072_ = lean_array_fget_borrowed(v___y_1071_, v_mid_1069_);
v___x_1073_ = lean_array_fget_borrowed(v___y_1071_, v_hi_1054_);
v___x_1074_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0(v_index_1050_, v___x_1072_, v___x_1073_);
if (v___x_1074_ == 0)
{
lean_dec(v_mid_1069_);
v___y_1056_ = v___y_1071_;
goto v___jp_1055_;
}
else
{
lean_object* v___x_1075_; 
v___x_1075_ = lean_array_fswap(v___y_1071_, v_mid_1069_, v_hi_1054_);
lean_dec(v_mid_1069_);
v___y_1056_ = v___x_1075_;
goto v___jp_1055_;
}
}
v___jp_1076_:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1078_ = lean_array_fget_borrowed(v___y_1077_, v_hi_1054_);
v___x_1079_ = lean_array_fget_borrowed(v___y_1077_, v_lo_1053_);
v___x_1080_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0(v_index_1050_, v___x_1078_, v___x_1079_);
if (v___x_1080_ == 0)
{
v___y_1071_ = v___y_1077_;
goto v___jp_1070_;
}
else
{
lean_object* v___x_1081_; 
v___x_1081_ = lean_array_fswap(v___y_1077_, v_lo_1053_, v_hi_1054_);
v___y_1071_ = v___x_1081_;
goto v___jp_1070_;
}
}
}
v___jp_1055_:
{
lean_object* v_pivot_1057_; lean_object* v___x_1058_; lean_object* v_fst_1059_; lean_object* v_snd_1060_; uint8_t v___x_1061_; 
v_pivot_1057_ = lean_array_fget(v___y_1056_, v_hi_1054_);
lean_inc_n(v_lo_1053_, 2);
v___x_1058_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg(v_index_1050_, v_hi_1054_, v_pivot_1057_, v___y_1056_, v_lo_1053_, v_lo_1053_);
lean_dec(v_pivot_1057_);
v_fst_1059_ = lean_ctor_get(v___x_1058_, 0);
lean_inc(v_fst_1059_);
v_snd_1060_ = lean_ctor_get(v___x_1058_, 1);
lean_inc(v_snd_1060_);
lean_dec_ref(v___x_1058_);
v___x_1061_ = lean_nat_dec_le(v_hi_1054_, v_fst_1059_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1062_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1050_, v_n_1051_, v_snd_1060_, v_lo_1053_, v_fst_1059_);
v___x_1063_ = lean_unsigned_to_nat(1u);
v___x_1064_ = lean_nat_add(v_fst_1059_, v___x_1063_);
lean_dec(v_fst_1059_);
v_as_1052_ = v___x_1062_;
v_lo_1053_ = v___x_1064_;
goto _start;
}
else
{
lean_dec(v_fst_1059_);
lean_dec(v_lo_1053_);
return v_snd_1060_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___boxed(lean_object* v_index_1086_, lean_object* v_n_1087_, lean_object* v_as_1088_, lean_object* v_lo_1089_, lean_object* v_hi_1090_){
_start:
{
lean_object* v_res_1091_; 
v_res_1091_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1086_, v_n_1087_, v_as_1088_, v_lo_1089_, v_hi_1090_);
lean_dec(v_hi_1090_);
lean_dec(v_n_1087_);
lean_dec_ref(v_index_1086_);
return v_res_1091_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(lean_object* v_index_1092_, lean_object* v_tests_1093_){
_start:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; uint8_t v___x_1096_; 
v___x_1094_ = lean_array_get_size(v_tests_1093_);
v___x_1095_ = lean_unsigned_to_nat(0u);
v___x_1096_ = lean_nat_dec_eq(v___x_1094_, v___x_1095_);
if (v___x_1096_ == 0)
{
lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___y_1100_; uint8_t v___x_1104_; 
v___x_1097_ = lean_unsigned_to_nat(1u);
v___x_1098_ = lean_nat_sub(v___x_1094_, v___x_1097_);
v___x_1104_ = lean_nat_dec_le(v___x_1095_, v___x_1098_);
if (v___x_1104_ == 0)
{
lean_inc(v___x_1098_);
v___y_1100_ = v___x_1098_;
goto v___jp_1099_;
}
else
{
v___y_1100_ = v___x_1095_;
goto v___jp_1099_;
}
v___jp_1099_:
{
uint8_t v___x_1101_; 
v___x_1101_ = lean_nat_dec_le(v___y_1100_, v___x_1098_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1102_; 
lean_dec(v___x_1098_);
lean_inc(v___y_1100_);
v___x_1102_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1092_, v___x_1094_, v_tests_1093_, v___y_1100_, v___y_1100_);
lean_dec(v___y_1100_);
return v___x_1102_;
}
else
{
lean_object* v___x_1103_; 
v___x_1103_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1092_, v___x_1094_, v_tests_1093_, v___y_1100_, v___x_1098_);
lean_dec(v___x_1098_);
return v___x_1103_;
}
}
}
else
{
return v_tests_1093_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___boxed(lean_object* v_index_1105_, lean_object* v_tests_1106_){
_start:
{
lean_object* v_res_1107_; 
v_res_1107_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(v_index_1105_, v_tests_1106_);
lean_dec_ref(v_index_1105_);
return v_res_1107_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1(lean_object* v_index_1108_, lean_object* v_n_1109_, lean_object* v_as_1110_, lean_object* v_lo_1111_, lean_object* v_hi_1112_, lean_object* v_w_1113_, lean_object* v_hlo_1114_, lean_object* v_hhi_1115_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1108_, v_n_1109_, v_as_1110_, v_lo_1111_, v_hi_1112_);
return v___x_1116_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___boxed(lean_object* v_index_1117_, lean_object* v_n_1118_, lean_object* v_as_1119_, lean_object* v_lo_1120_, lean_object* v_hi_1121_, lean_object* v_w_1122_, lean_object* v_hlo_1123_, lean_object* v_hhi_1124_){
_start:
{
lean_object* v_res_1125_; 
v_res_1125_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1(v_index_1117_, v_n_1118_, v_as_1119_, v_lo_1120_, v_hi_1121_, v_w_1122_, v_hlo_1123_, v_hhi_1124_);
lean_dec(v_hi_1121_);
lean_dec(v_n_1118_);
lean_dec_ref(v_index_1117_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2(lean_object* v_index_1126_, lean_object* v_n_1127_, lean_object* v_lo_1128_, lean_object* v_hi_1129_, lean_object* v_hhi_1130_, lean_object* v_pivot_1131_, lean_object* v_as_1132_, lean_object* v_i_1133_, lean_object* v_k_1134_, lean_object* v_ilo_1135_, lean_object* v_ik_1136_, lean_object* v_w_1137_){
_start:
{
lean_object* v___x_1138_; 
v___x_1138_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg(v_index_1126_, v_hi_1129_, v_pivot_1131_, v_as_1132_, v_i_1133_, v_k_1134_);
return v___x_1138_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___boxed(lean_object* v_index_1139_, lean_object* v_n_1140_, lean_object* v_lo_1141_, lean_object* v_hi_1142_, lean_object* v_hhi_1143_, lean_object* v_pivot_1144_, lean_object* v_as_1145_, lean_object* v_i_1146_, lean_object* v_k_1147_, lean_object* v_ilo_1148_, lean_object* v_ik_1149_, lean_object* v_w_1150_){
_start:
{
lean_object* v_res_1151_; 
v_res_1151_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2(v_index_1139_, v_n_1140_, v_lo_1141_, v_hi_1142_, v_hhi_1143_, v_pivot_1144_, v_as_1145_, v_i_1146_, v_k_1147_, v_ilo_1148_, v_ik_1149_, v_w_1150_);
lean_dec_ref(v_pivot_1144_);
lean_dec(v_hi_1142_);
lean_dec(v_lo_1141_);
lean_dec(v_n_1140_);
lean_dec_ref(v_index_1139_);
return v_res_1151_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(lean_object* v_a_1152_, lean_object* v_b_1153_, lean_object* v_x_1154_){
_start:
{
if (!lean_is_scalar(v_x_1154_))
{
lean_object* v_key_1155_; lean_object* v_value_1156_; lean_object* v_tail_1157_; lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1173_; 
v_key_1155_ = lean_ctor_get(v_x_1154_, 0);
v_value_1156_ = lean_ctor_get(v_x_1154_, 1);
v_tail_1157_ = lean_ctor_get(v_x_1154_, 2);
v_isSharedCheck_1173_ = !lean_is_exclusive(v_x_1154_);
if (v_isSharedCheck_1173_ == 0)
{
v___x_1159_ = v_x_1154_;
v_isShared_1160_ = v_isSharedCheck_1173_;
goto v_resetjp_1158_;
}
else
{
lean_inc(v_tail_1157_);
lean_inc(v_value_1156_);
lean_inc(v_key_1155_);
lean_dec(v_x_1154_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1173_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
lean_object* v_fst_1166_; lean_object* v_snd_1167_; lean_object* v_fst_1168_; lean_object* v_snd_1169_; uint8_t v___x_1170_; 
v_fst_1166_ = lean_ctor_get(v_key_1155_, 0);
v_snd_1167_ = lean_ctor_get(v_key_1155_, 1);
v_fst_1168_ = lean_ctor_get(v_a_1152_, 0);
v_snd_1169_ = lean_ctor_get(v_a_1152_, 1);
v___x_1170_ = l_Lean_instBEqFVarId_beq(v_fst_1166_, v_fst_1168_);
if (v___x_1170_ == 0)
{
goto v___jp_1161_;
}
else
{
uint8_t v___x_1171_; 
v___x_1171_ = lean_expr_eqv(v_snd_1167_, v_snd_1169_);
if (v___x_1171_ == 0)
{
goto v___jp_1161_;
}
else
{
lean_object* v___x_1172_; 
lean_del_object(v___x_1159_);
lean_dec(v_value_1156_);
lean_dec(v_key_1155_);
v___x_1172_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1172_, 0, v_a_1152_);
lean_ctor_set(v___x_1172_, 1, v_b_1153_);
lean_ctor_set(v___x_1172_, 2, v_tail_1157_);
return v___x_1172_;
}
}
v___jp_1161_:
{
lean_object* v___x_1162_; lean_object* v___x_1164_; 
v___x_1162_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1152_, v_b_1153_, v_tail_1157_);
if (v_isShared_1160_ == 0)
{
lean_ctor_set(v___x_1159_, 2, v___x_1162_);
v___x_1164_ = v___x_1159_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v_key_1155_);
lean_ctor_set(v_reuseFailAlloc_1165_, 1, v_value_1156_);
lean_ctor_set(v_reuseFailAlloc_1165_, 2, v___x_1162_);
v___x_1164_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
return v___x_1164_;
}
}
}
}
else
{
lean_dec(v_b_1153_);
lean_dec_ref(v_a_1152_);
return v_x_1154_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(lean_object* v_x_1174_, lean_object* v_x_1175_){
_start:
{
if (!lean_is_scalar(v_x_1175_))
{
lean_object* v_key_1176_; lean_object* v_value_1177_; lean_object* v_tail_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1205_; 
v_key_1176_ = lean_ctor_get(v_x_1175_, 0);
v_value_1177_ = lean_ctor_get(v_x_1175_, 1);
v_tail_1178_ = lean_ctor_get(v_x_1175_, 2);
v_isSharedCheck_1205_ = !lean_is_exclusive(v_x_1175_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1180_ = v_x_1175_;
v_isShared_1181_ = v_isSharedCheck_1205_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_tail_1178_);
lean_inc(v_value_1177_);
lean_inc(v_key_1176_);
lean_dec(v_x_1175_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1205_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v_fst_1182_; lean_object* v_snd_1183_; lean_object* v___x_1184_; uint64_t v___x_1185_; uint64_t v___x_1186_; uint64_t v___x_1187_; uint64_t v___x_1188_; uint64_t v___x_1189_; uint64_t v_fold_1190_; uint64_t v___x_1191_; uint64_t v___x_1192_; uint64_t v___x_1193_; size_t v___x_1194_; size_t v___x_1195_; size_t v___x_1196_; size_t v___x_1197_; size_t v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1201_; 
v_fst_1182_ = lean_ctor_get(v_key_1176_, 0);
v_snd_1183_ = lean_ctor_get(v_key_1176_, 1);
v___x_1184_ = lean_array_get_size(v_x_1174_);
v___x_1185_ = l_Lean_instHashableFVarId_hash(v_fst_1182_);
v___x_1186_ = l_Lean_Expr_hash(v_snd_1183_);
v___x_1187_ = lean_uint64_mix_hash(v___x_1185_, v___x_1186_);
v___x_1188_ = 32ULL;
v___x_1189_ = lean_uint64_shift_right(v___x_1187_, v___x_1188_);
v_fold_1190_ = lean_uint64_xor(v___x_1187_, v___x_1189_);
v___x_1191_ = 16ULL;
v___x_1192_ = lean_uint64_shift_right(v_fold_1190_, v___x_1191_);
v___x_1193_ = lean_uint64_xor(v_fold_1190_, v___x_1192_);
v___x_1194_ = lean_uint64_to_usize(v___x_1193_);
v___x_1195_ = lean_usize_of_nat(v___x_1184_);
v___x_1196_ = ((size_t)1ULL);
v___x_1197_ = lean_usize_sub(v___x_1195_, v___x_1196_);
v___x_1198_ = lean_usize_land(v___x_1194_, v___x_1197_);
v___x_1199_ = lean_array_uget_borrowed(v_x_1174_, v___x_1198_);
lean_inc(v___x_1199_);
if (v_isShared_1181_ == 0)
{
lean_ctor_set(v___x_1180_, 2, v___x_1199_);
v___x_1201_ = v___x_1180_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v_key_1176_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v_value_1177_);
lean_ctor_set(v_reuseFailAlloc_1204_, 2, v___x_1199_);
v___x_1201_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
lean_object* v___x_1202_; 
v___x_1202_ = lean_array_uset(v_x_1174_, v___x_1198_, v___x_1201_);
v_x_1174_ = v___x_1202_;
v_x_1175_ = v_tail_1178_;
goto _start;
}
}
}
else
{
return v_x_1174_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(lean_object* v_i_1206_, lean_object* v_source_1207_, lean_object* v_target_1208_){
_start:
{
lean_object* v___x_1209_; uint8_t v___x_1210_; 
v___x_1209_ = lean_array_get_size(v_source_1207_);
v___x_1210_ = lean_nat_dec_lt(v_i_1206_, v___x_1209_);
if (v___x_1210_ == 0)
{
lean_dec_ref(v_source_1207_);
lean_dec(v_i_1206_);
return v_target_1208_;
}
else
{
lean_object* v_xs_1211_; lean_object* v_es_1212_; lean_object* v___x_1213_; lean_object* v_source_1214_; lean_object* v_target_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; 
v_xs_1211_ = lean_ensure_exclusive_array(v_source_1207_);
v_es_1212_ = lean_array_fget_borrowed(v_xs_1211_, v_i_1206_);
v___x_1213_ = lean_box(0);
v_source_1214_ = lean_array_fset_exclusive_no_dec(v_xs_1211_, v_i_1206_, v___x_1213_);
v_target_1215_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(v_target_1208_, v_es_1212_);
v___x_1216_ = lean_unsigned_to_nat(1u);
v___x_1217_ = lean_nat_add(v_i_1206_, v___x_1216_);
lean_dec(v_i_1206_);
v_i_1206_ = v___x_1217_;
v_source_1207_ = v_source_1214_;
v_target_1208_ = v_target_1215_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(lean_object* v_data_1219_){
_start:
{
lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v_nbuckets_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1220_ = lean_array_get_size(v_data_1219_);
v___x_1221_ = lean_unsigned_to_nat(2u);
v_nbuckets_1222_ = lean_nat_mul(v___x_1220_, v___x_1221_);
v___x_1223_ = lean_unsigned_to_nat(0u);
v___x_1224_ = lean_box(0);
v___x_1225_ = lean_mk_array(v_nbuckets_1222_, v___x_1224_);
v___x_1226_ = lean_array_propagate_mark(v_data_1219_, v___x_1225_);
v___x_1227_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(v___x_1223_, v_data_1219_, v___x_1226_);
return v___x_1227_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(lean_object* v_a_1228_, lean_object* v_x_1229_){
_start:
{
if (!lean_is_scalar(v_x_1229_))
{
lean_object* v_key_1231_; lean_object* v_tail_1232_; lean_object* v_fst_1233_; lean_object* v_snd_1234_; lean_object* v_fst_1235_; lean_object* v_snd_1236_; uint8_t v___x_1237_; 
v_key_1231_ = lean_ctor_get(v_x_1229_, 0);
v_tail_1232_ = lean_ctor_get(v_x_1229_, 2);
v_fst_1233_ = lean_ctor_get(v_key_1231_, 0);
v_snd_1234_ = lean_ctor_get(v_key_1231_, 1);
v_fst_1235_ = lean_ctor_get(v_a_1228_, 0);
v_snd_1236_ = lean_ctor_get(v_a_1228_, 1);
v___x_1237_ = l_Lean_instBEqFVarId_beq(v_fst_1233_, v_fst_1235_);
if (v___x_1237_ == 0)
{
v_x_1229_ = v_tail_1232_;
goto _start;
}
else
{
uint8_t v___x_1239_; 
v___x_1239_ = lean_expr_eqv(v_snd_1234_, v_snd_1236_);
if (v___x_1239_ == 0)
{
v_x_1229_ = v_tail_1232_;
goto _start;
}
else
{
return v___x_1239_;
}
}
}
else
{
uint8_t v___x_1230_; 
v___x_1230_ = 0;
return v___x_1230_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg___boxed(lean_object* v_a_1241_, lean_object* v_x_1242_){
_start:
{
uint8_t v_res_1243_; lean_object* v_r_1244_; 
v_res_1243_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1241_, v_x_1242_);
lean_dec(v_x_1242_);
lean_dec_ref(v_a_1241_);
v_r_1244_ = lean_box(v_res_1243_);
return v_r_1244_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(lean_object* v_m_1245_, lean_object* v_a_1246_, lean_object* v_b_1247_){
_start:
{
lean_object* v_size_1248_; lean_object* v_buckets_1249_; lean_object* v___x_1251_; uint8_t v_isShared_1252_; uint8_t v_isSharedCheck_1296_; 
v_size_1248_ = lean_ctor_get(v_m_1245_, 0);
v_buckets_1249_ = lean_ctor_get(v_m_1245_, 1);
v_isSharedCheck_1296_ = !lean_is_exclusive(v_m_1245_);
if (v_isSharedCheck_1296_ == 0)
{
v___x_1251_ = v_m_1245_;
v_isShared_1252_ = v_isSharedCheck_1296_;
goto v_resetjp_1250_;
}
else
{
lean_inc(v_buckets_1249_);
lean_inc(v_size_1248_);
lean_dec(v_m_1245_);
v___x_1251_ = lean_box(0);
v_isShared_1252_ = v_isSharedCheck_1296_;
goto v_resetjp_1250_;
}
v_resetjp_1250_:
{
lean_object* v_fst_1253_; lean_object* v_snd_1254_; lean_object* v___x_1255_; uint64_t v___x_1256_; uint64_t v___x_1257_; uint64_t v___x_1258_; uint64_t v___x_1259_; uint64_t v___x_1260_; uint64_t v_fold_1261_; uint64_t v___x_1262_; uint64_t v___x_1263_; uint64_t v___x_1264_; size_t v___x_1265_; size_t v___x_1266_; size_t v___x_1267_; size_t v___x_1268_; size_t v___x_1269_; lean_object* v_bkt_1270_; uint8_t v___x_1271_; 
v_fst_1253_ = lean_ctor_get(v_a_1246_, 0);
v_snd_1254_ = lean_ctor_get(v_a_1246_, 1);
v___x_1255_ = lean_array_get_size(v_buckets_1249_);
v___x_1256_ = l_Lean_instHashableFVarId_hash(v_fst_1253_);
v___x_1257_ = l_Lean_Expr_hash(v_snd_1254_);
v___x_1258_ = lean_uint64_mix_hash(v___x_1256_, v___x_1257_);
v___x_1259_ = 32ULL;
v___x_1260_ = lean_uint64_shift_right(v___x_1258_, v___x_1259_);
v_fold_1261_ = lean_uint64_xor(v___x_1258_, v___x_1260_);
v___x_1262_ = 16ULL;
v___x_1263_ = lean_uint64_shift_right(v_fold_1261_, v___x_1262_);
v___x_1264_ = lean_uint64_xor(v_fold_1261_, v___x_1263_);
v___x_1265_ = lean_uint64_to_usize(v___x_1264_);
v___x_1266_ = lean_usize_of_nat(v___x_1255_);
v___x_1267_ = ((size_t)1ULL);
v___x_1268_ = lean_usize_sub(v___x_1266_, v___x_1267_);
v___x_1269_ = lean_usize_land(v___x_1265_, v___x_1268_);
v_bkt_1270_ = lean_array_uget_borrowed(v_buckets_1249_, v___x_1269_);
v___x_1271_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1246_, v_bkt_1270_);
if (v___x_1271_ == 0)
{
lean_object* v___x_1272_; lean_object* v_size_x27_1273_; lean_object* v___x_1274_; lean_object* v_buckets_x27_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; uint8_t v___x_1281_; 
v___x_1272_ = lean_unsigned_to_nat(1u);
v_size_x27_1273_ = lean_nat_add(v_size_1248_, v___x_1272_);
lean_dec(v_size_1248_);
lean_inc(v_bkt_1270_);
v___x_1274_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1274_, 0, v_a_1246_);
lean_ctor_set(v___x_1274_, 1, v_b_1247_);
lean_ctor_set(v___x_1274_, 2, v_bkt_1270_);
v_buckets_x27_1275_ = lean_array_uset(v_buckets_1249_, v___x_1269_, v___x_1274_);
v___x_1276_ = lean_unsigned_to_nat(4u);
v___x_1277_ = lean_nat_mul(v_size_x27_1273_, v___x_1276_);
v___x_1278_ = lean_unsigned_to_nat(3u);
v___x_1279_ = lean_nat_div(v___x_1277_, v___x_1278_);
lean_dec(v___x_1277_);
v___x_1280_ = lean_array_get_size(v_buckets_x27_1275_);
v___x_1281_ = lean_nat_dec_le(v___x_1279_, v___x_1280_);
lean_dec(v___x_1279_);
if (v___x_1281_ == 0)
{
lean_object* v_val_1282_; lean_object* v___x_1284_; 
v_val_1282_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(v_buckets_x27_1275_);
if (v_isShared_1252_ == 0)
{
lean_ctor_set(v___x_1251_, 1, v_val_1282_);
lean_ctor_set(v___x_1251_, 0, v_size_x27_1273_);
v___x_1284_ = v___x_1251_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v_size_x27_1273_);
lean_ctor_set(v_reuseFailAlloc_1285_, 1, v_val_1282_);
v___x_1284_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
return v___x_1284_;
}
}
else
{
lean_object* v___x_1287_; 
if (v_isShared_1252_ == 0)
{
lean_ctor_set(v___x_1251_, 1, v_buckets_x27_1275_);
lean_ctor_set(v___x_1251_, 0, v_size_x27_1273_);
v___x_1287_ = v___x_1251_;
goto v_reusejp_1286_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v_size_x27_1273_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_buckets_x27_1275_);
v___x_1287_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1286_;
}
v_reusejp_1286_:
{
return v___x_1287_;
}
}
}
else
{
lean_object* v___x_1289_; lean_object* v_buckets_x27_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1294_; 
lean_inc(v_bkt_1270_);
v___x_1289_ = lean_box(0);
v_buckets_x27_1290_ = lean_array_uset(v_buckets_1249_, v___x_1269_, v___x_1289_);
v___x_1291_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1246_, v_b_1247_, v_bkt_1270_);
v___x_1292_ = lean_array_uset(v_buckets_x27_1290_, v___x_1269_, v___x_1291_);
if (v_isShared_1252_ == 0)
{
lean_ctor_set(v___x_1251_, 1, v___x_1292_);
v___x_1294_ = v___x_1251_;
goto v_reusejp_1293_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v_size_1248_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v___x_1292_);
v___x_1294_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1293_;
}
v_reusejp_1293_:
{
return v___x_1294_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(lean_object* v_a_1297_, lean_object* v_x_1298_){
_start:
{
if (!lean_is_scalar(v_x_1298_))
{
lean_object* v_key_1300_; lean_object* v_value_1301_; lean_object* v_tail_1302_; lean_object* v_fst_1303_; lean_object* v_snd_1304_; lean_object* v_fst_1305_; lean_object* v_snd_1306_; uint8_t v___x_1307_; 
v_key_1300_ = lean_ctor_get(v_x_1298_, 0);
v_value_1301_ = lean_ctor_get(v_x_1298_, 1);
v_tail_1302_ = lean_ctor_get(v_x_1298_, 2);
v_fst_1303_ = lean_ctor_get(v_key_1300_, 0);
v_snd_1304_ = lean_ctor_get(v_key_1300_, 1);
v_fst_1305_ = lean_ctor_get(v_a_1297_, 0);
v_snd_1306_ = lean_ctor_get(v_a_1297_, 1);
v___x_1307_ = l_Lean_instBEqFVarId_beq(v_fst_1303_, v_fst_1305_);
if (v___x_1307_ == 0)
{
v_x_1298_ = v_tail_1302_;
goto _start;
}
else
{
uint8_t v___x_1309_; 
v___x_1309_ = lean_expr_eqv(v_snd_1304_, v_snd_1306_);
if (v___x_1309_ == 0)
{
v_x_1298_ = v_tail_1302_;
goto _start;
}
else
{
lean_object* v___x_1311_; 
lean_inc(v_value_1301_);
v___x_1311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1311_, 0, v_value_1301_);
return v___x_1311_;
}
}
}
else
{
lean_object* v___x_1299_; 
v___x_1299_ = lean_box(0);
return v___x_1299_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg___boxed(lean_object* v_a_1312_, lean_object* v_x_1313_){
_start:
{
lean_object* v_res_1314_; 
v_res_1314_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1312_, v_x_1313_);
lean_dec(v_x_1313_);
lean_dec_ref(v_a_1312_);
return v_res_1314_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(lean_object* v_m_1315_, lean_object* v_a_1316_){
_start:
{
lean_object* v_buckets_1317_; lean_object* v_fst_1318_; lean_object* v_snd_1319_; lean_object* v___x_1320_; uint64_t v___x_1321_; uint64_t v___x_1322_; uint64_t v___x_1323_; uint64_t v___x_1324_; uint64_t v___x_1325_; uint64_t v_fold_1326_; uint64_t v___x_1327_; uint64_t v___x_1328_; uint64_t v___x_1329_; size_t v___x_1330_; size_t v___x_1331_; size_t v___x_1332_; size_t v___x_1333_; size_t v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; 
v_buckets_1317_ = lean_ctor_get(v_m_1315_, 1);
v_fst_1318_ = lean_ctor_get(v_a_1316_, 0);
v_snd_1319_ = lean_ctor_get(v_a_1316_, 1);
v___x_1320_ = lean_array_get_size(v_buckets_1317_);
v___x_1321_ = l_Lean_instHashableFVarId_hash(v_fst_1318_);
v___x_1322_ = l_Lean_Expr_hash(v_snd_1319_);
v___x_1323_ = lean_uint64_mix_hash(v___x_1321_, v___x_1322_);
v___x_1324_ = 32ULL;
v___x_1325_ = lean_uint64_shift_right(v___x_1323_, v___x_1324_);
v_fold_1326_ = lean_uint64_xor(v___x_1323_, v___x_1325_);
v___x_1327_ = 16ULL;
v___x_1328_ = lean_uint64_shift_right(v_fold_1326_, v___x_1327_);
v___x_1329_ = lean_uint64_xor(v_fold_1326_, v___x_1328_);
v___x_1330_ = lean_uint64_to_usize(v___x_1329_);
v___x_1331_ = lean_usize_of_nat(v___x_1320_);
v___x_1332_ = ((size_t)1ULL);
v___x_1333_ = lean_usize_sub(v___x_1331_, v___x_1332_);
v___x_1334_ = lean_usize_land(v___x_1330_, v___x_1333_);
v___x_1335_ = lean_array_uget_borrowed(v_buckets_1317_, v___x_1334_);
v___x_1336_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1316_, v___x_1335_);
return v___x_1336_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg___boxed(lean_object* v_m_1337_, lean_object* v_a_1338_){
_start:
{
lean_object* v_res_1339_; 
v_res_1339_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_m_1337_, v_a_1338_);
lean_dec_ref(v_a_1338_);
lean_dec_ref(v_m_1337_);
return v_res_1339_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(lean_object* v_as_1340_, size_t v_sz_1341_, size_t v_i_1342_, lean_object* v_b_1343_){
_start:
{
lean_object* v_a_1345_; uint8_t v___x_1349_; 
v___x_1349_ = lean_usize_dec_lt(v_i_1342_, v_sz_1341_);
if (v___x_1349_ == 0)
{
return v_b_1343_;
}
else
{
lean_object* v_fst_1350_; lean_object* v_snd_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1387_; 
v_fst_1350_ = lean_ctor_get(v_b_1343_, 0);
v_snd_1351_ = lean_ctor_get(v_b_1343_, 1);
v_isSharedCheck_1387_ = !lean_is_exclusive(v_b_1343_);
if (v_isSharedCheck_1387_ == 0)
{
v___x_1353_ = v_b_1343_;
v_isShared_1354_ = v_isSharedCheck_1387_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_snd_1351_);
lean_inc(v_fst_1350_);
lean_dec(v_b_1343_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1387_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v_children_1357_; lean_object* v_a_1358_; lean_object* v___x_1359_; 
v___x_1355_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_1356_ = lean_array_get_borrowed(v___x_1355_, v_fst_1350_, v_snd_1351_);
v_children_1357_ = lean_ctor_get(v___x_1356_, 1);
v_a_1358_ = lean_array_uget_borrowed(v_as_1340_, v_i_1342_);
v___x_1359_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_children_1357_, v_a_1358_);
if (lean_obj_tag(v___x_1359_) == 1)
{
lean_object* v_val_1360_; lean_object* v___x_1362_; 
lean_dec(v_snd_1351_);
v_val_1360_ = lean_ctor_get(v___x_1359_, 0);
lean_inc(v_val_1360_);
lean_dec_ref_known(v___x_1359_, 1);
if (v_isShared_1354_ == 0)
{
lean_ctor_set(v___x_1353_, 1, v_val_1360_);
v___x_1362_ = v___x_1353_;
goto v_reusejp_1361_;
}
else
{
lean_object* v_reuseFailAlloc_1363_; 
v_reuseFailAlloc_1363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1363_, 0, v_fst_1350_);
lean_ctor_set(v_reuseFailAlloc_1363_, 1, v_val_1360_);
v___x_1362_ = v_reuseFailAlloc_1363_;
goto v_reusejp_1361_;
}
v_reusejp_1361_:
{
v_a_1345_ = v___x_1362_;
goto v___jp_1344_;
}
}
else
{
lean_object* v___x_1364_; lean_object* v___y_1366_; uint8_t v___x_1372_; 
lean_dec(v___x_1359_);
v___x_1364_ = lean_array_get_size(v_fst_1350_);
v___x_1372_ = lean_nat_dec_lt(v_snd_1351_, v___x_1364_);
if (v___x_1372_ == 0)
{
lean_dec(v_snd_1351_);
v___y_1366_ = v_fst_1350_;
goto v___jp_1365_;
}
else
{
lean_object* v_v_1373_; lean_object* v_hyps_1374_; lean_object* v_children_1375_; lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1386_; 
v_v_1373_ = lean_array_fget(v_fst_1350_, v_snd_1351_);
v_hyps_1374_ = lean_ctor_get(v_v_1373_, 0);
v_children_1375_ = lean_ctor_get(v_v_1373_, 1);
v_isSharedCheck_1386_ = !lean_is_exclusive(v_v_1373_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1377_ = v_v_1373_;
v_isShared_1378_ = v_isSharedCheck_1386_;
goto v_resetjp_1376_;
}
else
{
lean_inc(v_children_1375_);
lean_inc(v_hyps_1374_);
lean_dec(v_v_1373_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1386_;
goto v_resetjp_1376_;
}
v_resetjp_1376_:
{
lean_object* v___x_1379_; lean_object* v_xs_x27_1380_; lean_object* v___x_1381_; lean_object* v___x_1383_; 
v___x_1379_ = lean_box(0);
v_xs_x27_1380_ = lean_array_fset(v_fst_1350_, v_snd_1351_, v___x_1379_);
lean_inc(v_a_1358_);
v___x_1381_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(v_children_1375_, v_a_1358_, v___x_1364_);
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 1, v___x_1381_);
v___x_1383_ = v___x_1377_;
goto v_reusejp_1382_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v_hyps_1374_);
lean_ctor_set(v_reuseFailAlloc_1385_, 1, v___x_1381_);
v___x_1383_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1382_;
}
v_reusejp_1382_:
{
lean_object* v___x_1384_; 
v___x_1384_ = lean_array_fset(v_xs_x27_1380_, v_snd_1351_, v___x_1383_);
lean_dec(v_snd_1351_);
v___y_1366_ = v___x_1384_;
goto v___jp_1365_;
}
}
}
v___jp_1365_:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1370_; 
v___x_1367_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3);
v___x_1368_ = lean_array_push(v___y_1366_, v___x_1367_);
if (v_isShared_1354_ == 0)
{
lean_ctor_set(v___x_1353_, 1, v___x_1364_);
lean_ctor_set(v___x_1353_, 0, v___x_1368_);
v___x_1370_ = v___x_1353_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v___x_1368_);
lean_ctor_set(v_reuseFailAlloc_1371_, 1, v___x_1364_);
v___x_1370_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
v_a_1345_ = v___x_1370_;
goto v___jp_1344_;
}
}
}
}
}
v___jp_1344_:
{
size_t v___x_1346_; size_t v___x_1347_; 
v___x_1346_ = ((size_t)1ULL);
v___x_1347_ = lean_usize_add(v_i_1342_, v___x_1346_);
v_i_1342_ = v___x_1347_;
v_b_1343_ = v_a_1345_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2___boxed(lean_object* v_as_1388_, lean_object* v_sz_1389_, lean_object* v_i_1390_, lean_object* v_b_1391_){
_start:
{
size_t v_sz_boxed_1392_; size_t v_i_boxed_1393_; lean_object* v_res_1394_; 
v_sz_boxed_1392_ = lean_unbox_usize(v_sz_1389_);
lean_dec(v_sz_1389_);
v_i_boxed_1393_ = lean_unbox_usize(v_i_1390_);
lean_dec(v_i_1390_);
v_res_1394_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(v_as_1388_, v_sz_boxed_1392_, v_i_boxed_1393_, v_b_1391_);
lean_dec_ref(v_as_1388_);
return v_res_1394_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(lean_object* v_index_1395_, lean_object* v_fvarId_1396_, lean_object* v_tests_1397_){
_start:
{
lean_object* v_varPos_1398_; lean_object* v_nodes_1399_; lean_object* v_tests_1400_; lean_object* v___x_1402_; uint8_t v_isShared_1403_; uint8_t v_isSharedCheck_1433_; 
v_varPos_1398_ = lean_ctor_get(v_index_1395_, 0);
lean_inc_ref(v_varPos_1398_);
v_nodes_1399_ = lean_ctor_get(v_index_1395_, 1);
lean_inc_ref(v_nodes_1399_);
v_tests_1400_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(v_index_1395_, v_tests_1397_);
v_isSharedCheck_1433_ = !lean_is_exclusive(v_index_1395_);
if (v_isSharedCheck_1433_ == 0)
{
lean_object* v_unused_1434_; lean_object* v_unused_1435_; 
v_unused_1434_ = lean_ctor_get(v_index_1395_, 1);
lean_dec(v_unused_1434_);
v_unused_1435_ = lean_ctor_get(v_index_1395_, 0);
lean_dec(v_unused_1435_);
v___x_1402_ = v_index_1395_;
v_isShared_1403_ = v_isSharedCheck_1433_;
goto v_resetjp_1401_;
}
else
{
lean_dec(v_index_1395_);
v___x_1402_ = lean_box(0);
v_isShared_1403_ = v_isSharedCheck_1433_;
goto v_resetjp_1401_;
}
v_resetjp_1401_:
{
lean_object* v_i_1404_; lean_object* v___x_1405_; size_t v_sz_1406_; size_t v___x_1407_; lean_object* v___x_1408_; lean_object* v_fst_1409_; lean_object* v_snd_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; 
v_i_1404_ = lean_unsigned_to_nat(0u);
v___x_1405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1405_, 0, v_nodes_1399_);
lean_ctor_set(v___x_1405_, 1, v_i_1404_);
v_sz_1406_ = lean_array_size(v_tests_1400_);
v___x_1407_ = ((size_t)0ULL);
v___x_1408_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(v_tests_1400_, v_sz_1406_, v___x_1407_, v___x_1405_);
lean_dec_ref(v_tests_1400_);
v_fst_1409_ = lean_ctor_get(v___x_1408_, 0);
lean_inc(v_fst_1409_);
v_snd_1410_ = lean_ctor_get(v___x_1408_, 1);
lean_inc(v_snd_1410_);
lean_dec_ref(v___x_1408_);
v___x_1411_ = lean_array_get_size(v_fst_1409_);
v___x_1412_ = lean_nat_dec_lt(v_snd_1410_, v___x_1411_);
if (v___x_1412_ == 0)
{
lean_object* v___x_1414_; 
lean_dec(v_snd_1410_);
lean_dec(v_fvarId_1396_);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 1, v_fst_1409_);
v___x_1414_ = v___x_1402_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_varPos_1398_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v_fst_1409_);
v___x_1414_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
return v___x_1414_;
}
}
else
{
lean_object* v_v_1416_; lean_object* v_hyps_1417_; lean_object* v_children_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1432_; 
v_v_1416_ = lean_array_fget(v_fst_1409_, v_snd_1410_);
v_hyps_1417_ = lean_ctor_get(v_v_1416_, 0);
v_children_1418_ = lean_ctor_get(v_v_1416_, 1);
v_isSharedCheck_1432_ = !lean_is_exclusive(v_v_1416_);
if (v_isSharedCheck_1432_ == 0)
{
v___x_1420_ = v_v_1416_;
v_isShared_1421_ = v_isSharedCheck_1432_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_children_1418_);
lean_inc(v_hyps_1417_);
lean_dec(v_v_1416_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1432_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
lean_object* v___x_1422_; lean_object* v_xs_x27_1423_; lean_object* v___x_1424_; lean_object* v___x_1426_; 
v___x_1422_ = lean_box(0);
v_xs_x27_1423_ = lean_array_fset(v_fst_1409_, v_snd_1410_, v___x_1422_);
v___x_1424_ = lean_array_push(v_hyps_1417_, v_fvarId_1396_);
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 0, v___x_1424_);
v___x_1426_ = v___x_1420_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v___x_1424_);
lean_ctor_set(v_reuseFailAlloc_1431_, 1, v_children_1418_);
v___x_1426_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1425_;
}
v_reusejp_1425_:
{
lean_object* v___x_1427_; lean_object* v___x_1429_; 
v___x_1427_ = lean_array_fset(v_xs_x27_1423_, v_snd_1410_, v___x_1426_);
lean_dec(v_snd_1410_);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 1, v___x_1427_);
v___x_1429_ = v___x_1402_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1430_; 
v_reuseFailAlloc_1430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1430_, 0, v_varPos_1398_);
lean_ctor_set(v_reuseFailAlloc_1430_, 1, v___x_1427_);
v___x_1429_ = v_reuseFailAlloc_1430_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
return v___x_1429_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0(lean_object* v_00_u03b2_1436_, lean_object* v_m_1437_, lean_object* v_a_1438_){
_start:
{
lean_object* v___x_1439_; 
v___x_1439_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_m_1437_, v_a_1438_);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___boxed(lean_object* v_00_u03b2_1440_, lean_object* v_m_1441_, lean_object* v_a_1442_){
_start:
{
lean_object* v_res_1443_; 
v_res_1443_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0(v_00_u03b2_1440_, v_m_1441_, v_a_1442_);
lean_dec_ref(v_a_1442_);
lean_dec_ref(v_m_1441_);
return v_res_1443_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1(lean_object* v_00_u03b2_1444_, lean_object* v_m_1445_, lean_object* v_a_1446_, lean_object* v_b_1447_){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(v_m_1445_, v_a_1446_, v_b_1447_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0(lean_object* v_00_u03b2_1449_, lean_object* v_a_1450_, lean_object* v_x_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1450_, v_x_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1453_, lean_object* v_a_1454_, lean_object* v_x_1455_){
_start:
{
lean_object* v_res_1456_; 
v_res_1456_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0(v_00_u03b2_1453_, v_a_1454_, v_x_1455_);
lean_dec(v_x_1455_);
lean_dec_ref(v_a_1454_);
return v_res_1456_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2(lean_object* v_00_u03b2_1457_, lean_object* v_a_1458_, lean_object* v_x_1459_){
_start:
{
uint8_t v___x_1460_; 
v___x_1460_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1458_, v_x_1459_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1461_, lean_object* v_a_1462_, lean_object* v_x_1463_){
_start:
{
uint8_t v_res_1464_; lean_object* v_r_1465_; 
v_res_1464_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2(v_00_u03b2_1461_, v_a_1462_, v_x_1463_);
lean_dec(v_x_1463_);
lean_dec_ref(v_a_1462_);
v_r_1465_ = lean_box(v_res_1464_);
return v_r_1465_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3(lean_object* v_00_u03b2_1466_, lean_object* v_data_1467_){
_start:
{
lean_object* v___x_1468_; 
v___x_1468_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(v_data_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4(lean_object* v_00_u03b2_1469_, lean_object* v_a_1470_, lean_object* v_b_1471_, lean_object* v_x_1472_){
_start:
{
lean_object* v___x_1473_; 
v___x_1473_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1470_, v_b_1471_, v_x_1472_);
return v___x_1473_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_1474_, lean_object* v_i_1475_, lean_object* v_source_1476_, lean_object* v_target_1477_){
_start:
{
lean_object* v___x_1478_; 
v___x_1478_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(v_i_1475_, v_source_1476_, v_target_1477_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_1479_, lean_object* v_x_1480_, lean_object* v_x_1481_){
_start:
{
lean_object* v___x_1482_; 
v___x_1482_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(v_x_1480_, v_x_1481_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(lean_object* v_e_1483_, lean_object* v___y_1484_){
_start:
{
uint8_t v___x_1486_; 
v___x_1486_ = l_Lean_Expr_hasMVar(v_e_1483_);
if (v___x_1486_ == 0)
{
lean_object* v___x_1487_; 
v___x_1487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1487_, 0, v_e_1483_);
return v___x_1487_;
}
else
{
lean_object* v___x_1488_; lean_object* v_mctx_1489_; lean_object* v___x_1490_; lean_object* v_fst_1491_; lean_object* v_snd_1492_; lean_object* v___x_1493_; lean_object* v_cache_1494_; lean_object* v_zetaDeltaFVarIds_1495_; lean_object* v_postponed_1496_; lean_object* v_diag_1497_; lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1506_; 
v___x_1488_ = lean_st_ref_get(v___y_1484_);
v_mctx_1489_ = lean_ctor_get(v___x_1488_, 0);
lean_inc_ref(v_mctx_1489_);
lean_dec(v___x_1488_);
v___x_1490_ = l_Lean_instantiateMVarsCore(v_mctx_1489_, v_e_1483_);
v_fst_1491_ = lean_ctor_get(v___x_1490_, 0);
lean_inc(v_fst_1491_);
v_snd_1492_ = lean_ctor_get(v___x_1490_, 1);
lean_inc(v_snd_1492_);
lean_dec_ref(v___x_1490_);
v___x_1493_ = lean_st_ref_take(v___y_1484_);
v_cache_1494_ = lean_ctor_get(v___x_1493_, 1);
v_zetaDeltaFVarIds_1495_ = lean_ctor_get(v___x_1493_, 2);
v_postponed_1496_ = lean_ctor_get(v___x_1493_, 3);
v_diag_1497_ = lean_ctor_get(v___x_1493_, 4);
v_isSharedCheck_1506_ = !lean_is_exclusive(v___x_1493_);
if (v_isSharedCheck_1506_ == 0)
{
lean_object* v_unused_1507_; 
v_unused_1507_ = lean_ctor_get(v___x_1493_, 0);
lean_dec(v_unused_1507_);
v___x_1499_ = v___x_1493_;
v_isShared_1500_ = v_isSharedCheck_1506_;
goto v_resetjp_1498_;
}
else
{
lean_inc(v_diag_1497_);
lean_inc(v_postponed_1496_);
lean_inc(v_zetaDeltaFVarIds_1495_);
lean_inc(v_cache_1494_);
lean_dec(v___x_1493_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1506_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
lean_object* v___x_1502_; 
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 0, v_snd_1492_);
v___x_1502_ = v___x_1499_;
goto v_reusejp_1501_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_snd_1492_);
lean_ctor_set(v_reuseFailAlloc_1505_, 1, v_cache_1494_);
lean_ctor_set(v_reuseFailAlloc_1505_, 2, v_zetaDeltaFVarIds_1495_);
lean_ctor_set(v_reuseFailAlloc_1505_, 3, v_postponed_1496_);
lean_ctor_set(v_reuseFailAlloc_1505_, 4, v_diag_1497_);
v___x_1502_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1501_;
}
v_reusejp_1501_:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; 
v___x_1503_ = lean_st_ref_put(v___y_1484_, v___x_1502_);
v___x_1504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1504_, 0, v_fst_1491_);
return v___x_1504_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg___boxed(lean_object* v_e_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v_res_1511_; 
v_res_1511_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v_e_1508_, v___y_1509_);
lean_dec(v___y_1509_);
return v_res_1511_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0(lean_object* v_e_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_){
_start:
{
lean_object* v___x_1518_; 
v___x_1518_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v_e_1512_, v___y_1514_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___boxed(lean_object* v_e_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_){
_start:
{
lean_object* v_res_1525_; 
v_res_1525_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0(v_e_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
lean_dec(v___y_1523_);
lean_dec_ref(v___y_1522_);
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(lean_object* v_as_1526_, size_t v_sz_1527_, size_t v_i_1528_, lean_object* v_b_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_){
_start:
{
uint8_t v___x_1535_; 
v___x_1535_ = lean_usize_dec_lt(v_i_1528_, v_sz_1527_);
if (v___x_1535_ == 0)
{
lean_object* v___x_1536_; 
v___x_1536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1536_, 0, v_b_1529_);
return v___x_1536_;
}
else
{
lean_object* v_snd_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1581_; 
v_snd_1537_ = lean_ctor_get(v_b_1529_, 1);
v_isSharedCheck_1581_ = !lean_is_exclusive(v_b_1529_);
if (v_isSharedCheck_1581_ == 0)
{
lean_object* v_unused_1582_; 
v_unused_1582_ = lean_ctor_get(v_b_1529_, 0);
lean_dec(v_unused_1582_);
v___x_1539_ = v_b_1529_;
v_isShared_1540_ = v_isSharedCheck_1581_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_snd_1537_);
lean_dec(v_b_1529_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1581_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v___x_1541_; lean_object* v_a_1543_; lean_object* v_a_1550_; 
v___x_1541_ = lean_box(0);
v_a_1550_ = lean_array_uget_borrowed(v_as_1526_, v_i_1528_);
if (!lean_is_scalar(v_a_1550_))
{
lean_object* v_val_1551_; uint8_t v___x_1552_; 
v_val_1551_ = lean_ctor_get(v_a_1550_, 0);
v___x_1552_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1551_);
if (v___x_1552_ == 0)
{
lean_object* v___x_1553_; lean_object* v___x_1554_; 
v___x_1553_ = l_Lean_LocalDecl_type(v_val_1551_);
v___x_1554_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1553_, v___y_1531_);
if (lean_ptr_tag(v___x_1554_) == 0)
{
lean_object* v_a_1555_; uint8_t v___x_1556_; 
v_a_1555_ = lean_ctor_get(v___x_1554_, 0);
lean_inc(v_a_1555_);
lean_dec_ref_known(v___x_1554_, 1);
v___x_1556_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1555_);
if (v___x_1556_ == 0)
{
lean_dec(v_a_1555_);
v_a_1543_ = v_snd_1537_;
goto v___jp_1542_;
}
else
{
lean_object* v_varPos_1557_; lean_object* v___x_1558_; 
v_varPos_1557_ = lean_ctor_get(v_snd_1537_, 0);
v___x_1558_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1557_, v_a_1555_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_);
lean_dec(v_a_1555_);
if (lean_ptr_tag(v___x_1558_) == 0)
{
lean_object* v_a_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; uint8_t v___x_1562_; 
v_a_1559_ = lean_ctor_get(v___x_1558_, 0);
lean_inc(v_a_1559_);
lean_dec_ref_known(v___x_1558_, 1);
v___x_1560_ = lean_array_get_size(v_a_1559_);
v___x_1561_ = lean_unsigned_to_nat(0u);
v___x_1562_ = lean_nat_dec_eq(v___x_1560_, v___x_1561_);
if (v___x_1562_ == 0)
{
lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1563_ = l_Lean_LocalDecl_fvarId(v_val_1551_);
v___x_1564_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1537_, v___x_1563_, v_a_1559_);
v_a_1543_ = v___x_1564_;
goto v___jp_1542_;
}
else
{
lean_dec(v_a_1559_);
v_a_1543_ = v_snd_1537_;
goto v___jp_1542_;
}
}
else
{
lean_object* v_a_1565_; lean_object* v___x_1567_; uint8_t v_isShared_1568_; uint8_t v_isSharedCheck_1572_; 
lean_del_object(v___x_1539_);
lean_dec(v_snd_1537_);
v_a_1565_ = lean_ctor_get(v___x_1558_, 0);
v_isSharedCheck_1572_ = !lean_is_exclusive(v___x_1558_);
if (v_isSharedCheck_1572_ == 0)
{
v___x_1567_ = v___x_1558_;
v_isShared_1568_ = v_isSharedCheck_1572_;
goto v_resetjp_1566_;
}
else
{
lean_inc(v_a_1565_);
lean_dec(v___x_1558_);
v___x_1567_ = lean_box(0);
v_isShared_1568_ = v_isSharedCheck_1572_;
goto v_resetjp_1566_;
}
v_resetjp_1566_:
{
lean_object* v___x_1570_; 
if (v_isShared_1568_ == 0)
{
v___x_1570_ = v___x_1567_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1571_; 
v_reuseFailAlloc_1571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1571_, 0, v_a_1565_);
v___x_1570_ = v_reuseFailAlloc_1571_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
return v___x_1570_;
}
}
}
}
}
else
{
lean_object* v_a_1573_; lean_object* v___x_1575_; uint8_t v_isShared_1576_; uint8_t v_isSharedCheck_1580_; 
lean_del_object(v___x_1539_);
lean_dec(v_snd_1537_);
v_a_1573_ = lean_ctor_get(v___x_1554_, 0);
v_isSharedCheck_1580_ = !lean_is_exclusive(v___x_1554_);
if (v_isSharedCheck_1580_ == 0)
{
v___x_1575_ = v___x_1554_;
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
else
{
lean_inc(v_a_1573_);
lean_dec(v___x_1554_);
v___x_1575_ = lean_box(0);
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
v_resetjp_1574_:
{
lean_object* v___x_1578_; 
if (v_isShared_1576_ == 0)
{
v___x_1578_ = v___x_1575_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v_a_1573_);
v___x_1578_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
return v___x_1578_;
}
}
}
}
else
{
v_a_1543_ = v_snd_1537_;
goto v___jp_1542_;
}
}
else
{
v_a_1543_ = v_snd_1537_;
goto v___jp_1542_;
}
v___jp_1542_:
{
lean_object* v___x_1545_; 
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 1, v_a_1543_);
lean_ctor_set(v___x_1539_, 0, v___x_1541_);
v___x_1545_ = v___x_1539_;
goto v_reusejp_1544_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1541_);
lean_ctor_set(v_reuseFailAlloc_1549_, 1, v_a_1543_);
v___x_1545_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1544_;
}
v_reusejp_1544_:
{
size_t v___x_1546_; size_t v___x_1547_; 
v___x_1546_ = ((size_t)1ULL);
v___x_1547_ = lean_usize_add(v_i_1528_, v___x_1546_);
v_i_1528_ = v___x_1547_;
v_b_1529_ = v___x_1545_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4___boxed(lean_object* v_as_1583_, lean_object* v_sz_1584_, lean_object* v_i_1585_, lean_object* v_b_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
size_t v_sz_boxed_1592_; size_t v_i_boxed_1593_; lean_object* v_res_1594_; 
v_sz_boxed_1592_ = lean_unbox_usize(v_sz_1584_);
lean_dec(v_sz_1584_);
v_i_boxed_1593_ = lean_unbox_usize(v_i_1585_);
lean_dec(v_i_1585_);
v_res_1594_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(v_as_1583_, v_sz_boxed_1592_, v_i_boxed_1593_, v_b_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_);
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec_ref(v_as_1583_);
return v_res_1594_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(lean_object* v_as_1595_, size_t v_sz_1596_, size_t v_i_1597_, lean_object* v_b_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_){
_start:
{
uint8_t v___x_1604_; 
v___x_1604_ = lean_usize_dec_lt(v_i_1597_, v_sz_1596_);
if (v___x_1604_ == 0)
{
lean_object* v___x_1605_; 
v___x_1605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1605_, 0, v_b_1598_);
return v___x_1605_;
}
else
{
lean_object* v_snd_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1650_; 
v_snd_1606_ = lean_ctor_get(v_b_1598_, 1);
v_isSharedCheck_1650_ = !lean_is_exclusive(v_b_1598_);
if (v_isSharedCheck_1650_ == 0)
{
lean_object* v_unused_1651_; 
v_unused_1651_ = lean_ctor_get(v_b_1598_, 0);
lean_dec(v_unused_1651_);
v___x_1608_ = v_b_1598_;
v_isShared_1609_ = v_isSharedCheck_1650_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_snd_1606_);
lean_dec(v_b_1598_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1650_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1610_; lean_object* v_a_1612_; lean_object* v_a_1619_; 
v___x_1610_ = lean_box(0);
v_a_1619_ = lean_array_uget_borrowed(v_as_1595_, v_i_1597_);
if (!lean_is_scalar(v_a_1619_))
{
lean_object* v_val_1620_; uint8_t v___x_1621_; 
v_val_1620_ = lean_ctor_get(v_a_1619_, 0);
v___x_1621_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1620_);
if (v___x_1621_ == 0)
{
lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1622_ = l_Lean_LocalDecl_type(v_val_1620_);
v___x_1623_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1622_, v___y_1600_);
if (lean_ptr_tag(v___x_1623_) == 0)
{
lean_object* v_a_1624_; uint8_t v___x_1625_; 
v_a_1624_ = lean_ctor_get(v___x_1623_, 0);
lean_inc(v_a_1624_);
lean_dec_ref_known(v___x_1623_, 1);
v___x_1625_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1624_);
if (v___x_1625_ == 0)
{
lean_dec(v_a_1624_);
v_a_1612_ = v_snd_1606_;
goto v___jp_1611_;
}
else
{
lean_object* v_varPos_1626_; lean_object* v___x_1627_; 
v_varPos_1626_ = lean_ctor_get(v_snd_1606_, 0);
v___x_1627_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1626_, v_a_1624_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_);
lean_dec(v_a_1624_);
if (lean_ptr_tag(v___x_1627_) == 0)
{
lean_object* v_a_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; uint8_t v___x_1631_; 
v_a_1628_ = lean_ctor_get(v___x_1627_, 0);
lean_inc(v_a_1628_);
lean_dec_ref_known(v___x_1627_, 1);
v___x_1629_ = lean_array_get_size(v_a_1628_);
v___x_1630_ = lean_unsigned_to_nat(0u);
v___x_1631_ = lean_nat_dec_eq(v___x_1629_, v___x_1630_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1632_; lean_object* v___x_1633_; 
v___x_1632_ = l_Lean_LocalDecl_fvarId(v_val_1620_);
v___x_1633_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1606_, v___x_1632_, v_a_1628_);
v_a_1612_ = v___x_1633_;
goto v___jp_1611_;
}
else
{
lean_dec(v_a_1628_);
v_a_1612_ = v_snd_1606_;
goto v___jp_1611_;
}
}
else
{
lean_object* v_a_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1641_; 
lean_del_object(v___x_1608_);
lean_dec(v_snd_1606_);
v_a_1634_ = lean_ctor_get(v___x_1627_, 0);
v_isSharedCheck_1641_ = !lean_is_exclusive(v___x_1627_);
if (v_isSharedCheck_1641_ == 0)
{
v___x_1636_ = v___x_1627_;
v_isShared_1637_ = v_isSharedCheck_1641_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_a_1634_);
lean_dec(v___x_1627_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1641_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v___x_1639_; 
if (v_isShared_1637_ == 0)
{
v___x_1639_ = v___x_1636_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v_a_1634_);
v___x_1639_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
return v___x_1639_;
}
}
}
}
}
else
{
lean_object* v_a_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1649_; 
lean_del_object(v___x_1608_);
lean_dec(v_snd_1606_);
v_a_1642_ = lean_ctor_get(v___x_1623_, 0);
v_isSharedCheck_1649_ = !lean_is_exclusive(v___x_1623_);
if (v_isSharedCheck_1649_ == 0)
{
v___x_1644_ = v___x_1623_;
v_isShared_1645_ = v_isSharedCheck_1649_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_a_1642_);
lean_dec(v___x_1623_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1649_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v___x_1647_; 
if (v_isShared_1645_ == 0)
{
v___x_1647_ = v___x_1644_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v_a_1642_);
v___x_1647_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
return v___x_1647_;
}
}
}
}
else
{
v_a_1612_ = v_snd_1606_;
goto v___jp_1611_;
}
}
else
{
v_a_1612_ = v_snd_1606_;
goto v___jp_1611_;
}
v___jp_1611_:
{
lean_object* v___x_1614_; 
if (v_isShared_1609_ == 0)
{
lean_ctor_set(v___x_1608_, 1, v_a_1612_);
lean_ctor_set(v___x_1608_, 0, v___x_1610_);
v___x_1614_ = v___x_1608_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v___x_1610_);
lean_ctor_set(v_reuseFailAlloc_1618_, 1, v_a_1612_);
v___x_1614_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
size_t v___x_1615_; size_t v___x_1616_; lean_object* v___x_1617_; 
v___x_1615_ = ((size_t)1ULL);
v___x_1616_ = lean_usize_add(v_i_1597_, v___x_1615_);
v___x_1617_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(v_as_1595_, v_sz_1596_, v___x_1616_, v___x_1614_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_);
return v___x_1617_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3___boxed(lean_object* v_as_1652_, lean_object* v_sz_1653_, lean_object* v_i_1654_, lean_object* v_b_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_){
_start:
{
size_t v_sz_boxed_1661_; size_t v_i_boxed_1662_; lean_object* v_res_1663_; 
v_sz_boxed_1661_ = lean_unbox_usize(v_sz_1653_);
lean_dec(v_sz_1653_);
v_i_boxed_1662_ = lean_unbox_usize(v_i_1654_);
lean_dec(v_i_1654_);
v_res_1663_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(v_as_1652_, v_sz_boxed_1661_, v_i_boxed_1662_, v_b_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_);
lean_dec(v___y_1659_);
lean_dec_ref(v___y_1658_);
lean_dec(v___y_1657_);
lean_dec_ref(v___y_1656_);
lean_dec_ref(v_as_1652_);
return v_res_1663_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(lean_object* v_init_1664_, lean_object* v_n_1665_, lean_object* v_b_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_){
_start:
{
if (lean_ptr_tag(v_n_1665_) == 0)
{
lean_object* v_cs_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; size_t v_sz_1675_; size_t v___x_1676_; lean_object* v___x_1677_; 
v_cs_1672_ = lean_ctor_get(v_n_1665_, 0);
v___x_1673_ = lean_box(0);
v___x_1674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1674_, 0, v___x_1673_);
lean_ctor_set(v___x_1674_, 1, v_b_1666_);
v_sz_1675_ = lean_array_size(v_cs_1672_);
v___x_1676_ = ((size_t)0ULL);
v___x_1677_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(v_init_1664_, v_cs_1672_, v_sz_1675_, v___x_1676_, v___x_1674_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_);
if (lean_ptr_tag(v___x_1677_) == 0)
{
lean_object* v_a_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1692_; 
v_a_1678_ = lean_ctor_get(v___x_1677_, 0);
v_isSharedCheck_1692_ = !lean_is_exclusive(v___x_1677_);
if (v_isSharedCheck_1692_ == 0)
{
v___x_1680_ = v___x_1677_;
v_isShared_1681_ = v_isSharedCheck_1692_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_a_1678_);
lean_dec(v___x_1677_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1692_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v_fst_1682_; 
v_fst_1682_ = lean_ctor_get(v_a_1678_, 0);
if (!lean_is_scalar(v_fst_1682_))
{
lean_object* v_val_1688_; lean_object* v___x_1690_; 
lean_inc_ref(v_fst_1682_);
lean_dec(v_a_1678_);
v_val_1688_ = lean_ctor_get(v_fst_1682_, 0);
lean_inc(v_val_1688_);
lean_dec_ref_known(v_fst_1682_, 1);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 0, v_val_1688_);
v___x_1690_ = v___x_1680_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v_val_1688_);
v___x_1690_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
return v___x_1690_;
}
}
else
{
lean_object* v_snd_1683_; lean_object* v___x_1684_; lean_object* v___x_1686_; 
v_snd_1683_ = lean_ctor_get(v_a_1678_, 1);
lean_inc(v_snd_1683_);
lean_dec(v_a_1678_);
v___x_1684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1684_, 0, v_snd_1683_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 0, v___x_1684_);
v___x_1686_ = v___x_1680_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1687_, 0, v___x_1684_);
v___x_1686_ = v_reuseFailAlloc_1687_;
goto v_reusejp_1685_;
}
v_reusejp_1685_:
{
return v___x_1686_;
}
}
}
}
else
{
lean_object* v_a_1693_; lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1700_; 
v_a_1693_ = lean_ctor_get(v___x_1677_, 0);
v_isSharedCheck_1700_ = !lean_is_exclusive(v___x_1677_);
if (v_isSharedCheck_1700_ == 0)
{
v___x_1695_ = v___x_1677_;
v_isShared_1696_ = v_isSharedCheck_1700_;
goto v_resetjp_1694_;
}
else
{
lean_inc(v_a_1693_);
lean_dec(v___x_1677_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1700_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
lean_object* v___x_1698_; 
if (v_isShared_1696_ == 0)
{
v___x_1698_ = v___x_1695_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1699_; 
v_reuseFailAlloc_1699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1699_, 0, v_a_1693_);
v___x_1698_ = v_reuseFailAlloc_1699_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
return v___x_1698_;
}
}
}
}
else
{
lean_object* v_vs_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; size_t v_sz_1704_; size_t v___x_1705_; lean_object* v___x_1706_; 
v_vs_1701_ = lean_ctor_get(v_n_1665_, 0);
v___x_1702_ = lean_box(0);
v___x_1703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1702_);
lean_ctor_set(v___x_1703_, 1, v_b_1666_);
v_sz_1704_ = lean_array_size(v_vs_1701_);
v___x_1705_ = ((size_t)0ULL);
v___x_1706_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(v_vs_1701_, v_sz_1704_, v___x_1705_, v___x_1703_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_);
if (lean_ptr_tag(v___x_1706_) == 0)
{
lean_object* v_a_1707_; lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1721_; 
v_a_1707_ = lean_ctor_get(v___x_1706_, 0);
v_isSharedCheck_1721_ = !lean_is_exclusive(v___x_1706_);
if (v_isSharedCheck_1721_ == 0)
{
v___x_1709_ = v___x_1706_;
v_isShared_1710_ = v_isSharedCheck_1721_;
goto v_resetjp_1708_;
}
else
{
lean_inc(v_a_1707_);
lean_dec(v___x_1706_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1721_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v_fst_1711_; 
v_fst_1711_ = lean_ctor_get(v_a_1707_, 0);
if (!lean_is_scalar(v_fst_1711_))
{
lean_object* v_val_1717_; lean_object* v___x_1719_; 
lean_inc_ref(v_fst_1711_);
lean_dec(v_a_1707_);
v_val_1717_ = lean_ctor_get(v_fst_1711_, 0);
lean_inc(v_val_1717_);
lean_dec_ref_known(v_fst_1711_, 1);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 0, v_val_1717_);
v___x_1719_ = v___x_1709_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v_val_1717_);
v___x_1719_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
return v___x_1719_;
}
}
else
{
lean_object* v_snd_1712_; lean_object* v___x_1713_; lean_object* v___x_1715_; 
v_snd_1712_ = lean_ctor_get(v_a_1707_, 1);
lean_inc(v_snd_1712_);
lean_dec(v_a_1707_);
v___x_1713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1713_, 0, v_snd_1712_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 0, v___x_1713_);
v___x_1715_ = v___x_1709_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1716_; 
v_reuseFailAlloc_1716_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1716_, 0, v___x_1713_);
v___x_1715_ = v_reuseFailAlloc_1716_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
return v___x_1715_;
}
}
}
}
else
{
lean_object* v_a_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1729_; 
v_a_1722_ = lean_ctor_get(v___x_1706_, 0);
v_isSharedCheck_1729_ = !lean_is_exclusive(v___x_1706_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1724_ = v___x_1706_;
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_a_1722_);
lean_dec(v___x_1706_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___x_1727_; 
if (v_isShared_1725_ == 0)
{
v___x_1727_ = v___x_1724_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v_a_1722_);
v___x_1727_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
return v___x_1727_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(lean_object* v_init_1730_, lean_object* v_as_1731_, size_t v_sz_1732_, size_t v_i_1733_, lean_object* v_b_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_){
_start:
{
uint8_t v___x_1740_; 
v___x_1740_ = lean_usize_dec_lt(v_i_1733_, v_sz_1732_);
if (v___x_1740_ == 0)
{
lean_object* v___x_1741_; 
v___x_1741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1741_, 0, v_b_1734_);
return v___x_1741_;
}
else
{
lean_object* v_snd_1742_; lean_object* v___x_1744_; uint8_t v_isShared_1745_; uint8_t v_isSharedCheck_1776_; 
v_snd_1742_ = lean_ctor_get(v_b_1734_, 1);
v_isSharedCheck_1776_ = !lean_is_exclusive(v_b_1734_);
if (v_isSharedCheck_1776_ == 0)
{
lean_object* v_unused_1777_; 
v_unused_1777_ = lean_ctor_get(v_b_1734_, 0);
lean_dec(v_unused_1777_);
v___x_1744_ = v_b_1734_;
v_isShared_1745_ = v_isSharedCheck_1776_;
goto v_resetjp_1743_;
}
else
{
lean_inc(v_snd_1742_);
lean_dec(v_b_1734_);
v___x_1744_ = lean_box(0);
v_isShared_1745_ = v_isSharedCheck_1776_;
goto v_resetjp_1743_;
}
v_resetjp_1743_:
{
lean_object* v___x_1746_; lean_object* v_a_1747_; lean_object* v___x_1748_; 
v___x_1746_ = lean_box(0);
v_a_1747_ = lean_array_uget_borrowed(v_as_1731_, v_i_1733_);
lean_inc(v_snd_1742_);
v___x_1748_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1730_, v_a_1747_, v_snd_1742_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_);
if (lean_ptr_tag(v___x_1748_) == 0)
{
lean_object* v_a_1749_; lean_object* v___x_1751_; uint8_t v_isShared_1752_; uint8_t v_isSharedCheck_1767_; 
v_a_1749_ = lean_ctor_get(v___x_1748_, 0);
v_isSharedCheck_1767_ = !lean_is_exclusive(v___x_1748_);
if (v_isSharedCheck_1767_ == 0)
{
v___x_1751_ = v___x_1748_;
v_isShared_1752_ = v_isSharedCheck_1767_;
goto v_resetjp_1750_;
}
else
{
lean_inc(v_a_1749_);
lean_dec(v___x_1748_);
v___x_1751_ = lean_box(0);
v_isShared_1752_ = v_isSharedCheck_1767_;
goto v_resetjp_1750_;
}
v_resetjp_1750_:
{
if (lean_obj_tag(v_a_1749_) == 0)
{
lean_object* v___x_1753_; lean_object* v___x_1755_; 
v___x_1753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1753_, 0, v_a_1749_);
if (v_isShared_1745_ == 0)
{
lean_ctor_set(v___x_1744_, 0, v___x_1753_);
v___x_1755_ = v___x_1744_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1759_; 
v_reuseFailAlloc_1759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1759_, 0, v___x_1753_);
lean_ctor_set(v_reuseFailAlloc_1759_, 1, v_snd_1742_);
v___x_1755_ = v_reuseFailAlloc_1759_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
lean_object* v___x_1757_; 
if (v_isShared_1752_ == 0)
{
lean_ctor_set(v___x_1751_, 0, v___x_1755_);
v___x_1757_ = v___x_1751_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v___x_1755_);
v___x_1757_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
return v___x_1757_;
}
}
}
else
{
lean_object* v_a_1760_; lean_object* v___x_1762_; 
lean_del_object(v___x_1751_);
lean_dec(v_snd_1742_);
v_a_1760_ = lean_ctor_get(v_a_1749_, 0);
lean_inc(v_a_1760_);
lean_dec_ref_known(v_a_1749_, 1);
if (v_isShared_1745_ == 0)
{
lean_ctor_set(v___x_1744_, 1, v_a_1760_);
lean_ctor_set(v___x_1744_, 0, v___x_1746_);
v___x_1762_ = v___x_1744_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1766_; 
v_reuseFailAlloc_1766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1766_, 0, v___x_1746_);
lean_ctor_set(v_reuseFailAlloc_1766_, 1, v_a_1760_);
v___x_1762_ = v_reuseFailAlloc_1766_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
size_t v___x_1763_; size_t v___x_1764_; 
v___x_1763_ = ((size_t)1ULL);
v___x_1764_ = lean_usize_add(v_i_1733_, v___x_1763_);
v_i_1733_ = v___x_1764_;
v_b_1734_ = v___x_1762_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1775_; 
lean_del_object(v___x_1744_);
lean_dec(v_snd_1742_);
v_a_1768_ = lean_ctor_get(v___x_1748_, 0);
v_isSharedCheck_1775_ = !lean_is_exclusive(v___x_1748_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1770_ = v___x_1748_;
v_isShared_1771_ = v_isSharedCheck_1775_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_a_1768_);
lean_dec(v___x_1748_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1775_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
lean_object* v___x_1773_; 
if (v_isShared_1771_ == 0)
{
v___x_1773_ = v___x_1770_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1774_; 
v_reuseFailAlloc_1774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1774_, 0, v_a_1768_);
v___x_1773_ = v_reuseFailAlloc_1774_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
return v___x_1773_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2___boxed(lean_object* v_init_1778_, lean_object* v_as_1779_, lean_object* v_sz_1780_, lean_object* v_i_1781_, lean_object* v_b_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_){
_start:
{
size_t v_sz_boxed_1788_; size_t v_i_boxed_1789_; lean_object* v_res_1790_; 
v_sz_boxed_1788_ = lean_unbox_usize(v_sz_1780_);
lean_dec(v_sz_1780_);
v_i_boxed_1789_ = lean_unbox_usize(v_i_1781_);
lean_dec(v_i_1781_);
v_res_1790_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(v_init_1778_, v_as_1779_, v_sz_boxed_1788_, v_i_boxed_1789_, v_b_1782_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_);
lean_dec(v___y_1786_);
lean_dec_ref(v___y_1785_);
lean_dec(v___y_1784_);
lean_dec_ref(v___y_1783_);
lean_dec_ref(v_as_1779_);
lean_dec_ref(v_init_1778_);
return v_res_1790_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1___boxed(lean_object* v_init_1791_, lean_object* v_n_1792_, lean_object* v_b_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_){
_start:
{
lean_object* v_res_1799_; 
v_res_1799_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1791_, v_n_1792_, v_b_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_);
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
lean_dec(v___y_1795_);
lean_dec_ref(v___y_1794_);
lean_dec_ref(v_n_1792_);
lean_dec_ref(v_init_1791_);
return v_res_1799_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(lean_object* v_as_1800_, size_t v_sz_1801_, size_t v_i_1802_, lean_object* v_b_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_){
_start:
{
uint8_t v___x_1809_; 
v___x_1809_ = lean_usize_dec_lt(v_i_1802_, v_sz_1801_);
if (v___x_1809_ == 0)
{
lean_object* v___x_1810_; 
v___x_1810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1810_, 0, v_b_1803_);
return v___x_1810_;
}
else
{
lean_object* v_snd_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1855_; 
v_snd_1811_ = lean_ctor_get(v_b_1803_, 1);
v_isSharedCheck_1855_ = !lean_is_exclusive(v_b_1803_);
if (v_isSharedCheck_1855_ == 0)
{
lean_object* v_unused_1856_; 
v_unused_1856_ = lean_ctor_get(v_b_1803_, 0);
lean_dec(v_unused_1856_);
v___x_1813_ = v_b_1803_;
v_isShared_1814_ = v_isSharedCheck_1855_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_snd_1811_);
lean_dec(v_b_1803_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1855_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v___x_1815_; lean_object* v_a_1817_; lean_object* v_a_1824_; 
v___x_1815_ = lean_box(0);
v_a_1824_ = lean_array_uget_borrowed(v_as_1800_, v_i_1802_);
if (!lean_is_scalar(v_a_1824_))
{
lean_object* v_val_1825_; uint8_t v___x_1826_; 
v_val_1825_ = lean_ctor_get(v_a_1824_, 0);
v___x_1826_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1825_);
if (v___x_1826_ == 0)
{
lean_object* v___x_1827_; lean_object* v___x_1828_; 
v___x_1827_ = l_Lean_LocalDecl_type(v_val_1825_);
v___x_1828_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1827_, v___y_1805_);
if (lean_ptr_tag(v___x_1828_) == 0)
{
lean_object* v_a_1829_; uint8_t v___x_1830_; 
v_a_1829_ = lean_ctor_get(v___x_1828_, 0);
lean_inc(v_a_1829_);
lean_dec_ref_known(v___x_1828_, 1);
v___x_1830_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1829_);
if (v___x_1830_ == 0)
{
lean_dec(v_a_1829_);
v_a_1817_ = v_snd_1811_;
goto v___jp_1816_;
}
else
{
lean_object* v_varPos_1831_; lean_object* v___x_1832_; 
v_varPos_1831_ = lean_ctor_get(v_snd_1811_, 0);
v___x_1832_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1831_, v_a_1829_, v___y_1804_, v___y_1805_, v___y_1806_, v___y_1807_);
lean_dec(v_a_1829_);
if (lean_ptr_tag(v___x_1832_) == 0)
{
lean_object* v_a_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; uint8_t v___x_1836_; 
v_a_1833_ = lean_ctor_get(v___x_1832_, 0);
lean_inc(v_a_1833_);
lean_dec_ref_known(v___x_1832_, 1);
v___x_1834_ = lean_array_get_size(v_a_1833_);
v___x_1835_ = lean_unsigned_to_nat(0u);
v___x_1836_ = lean_nat_dec_eq(v___x_1834_, v___x_1835_);
if (v___x_1836_ == 0)
{
lean_object* v___x_1837_; lean_object* v___x_1838_; 
v___x_1837_ = l_Lean_LocalDecl_fvarId(v_val_1825_);
v___x_1838_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1811_, v___x_1837_, v_a_1833_);
v_a_1817_ = v___x_1838_;
goto v___jp_1816_;
}
else
{
lean_dec(v_a_1833_);
v_a_1817_ = v_snd_1811_;
goto v___jp_1816_;
}
}
else
{
lean_object* v_a_1839_; lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1846_; 
lean_del_object(v___x_1813_);
lean_dec(v_snd_1811_);
v_a_1839_ = lean_ctor_get(v___x_1832_, 0);
v_isSharedCheck_1846_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1846_ == 0)
{
v___x_1841_ = v___x_1832_;
v_isShared_1842_ = v_isSharedCheck_1846_;
goto v_resetjp_1840_;
}
else
{
lean_inc(v_a_1839_);
lean_dec(v___x_1832_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1846_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v___x_1844_; 
if (v_isShared_1842_ == 0)
{
v___x_1844_ = v___x_1841_;
goto v_reusejp_1843_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v_a_1839_);
v___x_1844_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1843_;
}
v_reusejp_1843_:
{
return v___x_1844_;
}
}
}
}
}
else
{
lean_object* v_a_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1854_; 
lean_del_object(v___x_1813_);
lean_dec(v_snd_1811_);
v_a_1847_ = lean_ctor_get(v___x_1828_, 0);
v_isSharedCheck_1854_ = !lean_is_exclusive(v___x_1828_);
if (v_isSharedCheck_1854_ == 0)
{
v___x_1849_ = v___x_1828_;
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_a_1847_);
lean_dec(v___x_1828_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1852_; 
if (v_isShared_1850_ == 0)
{
v___x_1852_ = v___x_1849_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_a_1847_);
v___x_1852_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
return v___x_1852_;
}
}
}
}
else
{
v_a_1817_ = v_snd_1811_;
goto v___jp_1816_;
}
}
else
{
v_a_1817_ = v_snd_1811_;
goto v___jp_1816_;
}
v___jp_1816_:
{
lean_object* v___x_1819_; 
if (v_isShared_1814_ == 0)
{
lean_ctor_set(v___x_1813_, 1, v_a_1817_);
lean_ctor_set(v___x_1813_, 0, v___x_1815_);
v___x_1819_ = v___x_1813_;
goto v_reusejp_1818_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v___x_1815_);
lean_ctor_set(v_reuseFailAlloc_1823_, 1, v_a_1817_);
v___x_1819_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1818_;
}
v_reusejp_1818_:
{
size_t v___x_1820_; size_t v___x_1821_; 
v___x_1820_ = ((size_t)1ULL);
v___x_1821_ = lean_usize_add(v_i_1802_, v___x_1820_);
v_i_1802_ = v___x_1821_;
v_b_1803_ = v___x_1819_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5___boxed(lean_object* v_as_1857_, lean_object* v_sz_1858_, lean_object* v_i_1859_, lean_object* v_b_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_){
_start:
{
size_t v_sz_boxed_1866_; size_t v_i_boxed_1867_; lean_object* v_res_1868_; 
v_sz_boxed_1866_ = lean_unbox_usize(v_sz_1858_);
lean_dec(v_sz_1858_);
v_i_boxed_1867_ = lean_unbox_usize(v_i_1859_);
lean_dec(v_i_1859_);
v_res_1868_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(v_as_1857_, v_sz_boxed_1866_, v_i_boxed_1867_, v_b_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_);
lean_dec(v___y_1864_);
lean_dec_ref(v___y_1863_);
lean_dec(v___y_1862_);
lean_dec_ref(v___y_1861_);
lean_dec_ref(v_as_1857_);
return v_res_1868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(lean_object* v_as_1869_, size_t v_sz_1870_, size_t v_i_1871_, lean_object* v_b_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_){
_start:
{
uint8_t v___x_1878_; 
v___x_1878_ = lean_usize_dec_lt(v_i_1871_, v_sz_1870_);
if (v___x_1878_ == 0)
{
lean_object* v___x_1879_; 
v___x_1879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1879_, 0, v_b_1872_);
return v___x_1879_;
}
else
{
lean_object* v_snd_1880_; lean_object* v___x_1882_; uint8_t v_isShared_1883_; uint8_t v_isSharedCheck_1924_; 
v_snd_1880_ = lean_ctor_get(v_b_1872_, 1);
v_isSharedCheck_1924_ = !lean_is_exclusive(v_b_1872_);
if (v_isSharedCheck_1924_ == 0)
{
lean_object* v_unused_1925_; 
v_unused_1925_ = lean_ctor_get(v_b_1872_, 0);
lean_dec(v_unused_1925_);
v___x_1882_ = v_b_1872_;
v_isShared_1883_ = v_isSharedCheck_1924_;
goto v_resetjp_1881_;
}
else
{
lean_inc(v_snd_1880_);
lean_dec(v_b_1872_);
v___x_1882_ = lean_box(0);
v_isShared_1883_ = v_isSharedCheck_1924_;
goto v_resetjp_1881_;
}
v_resetjp_1881_:
{
lean_object* v___x_1884_; lean_object* v_a_1886_; lean_object* v_a_1893_; 
v___x_1884_ = lean_box(0);
v_a_1893_ = lean_array_uget_borrowed(v_as_1869_, v_i_1871_);
if (!lean_is_scalar(v_a_1893_))
{
lean_object* v_val_1894_; uint8_t v___x_1895_; 
v_val_1894_ = lean_ctor_get(v_a_1893_, 0);
v___x_1895_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1894_);
if (v___x_1895_ == 0)
{
lean_object* v___x_1896_; lean_object* v___x_1897_; 
v___x_1896_ = l_Lean_LocalDecl_type(v_val_1894_);
v___x_1897_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1896_, v___y_1874_);
if (lean_ptr_tag(v___x_1897_) == 0)
{
lean_object* v_a_1898_; uint8_t v___x_1899_; 
v_a_1898_ = lean_ctor_get(v___x_1897_, 0);
lean_inc(v_a_1898_);
lean_dec_ref_known(v___x_1897_, 1);
v___x_1899_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1898_);
if (v___x_1899_ == 0)
{
lean_dec(v_a_1898_);
v_a_1886_ = v_snd_1880_;
goto v___jp_1885_;
}
else
{
lean_object* v_varPos_1900_; lean_object* v___x_1901_; 
v_varPos_1900_ = lean_ctor_get(v_snd_1880_, 0);
v___x_1901_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1900_, v_a_1898_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_);
lean_dec(v_a_1898_);
if (lean_ptr_tag(v___x_1901_) == 0)
{
lean_object* v_a_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; uint8_t v___x_1905_; 
v_a_1902_ = lean_ctor_get(v___x_1901_, 0);
lean_inc(v_a_1902_);
lean_dec_ref_known(v___x_1901_, 1);
v___x_1903_ = lean_array_get_size(v_a_1902_);
v___x_1904_ = lean_unsigned_to_nat(0u);
v___x_1905_ = lean_nat_dec_eq(v___x_1903_, v___x_1904_);
if (v___x_1905_ == 0)
{
lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1906_ = l_Lean_LocalDecl_fvarId(v_val_1894_);
v___x_1907_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1880_, v___x_1906_, v_a_1902_);
v_a_1886_ = v___x_1907_;
goto v___jp_1885_;
}
else
{
lean_dec(v_a_1902_);
v_a_1886_ = v_snd_1880_;
goto v___jp_1885_;
}
}
else
{
lean_object* v_a_1908_; lean_object* v___x_1910_; uint8_t v_isShared_1911_; uint8_t v_isSharedCheck_1915_; 
lean_del_object(v___x_1882_);
lean_dec(v_snd_1880_);
v_a_1908_ = lean_ctor_get(v___x_1901_, 0);
v_isSharedCheck_1915_ = !lean_is_exclusive(v___x_1901_);
if (v_isSharedCheck_1915_ == 0)
{
v___x_1910_ = v___x_1901_;
v_isShared_1911_ = v_isSharedCheck_1915_;
goto v_resetjp_1909_;
}
else
{
lean_inc(v_a_1908_);
lean_dec(v___x_1901_);
v___x_1910_ = lean_box(0);
v_isShared_1911_ = v_isSharedCheck_1915_;
goto v_resetjp_1909_;
}
v_resetjp_1909_:
{
lean_object* v___x_1913_; 
if (v_isShared_1911_ == 0)
{
v___x_1913_ = v___x_1910_;
goto v_reusejp_1912_;
}
else
{
lean_object* v_reuseFailAlloc_1914_; 
v_reuseFailAlloc_1914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1914_, 0, v_a_1908_);
v___x_1913_ = v_reuseFailAlloc_1914_;
goto v_reusejp_1912_;
}
v_reusejp_1912_:
{
return v___x_1913_;
}
}
}
}
}
else
{
lean_object* v_a_1916_; lean_object* v___x_1918_; uint8_t v_isShared_1919_; uint8_t v_isSharedCheck_1923_; 
lean_del_object(v___x_1882_);
lean_dec(v_snd_1880_);
v_a_1916_ = lean_ctor_get(v___x_1897_, 0);
v_isSharedCheck_1923_ = !lean_is_exclusive(v___x_1897_);
if (v_isSharedCheck_1923_ == 0)
{
v___x_1918_ = v___x_1897_;
v_isShared_1919_ = v_isSharedCheck_1923_;
goto v_resetjp_1917_;
}
else
{
lean_inc(v_a_1916_);
lean_dec(v___x_1897_);
v___x_1918_ = lean_box(0);
v_isShared_1919_ = v_isSharedCheck_1923_;
goto v_resetjp_1917_;
}
v_resetjp_1917_:
{
lean_object* v___x_1921_; 
if (v_isShared_1919_ == 0)
{
v___x_1921_ = v___x_1918_;
goto v_reusejp_1920_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_a_1916_);
v___x_1921_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1920_;
}
v_reusejp_1920_:
{
return v___x_1921_;
}
}
}
}
else
{
v_a_1886_ = v_snd_1880_;
goto v___jp_1885_;
}
}
else
{
v_a_1886_ = v_snd_1880_;
goto v___jp_1885_;
}
v___jp_1885_:
{
lean_object* v___x_1888_; 
if (v_isShared_1883_ == 0)
{
lean_ctor_set(v___x_1882_, 1, v_a_1886_);
lean_ctor_set(v___x_1882_, 0, v___x_1884_);
v___x_1888_ = v___x_1882_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v___x_1884_);
lean_ctor_set(v_reuseFailAlloc_1892_, 1, v_a_1886_);
v___x_1888_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
size_t v___x_1889_; size_t v___x_1890_; lean_object* v___x_1891_; 
v___x_1889_ = ((size_t)1ULL);
v___x_1890_ = lean_usize_add(v_i_1871_, v___x_1889_);
v___x_1891_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(v_as_1869_, v_sz_1870_, v___x_1890_, v___x_1888_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_);
return v___x_1891_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2___boxed(lean_object* v_as_1926_, lean_object* v_sz_1927_, lean_object* v_i_1928_, lean_object* v_b_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_){
_start:
{
size_t v_sz_boxed_1935_; size_t v_i_boxed_1936_; lean_object* v_res_1937_; 
v_sz_boxed_1935_ = lean_unbox_usize(v_sz_1927_);
lean_dec(v_sz_1927_);
v_i_boxed_1936_ = lean_unbox_usize(v_i_1928_);
lean_dec(v_i_1928_);
v_res_1937_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(v_as_1926_, v_sz_boxed_1935_, v_i_boxed_1936_, v_b_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1932_);
lean_dec(v___y_1931_);
lean_dec_ref(v___y_1930_);
lean_dec_ref(v_as_1926_);
return v_res_1937_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(lean_object* v_t_1938_, lean_object* v_init_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_){
_start:
{
lean_object* v_root_1945_; lean_object* v_tail_1946_; lean_object* v___x_1947_; 
v_root_1945_ = lean_ctor_get(v_t_1938_, 0);
v_tail_1946_ = lean_ctor_get(v_t_1938_, 1);
lean_inc_ref(v_init_1939_);
v___x_1947_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1939_, v_root_1945_, v_init_1939_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_);
lean_dec_ref(v_init_1939_);
if (lean_ptr_tag(v___x_1947_) == 0)
{
lean_object* v_a_1948_; lean_object* v___x_1950_; uint8_t v_isShared_1951_; uint8_t v_isSharedCheck_1984_; 
v_a_1948_ = lean_ctor_get(v___x_1947_, 0);
v_isSharedCheck_1984_ = !lean_is_exclusive(v___x_1947_);
if (v_isSharedCheck_1984_ == 0)
{
v___x_1950_ = v___x_1947_;
v_isShared_1951_ = v_isSharedCheck_1984_;
goto v_resetjp_1949_;
}
else
{
lean_inc(v_a_1948_);
lean_dec(v___x_1947_);
v___x_1950_ = lean_box(0);
v_isShared_1951_ = v_isSharedCheck_1984_;
goto v_resetjp_1949_;
}
v_resetjp_1949_:
{
if (lean_obj_tag(v_a_1948_) == 0)
{
lean_object* v_a_1952_; lean_object* v___x_1954_; 
v_a_1952_ = lean_ctor_get(v_a_1948_, 0);
lean_inc(v_a_1952_);
lean_dec_ref_known(v_a_1948_, 1);
if (v_isShared_1951_ == 0)
{
lean_ctor_set(v___x_1950_, 0, v_a_1952_);
v___x_1954_ = v___x_1950_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v_a_1952_);
v___x_1954_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
return v___x_1954_;
}
}
else
{
lean_object* v_a_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; size_t v_sz_1959_; size_t v___x_1960_; lean_object* v___x_1961_; 
lean_del_object(v___x_1950_);
v_a_1956_ = lean_ctor_get(v_a_1948_, 0);
lean_inc(v_a_1956_);
lean_dec_ref_known(v_a_1948_, 1);
v___x_1957_ = lean_box(0);
v___x_1958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1957_);
lean_ctor_set(v___x_1958_, 1, v_a_1956_);
v_sz_1959_ = lean_array_size(v_tail_1946_);
v___x_1960_ = ((size_t)0ULL);
v___x_1961_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(v_tail_1946_, v_sz_1959_, v___x_1960_, v___x_1958_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_);
if (lean_ptr_tag(v___x_1961_) == 0)
{
lean_object* v_a_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1975_; 
v_a_1962_ = lean_ctor_get(v___x_1961_, 0);
v_isSharedCheck_1975_ = !lean_is_exclusive(v___x_1961_);
if (v_isSharedCheck_1975_ == 0)
{
v___x_1964_ = v___x_1961_;
v_isShared_1965_ = v_isSharedCheck_1975_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_a_1962_);
lean_dec(v___x_1961_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1975_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
lean_object* v_fst_1966_; 
v_fst_1966_ = lean_ctor_get(v_a_1962_, 0);
if (!lean_is_scalar(v_fst_1966_))
{
lean_object* v_val_1971_; lean_object* v___x_1973_; 
lean_inc_ref(v_fst_1966_);
lean_dec(v_a_1962_);
v_val_1971_ = lean_ctor_get(v_fst_1966_, 0);
lean_inc(v_val_1971_);
lean_dec_ref_known(v_fst_1966_, 1);
if (v_isShared_1965_ == 0)
{
lean_ctor_set(v___x_1964_, 0, v_val_1971_);
v___x_1973_ = v___x_1964_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v_val_1971_);
v___x_1973_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
return v___x_1973_;
}
}
else
{
lean_object* v_snd_1967_; lean_object* v___x_1969_; 
v_snd_1967_ = lean_ctor_get(v_a_1962_, 1);
lean_inc(v_snd_1967_);
lean_dec(v_a_1962_);
if (v_isShared_1965_ == 0)
{
lean_ctor_set(v___x_1964_, 0, v_snd_1967_);
v___x_1969_ = v___x_1964_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v_snd_1967_);
v___x_1969_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
return v___x_1969_;
}
}
}
}
else
{
lean_object* v_a_1976_; lean_object* v___x_1978_; uint8_t v_isShared_1979_; uint8_t v_isSharedCheck_1983_; 
v_a_1976_ = lean_ctor_get(v___x_1961_, 0);
v_isSharedCheck_1983_ = !lean_is_exclusive(v___x_1961_);
if (v_isSharedCheck_1983_ == 0)
{
v___x_1978_ = v___x_1961_;
v_isShared_1979_ = v_isSharedCheck_1983_;
goto v_resetjp_1977_;
}
else
{
lean_inc(v_a_1976_);
lean_dec(v___x_1961_);
v___x_1978_ = lean_box(0);
v_isShared_1979_ = v_isSharedCheck_1983_;
goto v_resetjp_1977_;
}
v_resetjp_1977_:
{
lean_object* v___x_1981_; 
if (v_isShared_1979_ == 0)
{
v___x_1981_ = v___x_1978_;
goto v_reusejp_1980_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v_a_1976_);
v___x_1981_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1980_;
}
v_reusejp_1980_:
{
return v___x_1981_;
}
}
}
}
}
}
else
{
lean_object* v_a_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_1992_; 
v_a_1985_ = lean_ctor_get(v___x_1947_, 0);
v_isSharedCheck_1992_ = !lean_is_exclusive(v___x_1947_);
if (v_isSharedCheck_1992_ == 0)
{
v___x_1987_ = v___x_1947_;
v_isShared_1988_ = v_isSharedCheck_1992_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_a_1985_);
lean_dec(v___x_1947_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_1992_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
lean_object* v___x_1990_; 
if (v_isShared_1988_ == 0)
{
v___x_1990_ = v___x_1987_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_1991_; 
v_reuseFailAlloc_1991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1991_, 0, v_a_1985_);
v___x_1990_ = v_reuseFailAlloc_1991_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
return v___x_1990_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1___boxed(lean_object* v_t_1993_, lean_object* v_init_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_){
_start:
{
lean_object* v_res_2000_; 
v_res_2000_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(v_t_1993_, v_init_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_);
lean_dec(v___y_1998_);
lean_dec_ref(v___y_1997_);
lean_dec(v___y_1996_);
lean_dec_ref(v___y_1995_);
lean_dec_ref(v_t_1993_);
return v_res_2000_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0(void){
_start:
{
lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2001_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3);
v___x_2002_ = lean_unsigned_to_nat(1u);
v___x_2003_ = lean_mk_empty_array_with_capacity(v___x_2002_);
v___x_2004_ = lean_array_push(v___x_2003_, v___x_2001_);
return v___x_2004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(lean_object* v_tree_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_){
_start:
{
lean_object* v___x_2011_; 
v___x_2011_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(v_tree_2005_, v_a_2006_, v_a_2007_, v_a_2008_, v_a_2009_);
if (lean_ptr_tag(v___x_2011_) == 0)
{
lean_object* v_lctx_2012_; lean_object* v_a_2013_; lean_object* v_decls_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v_lctx_2012_ = lean_ctor_get(v_a_2006_, 2);
v_a_2013_ = lean_ctor_get(v___x_2011_, 0);
lean_inc(v_a_2013_);
lean_dec_ref_known(v___x_2011_, 1);
v_decls_2014_ = lean_ctor_get(v_lctx_2012_, 1);
v___x_2015_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0);
v___x_2016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2016_, 0, v_a_2013_);
lean_ctor_set(v___x_2016_, 1, v___x_2015_);
v___x_2017_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(v_decls_2014_, v___x_2016_, v_a_2006_, v_a_2007_, v_a_2008_, v_a_2009_);
return v___x_2017_;
}
else
{
lean_object* v_a_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2025_; 
v_a_2018_ = lean_ctor_get(v___x_2011_, 0);
v_isSharedCheck_2025_ = !lean_is_exclusive(v___x_2011_);
if (v_isSharedCheck_2025_ == 0)
{
v___x_2020_ = v___x_2011_;
v_isShared_2021_ = v_isSharedCheck_2025_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_a_2018_);
lean_dec(v___x_2011_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2025_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2023_; 
if (v_isShared_2021_ == 0)
{
v___x_2023_ = v___x_2020_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2024_; 
v_reuseFailAlloc_2024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2024_, 0, v_a_2018_);
v___x_2023_ = v_reuseFailAlloc_2024_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
return v___x_2023_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___boxed(lean_object* v_tree_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_){
_start:
{
lean_object* v_res_2032_; 
v_res_2032_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(v_tree_2026_, v_a_2027_, v_a_2028_, v_a_2029_, v_a_2030_);
lean_dec(v_a_2030_);
lean_dec_ref(v_a_2029_);
lean_dec(v_a_2028_);
lean_dec_ref(v_a_2027_);
return v_res_2032_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(lean_object* v_index_2033_, lean_object* v_as_2034_, size_t v_sz_2035_, size_t v_i_2036_, lean_object* v_b_2037_){
_start:
{
lean_object* v_a_2039_; uint8_t v___x_2043_; 
v___x_2043_ = lean_usize_dec_lt(v_i_2036_, v_sz_2035_);
if (v___x_2043_ == 0)
{
return v_b_2037_;
}
else
{
lean_object* v_a_2044_; lean_object* v_snd_2045_; uint8_t v___x_2046_; 
v_a_2044_ = lean_array_uget_borrowed(v_as_2034_, v_i_2036_);
v_snd_2045_ = lean_ctor_get(v_a_2044_, 1);
v___x_2046_ = lean_unbox(v_snd_2045_);
if (v___x_2046_ == 0)
{
v_a_2039_ = v_b_2037_;
goto v___jp_2038_;
}
else
{
lean_object* v_fst_2047_; lean_object* v_nodes_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v_hyps_2051_; lean_object* v___x_2052_; 
v_fst_2047_ = lean_ctor_get(v_a_2044_, 0);
v_nodes_2048_ = lean_ctor_get(v_index_2033_, 1);
v___x_2049_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_2050_ = lean_array_get_borrowed(v___x_2049_, v_nodes_2048_, v_fst_2047_);
v_hyps_2051_ = lean_ctor_get(v___x_2050_, 0);
v___x_2052_ = l_Array_append___redArg(v_b_2037_, v_hyps_2051_);
v_a_2039_ = v___x_2052_;
goto v___jp_2038_;
}
}
v___jp_2038_:
{
size_t v___x_2040_; size_t v___x_2041_; 
v___x_2040_ = ((size_t)1ULL);
v___x_2041_ = lean_usize_add(v_i_2036_, v___x_2040_);
v_i_2036_ = v___x_2041_;
v_b_2037_ = v_a_2039_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3___boxed(lean_object* v_index_2053_, lean_object* v_as_2054_, lean_object* v_sz_2055_, lean_object* v_i_2056_, lean_object* v_b_2057_){
_start:
{
size_t v_sz_boxed_2058_; size_t v_i_boxed_2059_; lean_object* v_res_2060_; 
v_sz_boxed_2058_ = lean_unbox_usize(v_sz_2055_);
lean_dec(v_sz_2055_);
v_i_boxed_2059_ = lean_unbox_usize(v_i_2056_);
lean_dec(v_i_2056_);
v_res_2060_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(v_index_2053_, v_as_2054_, v_sz_boxed_2058_, v_i_boxed_2059_, v_b_2057_);
lean_dec_ref(v_as_2054_);
lean_dec_ref(v_index_2053_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(lean_object* v_index_2061_, lean_object* v_a_2062_, uint8_t v___y_2063_, lean_object* v_as_2064_, size_t v_sz_2065_, size_t v_i_2066_, lean_object* v_b_2067_){
_start:
{
lean_object* v_a_2069_; uint8_t v___x_2073_; 
v___x_2073_ = lean_usize_dec_lt(v_i_2066_, v_sz_2065_);
if (v___x_2073_ == 0)
{
return v_b_2067_;
}
else
{
lean_object* v_a_2074_; lean_object* v_fst_2075_; lean_object* v_snd_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2095_; 
v_a_2074_ = lean_array_uget(v_as_2064_, v_i_2066_);
v_fst_2075_ = lean_ctor_get(v_a_2074_, 0);
v_snd_2076_ = lean_ctor_get(v_a_2074_, 1);
v_isSharedCheck_2095_ = !lean_is_exclusive(v_a_2074_);
if (v_isSharedCheck_2095_ == 0)
{
v___x_2078_ = v_a_2074_;
v_isShared_2079_ = v_isSharedCheck_2095_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_snd_2076_);
lean_inc(v_fst_2075_);
lean_dec(v_a_2074_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2095_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v_nodes_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v_children_2083_; lean_object* v___x_2084_; 
v_nodes_2080_ = lean_ctor_get(v_index_2061_, 1);
v___x_2081_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_2082_ = lean_array_get_borrowed(v___x_2081_, v_nodes_2080_, v_fst_2075_);
lean_dec(v_fst_2075_);
v_children_2083_ = lean_ctor_get(v___x_2082_, 1);
v___x_2084_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_children_2083_, v_a_2062_);
if (lean_obj_tag(v___x_2084_) == 1)
{
lean_object* v_val_2085_; uint8_t v___y_2087_; uint8_t v___x_2093_; 
v_val_2085_ = lean_ctor_get(v___x_2084_, 0);
lean_inc(v_val_2085_);
lean_dec_ref_known(v___x_2084_, 1);
v___x_2093_ = lean_unbox(v_snd_2076_);
if (v___x_2093_ == 0)
{
lean_dec(v_snd_2076_);
v___y_2087_ = v___y_2063_;
goto v___jp_2086_;
}
else
{
uint8_t v___x_2094_; 
v___x_2094_ = lean_unbox(v_snd_2076_);
lean_dec(v_snd_2076_);
v___y_2087_ = v___x_2094_;
goto v___jp_2086_;
}
v___jp_2086_:
{
lean_object* v___x_2088_; lean_object* v___x_2090_; 
v___x_2088_ = lean_box(v___y_2087_);
if (v_isShared_2079_ == 0)
{
lean_ctor_set(v___x_2078_, 1, v___x_2088_);
lean_ctor_set(v___x_2078_, 0, v_val_2085_);
v___x_2090_ = v___x_2078_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v_val_2085_);
lean_ctor_set(v_reuseFailAlloc_2092_, 1, v___x_2088_);
v___x_2090_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
lean_object* v___x_2091_; 
v___x_2091_ = lean_array_push(v_b_2067_, v___x_2090_);
v_a_2069_ = v___x_2091_;
goto v___jp_2068_;
}
}
}
else
{
lean_dec(v___x_2084_);
lean_del_object(v___x_2078_);
lean_dec(v_snd_2076_);
v_a_2069_ = v_b_2067_;
goto v___jp_2068_;
}
}
}
v___jp_2068_:
{
size_t v___x_2070_; size_t v___x_2071_; 
v___x_2070_ = ((size_t)1ULL);
v___x_2071_ = lean_usize_add(v_i_2066_, v___x_2070_);
v_i_2066_ = v___x_2071_;
v_b_2067_ = v_a_2069_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0___boxed(lean_object* v_index_2096_, lean_object* v_a_2097_, lean_object* v___y_2098_, lean_object* v_as_2099_, lean_object* v_sz_2100_, lean_object* v_i_2101_, lean_object* v_b_2102_){
_start:
{
uint8_t v___y_1061__boxed_2103_; size_t v_sz_boxed_2104_; size_t v_i_boxed_2105_; lean_object* v_res_2106_; 
v___y_1061__boxed_2103_ = lean_unbox(v___y_2098_);
v_sz_boxed_2104_ = lean_unbox_usize(v_sz_2100_);
lean_dec(v_sz_2100_);
v_i_boxed_2105_ = lean_unbox_usize(v_i_2101_);
lean_dec(v_i_2101_);
v_res_2106_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(v_index_2096_, v_a_2097_, v___y_1061__boxed_2103_, v_as_2099_, v_sz_boxed_2104_, v_i_boxed_2105_, v_b_2102_);
lean_dec_ref(v_as_2099_);
lean_dec_ref(v_a_2097_);
lean_dec_ref(v_index_2096_);
return v_res_2106_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(lean_object* v_index_2107_, lean_object* v_test_2108_, lean_object* v_as_2109_, size_t v_sz_2110_, size_t v_i_2111_, lean_object* v_b_2112_){
_start:
{
uint8_t v___x_2113_; 
v___x_2113_ = lean_usize_dec_lt(v_i_2111_, v_sz_2110_);
if (v___x_2113_ == 0)
{
return v_b_2112_;
}
else
{
lean_object* v_a_2114_; uint8_t v___y_2116_; lean_object* v_fst_2123_; lean_object* v_snd_2124_; lean_object* v_fst_2125_; lean_object* v_snd_2126_; uint8_t v___x_2127_; 
v_a_2114_ = lean_array_uget_borrowed(v_as_2109_, v_i_2111_);
v_fst_2123_ = lean_ctor_get(v_a_2114_, 0);
v_snd_2124_ = lean_ctor_get(v_a_2114_, 1);
v_fst_2125_ = lean_ctor_get(v_test_2108_, 0);
v_snd_2126_ = lean_ctor_get(v_test_2108_, 1);
v___x_2127_ = l_Lean_instBEqFVarId_beq(v_fst_2123_, v_fst_2125_);
if (v___x_2127_ == 0)
{
v___y_2116_ = v___x_2127_;
goto v___jp_2115_;
}
else
{
uint8_t v___x_2128_; 
v___x_2128_ = lean_expr_eqv(v_snd_2124_, v_snd_2126_);
v___y_2116_ = v___x_2128_;
goto v___jp_2115_;
}
v___jp_2115_:
{
size_t v_sz_2117_; size_t v___x_2118_; lean_object* v___x_2119_; size_t v___x_2120_; size_t v___x_2121_; 
v_sz_2117_ = lean_array_size(v_b_2112_);
v___x_2118_ = ((size_t)0ULL);
lean_inc_ref(v_b_2112_);
v___x_2119_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(v_index_2107_, v_a_2114_, v___y_2116_, v_b_2112_, v_sz_2117_, v___x_2118_, v_b_2112_);
lean_dec_ref(v_b_2112_);
v___x_2120_ = ((size_t)1ULL);
v___x_2121_ = lean_usize_add(v_i_2111_, v___x_2120_);
v_i_2111_ = v___x_2121_;
v_b_2112_ = v___x_2119_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2___boxed(lean_object* v_index_2129_, lean_object* v_test_2130_, lean_object* v_as_2131_, lean_object* v_sz_2132_, lean_object* v_i_2133_, lean_object* v_b_2134_){
_start:
{
size_t v_sz_boxed_2135_; size_t v_i_boxed_2136_; lean_object* v_res_2137_; 
v_sz_boxed_2135_ = lean_unbox_usize(v_sz_2132_);
lean_dec(v_sz_2132_);
v_i_boxed_2136_ = lean_unbox_usize(v_i_2133_);
lean_dec(v_i_2133_);
v_res_2137_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(v_index_2129_, v_test_2130_, v_as_2131_, v_sz_boxed_2135_, v_i_boxed_2136_, v_b_2134_);
lean_dec_ref(v_as_2131_);
lean_dec_ref(v_test_2130_);
lean_dec_ref(v_index_2129_);
return v_res_2137_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(lean_object* v_index_2138_, lean_object* v_as_2139_, size_t v_i_2140_, size_t v_stop_2141_, lean_object* v_b_2142_){
_start:
{
lean_object* v___y_2144_; uint8_t v___x_2148_; 
v___x_2148_ = lean_usize_dec_eq(v_i_2140_, v_stop_2141_);
if (v___x_2148_ == 0)
{
lean_object* v___x_2149_; lean_object* v_test_2150_; lean_object* v_varPos_2151_; lean_object* v_fst_2152_; uint8_t v___x_2153_; 
v___x_2149_ = lean_array_uget_borrowed(v_as_2139_, v_i_2140_);
v_test_2150_ = lean_ctor_get(v___x_2149_, 0);
v_varPos_2151_ = lean_ctor_get(v_index_2138_, 0);
v_fst_2152_ = lean_ctor_get(v_test_2150_, 0);
v___x_2153_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_varPos_2151_, v_fst_2152_);
if (v___x_2153_ == 0)
{
v___y_2144_ = v_b_2142_;
goto v___jp_2143_;
}
else
{
lean_object* v___x_2154_; 
lean_inc_ref(v_test_2150_);
v___x_2154_ = lean_array_push(v_b_2142_, v_test_2150_);
v___y_2144_ = v___x_2154_;
goto v___jp_2143_;
}
}
else
{
return v_b_2142_;
}
v___jp_2143_:
{
size_t v___x_2145_; size_t v___x_2146_; 
v___x_2145_ = ((size_t)1ULL);
v___x_2146_ = lean_usize_add(v_i_2140_, v___x_2145_);
v_i_2140_ = v___x_2146_;
v_b_2142_ = v___y_2144_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1___boxed(lean_object* v_index_2155_, lean_object* v_as_2156_, lean_object* v_i_2157_, lean_object* v_stop_2158_, lean_object* v_b_2159_){
_start:
{
size_t v_i_boxed_2160_; size_t v_stop_boxed_2161_; lean_object* v_res_2162_; 
v_i_boxed_2160_ = lean_unbox_usize(v_i_2157_);
lean_dec(v_i_2157_);
v_stop_boxed_2161_ = lean_unbox_usize(v_stop_2158_);
lean_dec(v_stop_2158_);
v_res_2162_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_2155_, v_as_2156_, v_i_boxed_2160_, v_stop_boxed_2161_, v_b_2159_);
lean_dec_ref(v_as_2156_);
lean_dec_ref(v_index_2155_);
return v_res_2162_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(lean_object* v_index_2163_, lean_object* v_as_2164_, lean_object* v_start_2165_, lean_object* v_stop_2166_){
_start:
{
lean_object* v___x_2167_; uint8_t v___x_2168_; 
v___x_2167_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0));
v___x_2168_ = lean_nat_dec_lt(v_start_2165_, v_stop_2166_);
if (v___x_2168_ == 0)
{
return v___x_2167_;
}
else
{
lean_object* v___x_2169_; uint8_t v___x_2170_; 
v___x_2169_ = lean_array_get_size(v_as_2164_);
v___x_2170_ = lean_nat_dec_le(v_stop_2166_, v___x_2169_);
if (v___x_2170_ == 0)
{
uint8_t v___x_2171_; 
v___x_2171_ = lean_nat_dec_lt(v_start_2165_, v___x_2169_);
if (v___x_2171_ == 0)
{
return v___x_2167_;
}
else
{
size_t v___x_2172_; size_t v___x_2173_; lean_object* v___x_2174_; 
v___x_2172_ = lean_usize_of_nat(v_start_2165_);
v___x_2173_ = lean_usize_of_nat(v___x_2169_);
v___x_2174_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_2163_, v_as_2164_, v___x_2172_, v___x_2173_, v___x_2167_);
return v___x_2174_;
}
}
else
{
size_t v___x_2175_; size_t v___x_2176_; lean_object* v___x_2177_; 
v___x_2175_ = lean_usize_of_nat(v_start_2165_);
v___x_2176_ = lean_usize_of_nat(v_stop_2166_);
v___x_2177_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_2163_, v_as_2164_, v___x_2175_, v___x_2176_, v___x_2167_);
return v___x_2177_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1___boxed(lean_object* v_index_2178_, lean_object* v_as_2179_, lean_object* v_start_2180_, lean_object* v_stop_2181_){
_start:
{
lean_object* v_res_2182_; 
v_res_2182_ = l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(v_index_2178_, v_as_2179_, v_start_2180_, v_stop_2181_);
lean_dec(v_stop_2181_);
lean_dec(v_start_2180_);
lean_dec_ref(v_as_2179_);
lean_dec_ref(v_index_2178_);
return v_res_2182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(lean_object* v_index_2191_, lean_object* v_kept_2192_, lean_object* v_test_2193_){
_start:
{
lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v_tests_2196_; lean_object* v_active_2197_; lean_object* v___x_2198_; size_t v_sz_2199_; size_t v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; size_t v_sz_2203_; lean_object* v___x_2204_; 
v___x_2194_ = lean_unsigned_to_nat(0u);
v___x_2195_ = lean_array_get_size(v_kept_2192_);
v_tests_2196_ = l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(v_index_2191_, v_kept_2192_, v___x_2194_, v___x_2195_);
v_active_2197_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___closed__1));
v___x_2198_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(v_index_2191_, v_tests_2196_);
v_sz_2199_ = lean_array_size(v___x_2198_);
v___x_2200_ = ((size_t)0ULL);
v___x_2201_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(v_index_2191_, v_test_2193_, v___x_2198_, v_sz_2199_, v___x_2200_, v_active_2197_);
lean_dec_ref(v___x_2198_);
v___x_2202_ = ((lean_object*)(l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__0));
v_sz_2203_ = lean_array_size(v___x_2201_);
v___x_2204_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(v_index_2191_, v___x_2201_, v_sz_2203_, v___x_2200_, v___x_2202_);
lean_dec_ref(v___x_2201_);
return v___x_2204_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___boxed(lean_object* v_index_2205_, lean_object* v_kept_2206_, lean_object* v_test_2207_){
_start:
{
lean_object* v_res_2208_; 
v_res_2208_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(v_index_2205_, v_kept_2206_, v_test_2207_);
lean_dec_ref(v_test_2207_);
lean_dec_ref(v_kept_2206_);
lean_dec_ref(v_index_2205_);
return v_res_2208_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(lean_object* v_mvarId_2209_, lean_object* v_x_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
lean_object* v___x_2216_; 
v___x_2216_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2209_, v_x_2210_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_);
if (lean_ptr_tag(v___x_2216_) == 0)
{
lean_object* v_a_2217_; lean_object* v___x_2219_; uint8_t v_isShared_2220_; uint8_t v_isSharedCheck_2224_; 
v_a_2217_ = lean_ctor_get(v___x_2216_, 0);
v_isSharedCheck_2224_ = !lean_is_exclusive(v___x_2216_);
if (v_isSharedCheck_2224_ == 0)
{
v___x_2219_ = v___x_2216_;
v_isShared_2220_ = v_isSharedCheck_2224_;
goto v_resetjp_2218_;
}
else
{
lean_inc(v_a_2217_);
lean_dec(v___x_2216_);
v___x_2219_ = lean_box(0);
v_isShared_2220_ = v_isSharedCheck_2224_;
goto v_resetjp_2218_;
}
v_resetjp_2218_:
{
lean_object* v___x_2222_; 
if (v_isShared_2220_ == 0)
{
v___x_2222_ = v___x_2219_;
goto v_reusejp_2221_;
}
else
{
lean_object* v_reuseFailAlloc_2223_; 
v_reuseFailAlloc_2223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2223_, 0, v_a_2217_);
v___x_2222_ = v_reuseFailAlloc_2223_;
goto v_reusejp_2221_;
}
v_reusejp_2221_:
{
return v___x_2222_;
}
}
}
else
{
lean_object* v_a_2225_; lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2232_; 
v_a_2225_ = lean_ctor_get(v___x_2216_, 0);
v_isSharedCheck_2232_ = !lean_is_exclusive(v___x_2216_);
if (v_isSharedCheck_2232_ == 0)
{
v___x_2227_ = v___x_2216_;
v_isShared_2228_ = v_isSharedCheck_2232_;
goto v_resetjp_2226_;
}
else
{
lean_inc(v_a_2225_);
lean_dec(v___x_2216_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2232_;
goto v_resetjp_2226_;
}
v_resetjp_2226_:
{
lean_object* v___x_2230_; 
if (v_isShared_2228_ == 0)
{
v___x_2230_ = v___x_2227_;
goto v_reusejp_2229_;
}
else
{
lean_object* v_reuseFailAlloc_2231_; 
v_reuseFailAlloc_2231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2231_, 0, v_a_2225_);
v___x_2230_ = v_reuseFailAlloc_2231_;
goto v_reusejp_2229_;
}
v_reusejp_2229_:
{
return v___x_2230_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg___boxed(lean_object* v_mvarId_2233_, lean_object* v_x_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_){
_start:
{
lean_object* v_res_2240_; 
v_res_2240_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2233_, v_x_2234_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_);
lean_dec(v___y_2238_);
lean_dec_ref(v___y_2237_);
lean_dec(v___y_2236_);
lean_dec_ref(v___y_2235_);
return v_res_2240_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2(lean_object* v_00_u03b1_2241_, lean_object* v_mvarId_2242_, lean_object* v_x_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_){
_start:
{
lean_object* v___x_2249_; 
v___x_2249_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2242_, v_x_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_);
return v___x_2249_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___boxed(lean_object* v_00_u03b1_2250_, lean_object* v_mvarId_2251_, lean_object* v_x_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_){
_start:
{
lean_object* v_res_2258_; 
v_res_2258_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2(v_00_u03b1_2250_, v_mvarId_2251_, v_x_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_);
lean_dec(v___y_2256_);
lean_dec_ref(v___y_2255_);
lean_dec(v___y_2254_);
lean_dec_ref(v___y_2253_);
return v_res_2258_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_2259_, lean_object* v_x_2260_, lean_object* v_x_2261_, lean_object* v_x_2262_){
_start:
{
lean_object* v_ks_2263_; lean_object* v_vs_2264_; lean_object* v___x_2266_; uint8_t v_isShared_2267_; uint8_t v_isSharedCheck_2288_; 
v_ks_2263_ = lean_ctor_get(v_x_2259_, 0);
v_vs_2264_ = lean_ctor_get(v_x_2259_, 1);
v_isSharedCheck_2288_ = !lean_is_exclusive(v_x_2259_);
if (v_isSharedCheck_2288_ == 0)
{
v___x_2266_ = v_x_2259_;
v_isShared_2267_ = v_isSharedCheck_2288_;
goto v_resetjp_2265_;
}
else
{
lean_inc(v_vs_2264_);
lean_inc(v_ks_2263_);
lean_dec(v_x_2259_);
v___x_2266_ = lean_box(0);
v_isShared_2267_ = v_isSharedCheck_2288_;
goto v_resetjp_2265_;
}
v_resetjp_2265_:
{
lean_object* v___x_2268_; uint8_t v___x_2269_; 
v___x_2268_ = lean_array_get_size(v_ks_2263_);
v___x_2269_ = lean_nat_dec_lt(v_x_2260_, v___x_2268_);
if (v___x_2269_ == 0)
{
lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2273_; 
lean_dec(v_x_2260_);
v___x_2270_ = lean_array_push(v_ks_2263_, v_x_2261_);
v___x_2271_ = lean_array_push(v_vs_2264_, v_x_2262_);
if (v_isShared_2267_ == 0)
{
lean_ctor_set(v___x_2266_, 1, v___x_2271_);
lean_ctor_set(v___x_2266_, 0, v___x_2270_);
v___x_2273_ = v___x_2266_;
goto v_reusejp_2272_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v___x_2270_);
lean_ctor_set(v_reuseFailAlloc_2274_, 1, v___x_2271_);
v___x_2273_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2272_;
}
v_reusejp_2272_:
{
return v___x_2273_;
}
}
else
{
lean_object* v_k_x27_2275_; uint8_t v___x_2276_; 
v_k_x27_2275_ = lean_array_fget_borrowed(v_ks_2263_, v_x_2260_);
v___x_2276_ = l_Lean_instBEqMVarId_beq(v_x_2261_, v_k_x27_2275_);
if (v___x_2276_ == 0)
{
lean_object* v___x_2278_; 
if (v_isShared_2267_ == 0)
{
v___x_2278_ = v___x_2266_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2282_; 
v_reuseFailAlloc_2282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2282_, 0, v_ks_2263_);
lean_ctor_set(v_reuseFailAlloc_2282_, 1, v_vs_2264_);
v___x_2278_ = v_reuseFailAlloc_2282_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
lean_object* v___x_2279_; lean_object* v___x_2280_; 
v___x_2279_ = lean_unsigned_to_nat(1u);
v___x_2280_ = lean_nat_add(v_x_2260_, v___x_2279_);
lean_dec(v_x_2260_);
v_x_2259_ = v___x_2278_;
v_x_2260_ = v___x_2280_;
goto _start;
}
}
else
{
lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2286_; 
v___x_2283_ = lean_array_fset(v_ks_2263_, v_x_2260_, v_x_2261_);
v___x_2284_ = lean_array_fset(v_vs_2264_, v_x_2260_, v_x_2262_);
lean_dec(v_x_2260_);
if (v_isShared_2267_ == 0)
{
lean_ctor_set(v___x_2266_, 1, v___x_2284_);
lean_ctor_set(v___x_2266_, 0, v___x_2283_);
v___x_2286_ = v___x_2266_;
goto v_reusejp_2285_;
}
else
{
lean_object* v_reuseFailAlloc_2287_; 
v_reuseFailAlloc_2287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2287_, 0, v___x_2283_);
lean_ctor_set(v_reuseFailAlloc_2287_, 1, v___x_2284_);
v___x_2286_ = v_reuseFailAlloc_2287_;
goto v_reusejp_2285_;
}
v_reusejp_2285_:
{
return v___x_2286_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(lean_object* v_n_2289_, lean_object* v_k_2290_, lean_object* v_v_2291_){
_start:
{
lean_object* v___x_2292_; lean_object* v___x_2293_; 
v___x_2292_ = lean_unsigned_to_nat(0u);
v___x_2293_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_n_2289_, v___x_2292_, v_k_2290_, v_v_2291_);
return v___x_2293_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2294_; 
v___x_2294_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2294_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(lean_object* v_x_2295_, size_t v_x_2296_, size_t v_x_2297_, lean_object* v_x_2298_, lean_object* v_x_2299_){
_start:
{
if (lean_ptr_tag(v_x_2295_) == 0)
{
lean_object* v_es_2300_; size_t v___x_2301_; size_t v___x_2302_; lean_object* v_j_2303_; lean_object* v___x_2304_; uint8_t v___x_2305_; 
v_es_2300_ = lean_ctor_get(v_x_2295_, 0);
v___x_2301_ = ((size_t)31ULL);
v___x_2302_ = lean_usize_land(v_x_2296_, v___x_2301_);
v_j_2303_ = lean_usize_to_nat(v___x_2302_);
v___x_2304_ = lean_array_get_size(v_es_2300_);
v___x_2305_ = lean_nat_dec_lt(v_j_2303_, v___x_2304_);
if (v___x_2305_ == 0)
{
lean_dec(v_j_2303_);
lean_dec(v_x_2299_);
lean_dec(v_x_2298_);
return v_x_2295_;
}
else
{
lean_object* v___x_2307_; uint8_t v_isShared_2308_; uint8_t v_isSharedCheck_2345_; 
lean_inc_ref(v_es_2300_);
v_isSharedCheck_2345_ = !lean_is_exclusive(v_x_2295_);
if (v_isSharedCheck_2345_ == 0)
{
lean_object* v_unused_2346_; 
v_unused_2346_ = lean_ctor_get(v_x_2295_, 0);
lean_dec(v_unused_2346_);
v___x_2307_ = v_x_2295_;
v_isShared_2308_ = v_isSharedCheck_2345_;
goto v_resetjp_2306_;
}
else
{
lean_dec(v_x_2295_);
v___x_2307_ = lean_box(0);
v_isShared_2308_ = v_isSharedCheck_2345_;
goto v_resetjp_2306_;
}
v_resetjp_2306_:
{
lean_object* v_xs_2309_; lean_object* v_v_2310_; lean_object* v___x_2311_; lean_object* v_xs_x27_2312_; lean_object* v___y_2314_; 
v_xs_2309_ = lean_ensure_exclusive_array(v_es_2300_);
v_v_2310_ = lean_array_fget_borrowed(v_xs_2309_, v_j_2303_);
v___x_2311_ = lean_box(0);
v_xs_x27_2312_ = lean_array_fset_exclusive_no_dec(v_xs_2309_, v_j_2303_, v___x_2311_);
switch(lean_obj_tag(v_v_2310_))
{
case 0:
{
lean_object* v_key_2319_; lean_object* v_val_2320_; lean_object* v___x_2322_; uint8_t v_isShared_2323_; uint8_t v_isSharedCheck_2330_; 
v_key_2319_ = lean_ctor_get(v_v_2310_, 0);
v_val_2320_ = lean_ctor_get(v_v_2310_, 1);
v_isSharedCheck_2330_ = !lean_is_exclusive(v_v_2310_);
if (v_isSharedCheck_2330_ == 0)
{
v___x_2322_ = v_v_2310_;
v_isShared_2323_ = v_isSharedCheck_2330_;
goto v_resetjp_2321_;
}
else
{
lean_inc(v_val_2320_);
lean_inc(v_key_2319_);
lean_dec(v_v_2310_);
v___x_2322_ = lean_box(0);
v_isShared_2323_ = v_isSharedCheck_2330_;
goto v_resetjp_2321_;
}
v_resetjp_2321_:
{
uint8_t v___x_2324_; 
v___x_2324_ = l_Lean_instBEqMVarId_beq(v_x_2298_, v_key_2319_);
if (v___x_2324_ == 0)
{
lean_object* v___x_2325_; lean_object* v___x_2326_; 
lean_del_object(v___x_2322_);
v___x_2325_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2319_, v_val_2320_, v_x_2298_, v_x_2299_);
v___x_2326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2326_, 0, v___x_2325_);
v___y_2314_ = v___x_2326_;
goto v___jp_2313_;
}
else
{
lean_object* v___x_2328_; 
lean_dec(v_val_2320_);
lean_dec(v_key_2319_);
if (v_isShared_2323_ == 0)
{
lean_ctor_set(v___x_2322_, 1, v_x_2299_);
lean_ctor_set(v___x_2322_, 0, v_x_2298_);
v___x_2328_ = v___x_2322_;
goto v_reusejp_2327_;
}
else
{
lean_object* v_reuseFailAlloc_2329_; 
v_reuseFailAlloc_2329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2329_, 0, v_x_2298_);
lean_ctor_set(v_reuseFailAlloc_2329_, 1, v_x_2299_);
v___x_2328_ = v_reuseFailAlloc_2329_;
goto v_reusejp_2327_;
}
v_reusejp_2327_:
{
v___y_2314_ = v___x_2328_;
goto v___jp_2313_;
}
}
}
}
case 1:
{
lean_object* v_node_2331_; lean_object* v___x_2333_; uint8_t v_isShared_2334_; uint8_t v_isSharedCheck_2343_; 
v_node_2331_ = lean_ctor_get(v_v_2310_, 0);
v_isSharedCheck_2343_ = !lean_is_exclusive(v_v_2310_);
if (v_isSharedCheck_2343_ == 0)
{
v___x_2333_ = v_v_2310_;
v_isShared_2334_ = v_isSharedCheck_2343_;
goto v_resetjp_2332_;
}
else
{
lean_inc(v_node_2331_);
lean_dec(v_v_2310_);
v___x_2333_ = lean_box(0);
v_isShared_2334_ = v_isSharedCheck_2343_;
goto v_resetjp_2332_;
}
v_resetjp_2332_:
{
size_t v___x_2335_; size_t v___x_2336_; size_t v___x_2337_; size_t v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2341_; 
v___x_2335_ = ((size_t)5ULL);
v___x_2336_ = lean_usize_shift_right(v_x_2296_, v___x_2335_);
v___x_2337_ = ((size_t)1ULL);
v___x_2338_ = lean_usize_add(v_x_2297_, v___x_2337_);
v___x_2339_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_node_2331_, v___x_2336_, v___x_2338_, v_x_2298_, v_x_2299_);
if (v_isShared_2334_ == 0)
{
lean_ctor_set(v___x_2333_, 0, v___x_2339_);
v___x_2341_ = v___x_2333_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2342_; 
v_reuseFailAlloc_2342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2342_, 0, v___x_2339_);
v___x_2341_ = v_reuseFailAlloc_2342_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
v___y_2314_ = v___x_2341_;
goto v___jp_2313_;
}
}
}
default: 
{
lean_object* v___x_2344_; 
v___x_2344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2344_, 0, v_x_2298_);
lean_ctor_set(v___x_2344_, 1, v_x_2299_);
v___y_2314_ = v___x_2344_;
goto v___jp_2313_;
}
}
v___jp_2313_:
{
lean_object* v___x_2315_; lean_object* v___x_2317_; 
v___x_2315_ = lean_array_fset(v_xs_x27_2312_, v_j_2303_, v___y_2314_);
lean_dec(v_j_2303_);
if (v_isShared_2308_ == 0)
{
lean_ctor_set(v___x_2307_, 0, v___x_2315_);
v___x_2317_ = v___x_2307_;
goto v_reusejp_2316_;
}
else
{
lean_object* v_reuseFailAlloc_2318_; 
v_reuseFailAlloc_2318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2318_, 0, v___x_2315_);
v___x_2317_ = v_reuseFailAlloc_2318_;
goto v_reusejp_2316_;
}
v_reusejp_2316_:
{
return v___x_2317_;
}
}
}
}
}
else
{
lean_object* v_ks_2347_; lean_object* v_vs_2348_; lean_object* v___x_2350_; uint8_t v_isShared_2351_; uint8_t v_isSharedCheck_2366_; 
v_ks_2347_ = lean_ctor_get(v_x_2295_, 0);
v_vs_2348_ = lean_ctor_get(v_x_2295_, 1);
v_isSharedCheck_2366_ = !lean_is_exclusive(v_x_2295_);
if (v_isSharedCheck_2366_ == 0)
{
v___x_2350_ = v_x_2295_;
v_isShared_2351_ = v_isSharedCheck_2366_;
goto v_resetjp_2349_;
}
else
{
lean_inc(v_vs_2348_);
lean_inc(v_ks_2347_);
lean_dec(v_x_2295_);
v___x_2350_ = lean_box(0);
v_isShared_2351_ = v_isSharedCheck_2366_;
goto v_resetjp_2349_;
}
v_resetjp_2349_:
{
lean_object* v___x_2353_; 
if (v_isShared_2351_ == 0)
{
v___x_2353_ = v___x_2350_;
goto v_reusejp_2352_;
}
else
{
lean_object* v_reuseFailAlloc_2365_; 
v_reuseFailAlloc_2365_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2365_, 0, v_ks_2347_);
lean_ctor_set(v_reuseFailAlloc_2365_, 1, v_vs_2348_);
v___x_2353_ = v_reuseFailAlloc_2365_;
goto v_reusejp_2352_;
}
v_reusejp_2352_:
{
lean_object* v_newNode_2354_; size_t v___x_2355_; uint8_t v___x_2356_; 
v_newNode_2354_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(v___x_2353_, v_x_2298_, v_x_2299_);
v___x_2355_ = ((size_t)7ULL);
v___x_2356_ = lean_usize_dec_le(v___x_2355_, v_x_2297_);
if (v___x_2356_ == 0)
{
lean_object* v___x_2357_; lean_object* v___x_2358_; uint8_t v___x_2359_; 
v___x_2357_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2354_);
v___x_2358_ = lean_unsigned_to_nat(4u);
v___x_2359_ = lean_nat_dec_lt(v___x_2357_, v___x_2358_);
lean_dec(v___x_2357_);
if (v___x_2359_ == 0)
{
lean_object* v_ks_2360_; lean_object* v_vs_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; 
v_ks_2360_ = lean_ctor_get(v_newNode_2354_, 0);
lean_inc_ref(v_ks_2360_);
v_vs_2361_ = lean_ctor_get(v_newNode_2354_, 1);
lean_inc_ref(v_vs_2361_);
lean_dec_ref(v_newNode_2354_);
v___x_2362_ = lean_unsigned_to_nat(0u);
v___x_2363_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_2364_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_x_2297_, v_ks_2360_, v_vs_2361_, v___x_2362_, v___x_2363_);
lean_dec_ref(v_vs_2361_);
lean_dec_ref(v_ks_2360_);
return v___x_2364_;
}
else
{
return v_newNode_2354_;
}
}
else
{
return v_newNode_2354_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(size_t v_depth_2367_, lean_object* v_keys_2368_, lean_object* v_vals_2369_, lean_object* v_i_2370_, lean_object* v_entries_2371_){
_start:
{
lean_object* v___x_2372_; uint8_t v___x_2373_; 
v___x_2372_ = lean_array_get_size(v_keys_2368_);
v___x_2373_ = lean_nat_dec_lt(v_i_2370_, v___x_2372_);
if (v___x_2373_ == 0)
{
lean_dec(v_i_2370_);
return v_entries_2371_;
}
else
{
lean_object* v_k_2374_; lean_object* v_v_2375_; uint64_t v___x_2376_; size_t v_h_2377_; size_t v___x_2378_; lean_object* v___x_2379_; size_t v___x_2380_; size_t v___x_2381_; size_t v___x_2382_; size_t v_h_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; 
v_k_2374_ = lean_array_fget_borrowed(v_keys_2368_, v_i_2370_);
v_v_2375_ = lean_array_fget_borrowed(v_vals_2369_, v_i_2370_);
v___x_2376_ = l_Lean_instHashableMVarId_hash(v_k_2374_);
v_h_2377_ = lean_uint64_to_usize(v___x_2376_);
v___x_2378_ = ((size_t)5ULL);
v___x_2379_ = lean_unsigned_to_nat(1u);
v___x_2380_ = ((size_t)1ULL);
v___x_2381_ = lean_usize_sub(v_depth_2367_, v___x_2380_);
v___x_2382_ = lean_usize_mul(v___x_2378_, v___x_2381_);
v_h_2383_ = lean_usize_shift_right(v_h_2377_, v___x_2382_);
v___x_2384_ = lean_nat_add(v_i_2370_, v___x_2379_);
lean_dec(v_i_2370_);
lean_inc(v_v_2375_);
lean_inc(v_k_2374_);
v___x_2385_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_entries_2371_, v_h_2383_, v_depth_2367_, v_k_2374_, v_v_2375_);
v_i_2370_ = v___x_2384_;
v_entries_2371_ = v___x_2385_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_depth_2387_, lean_object* v_keys_2388_, lean_object* v_vals_2389_, lean_object* v_i_2390_, lean_object* v_entries_2391_){
_start:
{
size_t v_depth_boxed_2392_; lean_object* v_res_2393_; 
v_depth_boxed_2392_ = lean_unbox_usize(v_depth_2387_);
lean_dec(v_depth_2387_);
v_res_2393_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_boxed_2392_, v_keys_2388_, v_vals_2389_, v_i_2390_, v_entries_2391_);
lean_dec_ref(v_vals_2389_);
lean_dec_ref(v_keys_2388_);
return v_res_2393_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_2394_, lean_object* v_x_2395_, lean_object* v_x_2396_, lean_object* v_x_2397_, lean_object* v_x_2398_){
_start:
{
size_t v_x_2291__boxed_2399_; size_t v_x_2292__boxed_2400_; lean_object* v_res_2401_; 
v_x_2291__boxed_2399_ = lean_unbox_usize(v_x_2395_);
lean_dec(v_x_2395_);
v_x_2292__boxed_2400_ = lean_unbox_usize(v_x_2396_);
lean_dec(v_x_2396_);
v_res_2401_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2394_, v_x_2291__boxed_2399_, v_x_2292__boxed_2400_, v_x_2397_, v_x_2398_);
return v_res_2401_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(lean_object* v_x_2402_, lean_object* v_x_2403_, lean_object* v_x_2404_){
_start:
{
uint64_t v___x_2405_; size_t v___x_2406_; size_t v___x_2407_; lean_object* v___x_2408_; 
v___x_2405_ = l_Lean_instHashableMVarId_hash(v_x_2403_);
v___x_2406_ = lean_uint64_to_usize(v___x_2405_);
v___x_2407_ = ((size_t)1ULL);
v___x_2408_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2402_, v___x_2406_, v___x_2407_, v_x_2403_, v_x_2404_);
return v___x_2408_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(lean_object* v_mvarId_2409_, lean_object* v_val_2410_, lean_object* v___y_2411_){
_start:
{
lean_object* v___x_2413_; lean_object* v_mctx_2414_; lean_object* v_cache_2415_; lean_object* v_zetaDeltaFVarIds_2416_; lean_object* v_postponed_2417_; lean_object* v_diag_2418_; lean_object* v___x_2420_; uint8_t v_isShared_2421_; uint8_t v_isSharedCheck_2447_; 
v___x_2413_ = lean_st_ref_take(v___y_2411_);
v_mctx_2414_ = lean_ctor_get(v___x_2413_, 0);
v_cache_2415_ = lean_ctor_get(v___x_2413_, 1);
v_zetaDeltaFVarIds_2416_ = lean_ctor_get(v___x_2413_, 2);
v_postponed_2417_ = lean_ctor_get(v___x_2413_, 3);
v_diag_2418_ = lean_ctor_get(v___x_2413_, 4);
v_isSharedCheck_2447_ = !lean_is_exclusive(v___x_2413_);
if (v_isSharedCheck_2447_ == 0)
{
v___x_2420_ = v___x_2413_;
v_isShared_2421_ = v_isSharedCheck_2447_;
goto v_resetjp_2419_;
}
else
{
lean_inc(v_diag_2418_);
lean_inc(v_postponed_2417_);
lean_inc(v_zetaDeltaFVarIds_2416_);
lean_inc(v_cache_2415_);
lean_inc(v_mctx_2414_);
lean_dec(v___x_2413_);
v___x_2420_ = lean_box(0);
v_isShared_2421_ = v_isSharedCheck_2447_;
goto v_resetjp_2419_;
}
v_resetjp_2419_:
{
lean_object* v_depth_2422_; lean_object* v_levelAssignDepth_2423_; lean_object* v_lmvarCounter_2424_; lean_object* v_mvarCounter_2425_; lean_object* v_lDecls_2426_; lean_object* v_decls_2427_; lean_object* v_userNames_2428_; lean_object* v_lAssignment_2429_; lean_object* v_eAssignment_2430_; lean_object* v_dAssignment_2431_; lean_object* v_instanceTypedMVars_2432_; lean_object* v___x_2434_; uint8_t v_isShared_2435_; uint8_t v_isSharedCheck_2446_; 
v_depth_2422_ = lean_ctor_get(v_mctx_2414_, 0);
v_levelAssignDepth_2423_ = lean_ctor_get(v_mctx_2414_, 1);
v_lmvarCounter_2424_ = lean_ctor_get(v_mctx_2414_, 2);
v_mvarCounter_2425_ = lean_ctor_get(v_mctx_2414_, 3);
v_lDecls_2426_ = lean_ctor_get(v_mctx_2414_, 4);
v_decls_2427_ = lean_ctor_get(v_mctx_2414_, 5);
v_userNames_2428_ = lean_ctor_get(v_mctx_2414_, 6);
v_lAssignment_2429_ = lean_ctor_get(v_mctx_2414_, 7);
v_eAssignment_2430_ = lean_ctor_get(v_mctx_2414_, 8);
v_dAssignment_2431_ = lean_ctor_get(v_mctx_2414_, 9);
v_instanceTypedMVars_2432_ = lean_ctor_get(v_mctx_2414_, 10);
v_isSharedCheck_2446_ = !lean_is_exclusive(v_mctx_2414_);
if (v_isSharedCheck_2446_ == 0)
{
v___x_2434_ = v_mctx_2414_;
v_isShared_2435_ = v_isSharedCheck_2446_;
goto v_resetjp_2433_;
}
else
{
lean_inc(v_instanceTypedMVars_2432_);
lean_inc(v_dAssignment_2431_);
lean_inc(v_eAssignment_2430_);
lean_inc(v_lAssignment_2429_);
lean_inc(v_userNames_2428_);
lean_inc(v_decls_2427_);
lean_inc(v_lDecls_2426_);
lean_inc(v_mvarCounter_2425_);
lean_inc(v_lmvarCounter_2424_);
lean_inc(v_levelAssignDepth_2423_);
lean_inc(v_depth_2422_);
lean_dec(v_mctx_2414_);
v___x_2434_ = lean_box(0);
v_isShared_2435_ = v_isSharedCheck_2446_;
goto v_resetjp_2433_;
}
v_resetjp_2433_:
{
lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2439_; 
v___x_2436_ = lean_box(0);
v___x_2437_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(v_eAssignment_2430_, v_mvarId_2409_, v_val_2410_);
if (v_isShared_2435_ == 0)
{
lean_ctor_set(v___x_2434_, 8, v___x_2437_);
v___x_2439_ = v___x_2434_;
goto v_reusejp_2438_;
}
else
{
lean_object* v_reuseFailAlloc_2445_; 
v_reuseFailAlloc_2445_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2445_, 0, v_depth_2422_);
lean_ctor_set(v_reuseFailAlloc_2445_, 1, v_levelAssignDepth_2423_);
lean_ctor_set(v_reuseFailAlloc_2445_, 2, v_lmvarCounter_2424_);
lean_ctor_set(v_reuseFailAlloc_2445_, 3, v_mvarCounter_2425_);
lean_ctor_set(v_reuseFailAlloc_2445_, 4, v_lDecls_2426_);
lean_ctor_set(v_reuseFailAlloc_2445_, 5, v_decls_2427_);
lean_ctor_set(v_reuseFailAlloc_2445_, 6, v_userNames_2428_);
lean_ctor_set(v_reuseFailAlloc_2445_, 7, v_lAssignment_2429_);
lean_ctor_set(v_reuseFailAlloc_2445_, 8, v___x_2437_);
lean_ctor_set(v_reuseFailAlloc_2445_, 9, v_dAssignment_2431_);
lean_ctor_set(v_reuseFailAlloc_2445_, 10, v_instanceTypedMVars_2432_);
v___x_2439_ = v_reuseFailAlloc_2445_;
goto v_reusejp_2438_;
}
v_reusejp_2438_:
{
lean_object* v___x_2441_; 
if (v_isShared_2421_ == 0)
{
lean_ctor_set(v___x_2420_, 0, v___x_2439_);
v___x_2441_ = v___x_2420_;
goto v_reusejp_2440_;
}
else
{
lean_object* v_reuseFailAlloc_2444_; 
v_reuseFailAlloc_2444_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2444_, 0, v___x_2439_);
lean_ctor_set(v_reuseFailAlloc_2444_, 1, v_cache_2415_);
lean_ctor_set(v_reuseFailAlloc_2444_, 2, v_zetaDeltaFVarIds_2416_);
lean_ctor_set(v_reuseFailAlloc_2444_, 3, v_postponed_2417_);
lean_ctor_set(v_reuseFailAlloc_2444_, 4, v_diag_2418_);
v___x_2441_ = v_reuseFailAlloc_2444_;
goto v_reusejp_2440_;
}
v_reusejp_2440_:
{
lean_object* v___x_2442_; lean_object* v___x_2443_; 
v___x_2442_ = lean_st_ref_put(v___y_2411_, v___x_2441_);
v___x_2443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2436_);
return v___x_2443_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg___boxed(lean_object* v_mvarId_2448_, lean_object* v_val_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_){
_start:
{
lean_object* v_res_2452_; 
v_res_2452_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2448_, v_val_2449_, v___y_2450_);
lean_dec(v___y_2450_);
return v_res_2452_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(lean_object* v_as_2456_, size_t v_sz_2457_, size_t v_i_2458_, lean_object* v_b_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_){
_start:
{
lean_object* v_a_2466_; uint8_t v___x_2470_; 
v___x_2470_ = lean_usize_dec_lt(v_i_2458_, v_sz_2457_);
if (v___x_2470_ == 0)
{
lean_object* v___x_2471_; 
v___x_2471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2471_, 0, v_b_2459_);
return v___x_2471_;
}
else
{
lean_object* v_a_2472_; lean_object* v_test_2473_; lean_object* v_v_2474_; lean_object* v_h_2475_; lean_object* v_fst_2476_; lean_object* v_fst_2477_; lean_object* v_snd_2478_; lean_object* v___x_2480_; uint8_t v_isShared_2481_; uint8_t v_isSharedCheck_2519_; 
v_a_2472_ = lean_array_uget_borrowed(v_as_2456_, v_i_2458_);
v_test_2473_ = lean_ctor_get(v_a_2472_, 0);
v_v_2474_ = lean_ctor_get(v_a_2472_, 1);
v_h_2475_ = lean_ctor_get(v_a_2472_, 2);
v_fst_2476_ = lean_ctor_get(v_test_2473_, 0);
v_fst_2477_ = lean_ctor_get(v_b_2459_, 0);
v_snd_2478_ = lean_ctor_get(v_b_2459_, 1);
v_isSharedCheck_2519_ = !lean_is_exclusive(v_b_2459_);
if (v_isSharedCheck_2519_ == 0)
{
v___x_2480_ = v_b_2459_;
v_isShared_2481_ = v_isSharedCheck_2519_;
goto v_resetjp_2479_;
}
else
{
lean_inc(v_snd_2478_);
lean_inc(v_fst_2477_);
lean_dec(v_b_2459_);
v___x_2480_ = lean_box(0);
v_isShared_2481_ = v_isSharedCheck_2519_;
goto v_resetjp_2479_;
}
v_resetjp_2479_:
{
uint8_t v___x_2482_; 
lean_inc(v_fst_2476_);
v___x_2482_ = l_Lean_Expr_containsFVar(v_snd_2478_, v_fst_2476_);
if (v___x_2482_ == 0)
{
lean_object* v___x_2484_; 
if (v_isShared_2481_ == 0)
{
v___x_2484_ = v___x_2480_;
goto v_reusejp_2483_;
}
else
{
lean_object* v_reuseFailAlloc_2485_; 
v_reuseFailAlloc_2485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2485_, 0, v_fst_2477_);
lean_ctor_set(v_reuseFailAlloc_2485_, 1, v_snd_2478_);
v___x_2484_ = v_reuseFailAlloc_2485_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
v_a_2466_ = v___x_2484_;
goto v___jp_2465_;
}
}
else
{
lean_object* v___x_2486_; 
lean_inc(v_fst_2476_);
v___x_2486_ = l_Lean_FVarId_getType___redArg(v_fst_2476_, v___y_2460_, v___y_2462_, v___y_2463_);
if (lean_ptr_tag(v___x_2486_) == 0)
{
lean_object* v_a_2487_; lean_object* v___x_2488_; uint8_t v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; 
v_a_2487_ = lean_ctor_get(v___x_2486_, 0);
lean_inc(v_a_2487_);
lean_dec_ref_known(v___x_2486_, 1);
v___x_2488_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1));
v___x_2489_ = 0;
lean_inc(v_fst_2476_);
v___x_2490_ = l_Lean_mkFVar(v_fst_2476_);
v___x_2491_ = lean_unsigned_to_nat(1u);
v___x_2492_ = lean_mk_empty_array_with_capacity(v___x_2491_);
lean_inc_ref(v___x_2490_);
v___x_2493_ = lean_array_push(v___x_2492_, v___x_2490_);
v___x_2494_ = lean_expr_abstract(v_snd_2478_, v___x_2493_);
lean_dec_ref(v___x_2493_);
v___x_2495_ = l_Lean_mkLambda(v___x_2488_, v___x_2489_, v_a_2487_, v___x_2494_);
lean_inc(v_h_2475_);
v___x_2496_ = l_Lean_mkFVar(v_h_2475_);
v___x_2497_ = l_Lean_Meta_mkEqNDRec(v___x_2495_, v_fst_2477_, v___x_2496_, v___y_2460_, v___y_2461_, v___y_2462_, v___y_2463_);
if (lean_ptr_tag(v___x_2497_) == 0)
{
lean_object* v_a_2498_; lean_object* v___x_2499_; lean_object* v___x_2501_; 
v_a_2498_ = lean_ctor_get(v___x_2497_, 0);
lean_inc(v_a_2498_);
lean_dec_ref_known(v___x_2497_, 1);
v___x_2499_ = l_Lean_Expr_replaceFVar(v_snd_2478_, v___x_2490_, v_v_2474_);
lean_dec(v_snd_2478_);
if (v_isShared_2481_ == 0)
{
lean_ctor_set(v___x_2480_, 1, v___x_2499_);
lean_ctor_set(v___x_2480_, 0, v_a_2498_);
v___x_2501_ = v___x_2480_;
goto v_reusejp_2500_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v_a_2498_);
lean_ctor_set(v_reuseFailAlloc_2502_, 1, v___x_2499_);
v___x_2501_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2500_;
}
v_reusejp_2500_:
{
v_a_2466_ = v___x_2501_;
goto v___jp_2465_;
}
}
else
{
lean_object* v_a_2503_; lean_object* v___x_2505_; uint8_t v_isShared_2506_; uint8_t v_isSharedCheck_2510_; 
lean_dec_ref(v___x_2490_);
lean_del_object(v___x_2480_);
lean_dec(v_snd_2478_);
v_a_2503_ = lean_ctor_get(v___x_2497_, 0);
v_isSharedCheck_2510_ = !lean_is_exclusive(v___x_2497_);
if (v_isSharedCheck_2510_ == 0)
{
v___x_2505_ = v___x_2497_;
v_isShared_2506_ = v_isSharedCheck_2510_;
goto v_resetjp_2504_;
}
else
{
lean_inc(v_a_2503_);
lean_dec(v___x_2497_);
v___x_2505_ = lean_box(0);
v_isShared_2506_ = v_isSharedCheck_2510_;
goto v_resetjp_2504_;
}
v_resetjp_2504_:
{
lean_object* v___x_2508_; 
if (v_isShared_2506_ == 0)
{
v___x_2508_ = v___x_2505_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2509_; 
v_reuseFailAlloc_2509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2509_, 0, v_a_2503_);
v___x_2508_ = v_reuseFailAlloc_2509_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
return v___x_2508_;
}
}
}
}
else
{
lean_object* v_a_2511_; lean_object* v___x_2513_; uint8_t v_isShared_2514_; uint8_t v_isSharedCheck_2518_; 
lean_del_object(v___x_2480_);
lean_dec(v_snd_2478_);
lean_dec(v_fst_2477_);
v_a_2511_ = lean_ctor_get(v___x_2486_, 0);
v_isSharedCheck_2518_ = !lean_is_exclusive(v___x_2486_);
if (v_isSharedCheck_2518_ == 0)
{
v___x_2513_ = v___x_2486_;
v_isShared_2514_ = v_isSharedCheck_2518_;
goto v_resetjp_2512_;
}
else
{
lean_inc(v_a_2511_);
lean_dec(v___x_2486_);
v___x_2513_ = lean_box(0);
v_isShared_2514_ = v_isSharedCheck_2518_;
goto v_resetjp_2512_;
}
v_resetjp_2512_:
{
lean_object* v___x_2516_; 
if (v_isShared_2514_ == 0)
{
v___x_2516_ = v___x_2513_;
goto v_reusejp_2515_;
}
else
{
lean_object* v_reuseFailAlloc_2517_; 
v_reuseFailAlloc_2517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2517_, 0, v_a_2511_);
v___x_2516_ = v_reuseFailAlloc_2517_;
goto v_reusejp_2515_;
}
v_reusejp_2515_:
{
return v___x_2516_;
}
}
}
}
}
}
v___jp_2465_:
{
size_t v___x_2467_; size_t v___x_2468_; 
v___x_2467_ = ((size_t)1ULL);
v___x_2468_ = lean_usize_add(v_i_2458_, v___x_2467_);
v_i_2458_ = v___x_2468_;
v_b_2459_ = v_a_2466_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___boxed(lean_object* v_as_2520_, lean_object* v_sz_2521_, lean_object* v_i_2522_, lean_object* v_b_2523_, lean_object* v___y_2524_, lean_object* v___y_2525_, lean_object* v___y_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_){
_start:
{
size_t v_sz_boxed_2529_; size_t v_i_boxed_2530_; lean_object* v_res_2531_; 
v_sz_boxed_2529_ = lean_unbox_usize(v_sz_2521_);
lean_dec(v_sz_2521_);
v_i_boxed_2530_ = lean_unbox_usize(v_i_2522_);
lean_dec(v_i_2522_);
v_res_2531_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(v_as_2520_, v_sz_boxed_2529_, v_i_boxed_2530_, v_b_2523_, v___y_2524_, v___y_2525_, v___y_2526_, v___y_2527_);
lean_dec(v___y_2527_);
lean_dec_ref(v___y_2526_);
lean_dec(v___y_2525_);
lean_dec_ref(v___y_2524_);
lean_dec_ref(v_as_2520_);
return v_res_2531_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0(lean_object* v_hyp_2532_, lean_object* v_proof_2533_, lean_object* v_kept_2534_, lean_object* v_mvarId_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_){
_start:
{
lean_object* v___x_2541_; 
v___x_2541_ = l_Lean_FVarId_getType___redArg(v_hyp_2532_, v___y_2536_, v___y_2538_, v___y_2539_);
if (lean_ptr_tag(v___x_2541_) == 0)
{
lean_object* v_a_2542_; lean_object* v___x_2543_; lean_object* v_a_2544_; lean_object* v___x_2545_; size_t v_sz_2546_; size_t v___x_2547_; lean_object* v___x_2548_; 
v_a_2542_ = lean_ctor_get(v___x_2541_, 0);
lean_inc(v_a_2542_);
lean_dec_ref_known(v___x_2541_, 1);
v___x_2543_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v_a_2542_, v___y_2537_);
v_a_2544_ = lean_ctor_get(v___x_2543_, 0);
lean_inc(v_a_2544_);
lean_dec_ref(v___x_2543_);
v___x_2545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2545_, 0, v_proof_2533_);
lean_ctor_set(v___x_2545_, 1, v_a_2544_);
v_sz_2546_ = lean_array_size(v_kept_2534_);
v___x_2547_ = ((size_t)0ULL);
v___x_2548_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(v_kept_2534_, v_sz_2546_, v___x_2547_, v___x_2545_, v___y_2536_, v___y_2537_, v___y_2538_, v___y_2539_);
if (lean_ptr_tag(v___x_2548_) == 0)
{
lean_object* v_a_2549_; lean_object* v_fst_2550_; lean_object* v_snd_2551_; lean_object* v___x_2552_; 
v_a_2549_ = lean_ctor_get(v___x_2548_, 0);
lean_inc(v_a_2549_);
lean_dec_ref_known(v___x_2548_, 1);
v_fst_2550_ = lean_ctor_get(v_a_2549_, 0);
lean_inc(v_fst_2550_);
v_snd_2551_ = lean_ctor_get(v_a_2549_, 1);
lean_inc(v_snd_2551_);
lean_dec(v_a_2549_);
v___x_2552_ = l_Lean_Meta_mkGenDiseqFalseProof_x3f(v_fst_2550_, v_snd_2551_, v___y_2536_, v___y_2537_, v___y_2538_, v___y_2539_);
if (lean_ptr_tag(v___x_2552_) == 0)
{
lean_object* v_a_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2594_; 
v_a_2553_ = lean_ctor_get(v___x_2552_, 0);
v_isSharedCheck_2594_ = !lean_is_exclusive(v___x_2552_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2555_ = v___x_2552_;
v_isShared_2556_ = v_isSharedCheck_2594_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_a_2553_);
lean_dec(v___x_2552_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2594_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
if (lean_obj_tag(v_a_2553_) == 1)
{
lean_object* v_val_2557_; lean_object* v___x_2558_; 
lean_del_object(v___x_2555_);
v_val_2557_ = lean_ctor_get(v_a_2553_, 0);
lean_inc(v_val_2557_);
lean_dec_ref_known(v_a_2553_, 1);
lean_inc(v_mvarId_2535_);
v___x_2558_ = l_Lean_MVarId_getType(v_mvarId_2535_, v___y_2536_, v___y_2537_, v___y_2538_, v___y_2539_);
if (lean_ptr_tag(v___x_2558_) == 0)
{
lean_object* v_a_2559_; lean_object* v___x_2560_; 
v_a_2559_ = lean_ctor_get(v___x_2558_, 0);
lean_inc(v_a_2559_);
lean_dec_ref_known(v___x_2558_, 1);
v___x_2560_ = l_Lean_Meta_mkFalseElim(v_a_2559_, v_val_2557_, v___y_2536_, v___y_2537_, v___y_2538_, v___y_2539_);
if (lean_ptr_tag(v___x_2560_) == 0)
{
lean_object* v_a_2561_; lean_object* v___x_2562_; lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2571_; 
v_a_2561_ = lean_ctor_get(v___x_2560_, 0);
lean_inc(v_a_2561_);
lean_dec_ref_known(v___x_2560_, 1);
v___x_2562_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2535_, v_a_2561_, v___y_2537_);
v_isSharedCheck_2571_ = !lean_is_exclusive(v___x_2562_);
if (v_isSharedCheck_2571_ == 0)
{
lean_object* v_unused_2572_; 
v_unused_2572_ = lean_ctor_get(v___x_2562_, 0);
lean_dec(v_unused_2572_);
v___x_2564_ = v___x_2562_;
v_isShared_2565_ = v_isSharedCheck_2571_;
goto v_resetjp_2563_;
}
else
{
lean_dec(v___x_2562_);
v___x_2564_ = lean_box(0);
v_isShared_2565_ = v_isSharedCheck_2571_;
goto v_resetjp_2563_;
}
v_resetjp_2563_:
{
uint8_t v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2569_; 
v___x_2566_ = 1;
v___x_2567_ = lean_box(v___x_2566_);
if (v_isShared_2565_ == 0)
{
lean_ctor_set(v___x_2564_, 0, v___x_2567_);
v___x_2569_ = v___x_2564_;
goto v_reusejp_2568_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v___x_2567_);
v___x_2569_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2568_;
}
v_reusejp_2568_:
{
return v___x_2569_;
}
}
}
else
{
lean_object* v_a_2573_; lean_object* v___x_2575_; uint8_t v_isShared_2576_; uint8_t v_isSharedCheck_2580_; 
lean_dec(v_mvarId_2535_);
v_a_2573_ = lean_ctor_get(v___x_2560_, 0);
v_isSharedCheck_2580_ = !lean_is_exclusive(v___x_2560_);
if (v_isSharedCheck_2580_ == 0)
{
v___x_2575_ = v___x_2560_;
v_isShared_2576_ = v_isSharedCheck_2580_;
goto v_resetjp_2574_;
}
else
{
lean_inc(v_a_2573_);
lean_dec(v___x_2560_);
v___x_2575_ = lean_box(0);
v_isShared_2576_ = v_isSharedCheck_2580_;
goto v_resetjp_2574_;
}
v_resetjp_2574_:
{
lean_object* v___x_2578_; 
if (v_isShared_2576_ == 0)
{
v___x_2578_ = v___x_2575_;
goto v_reusejp_2577_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v_a_2573_);
v___x_2578_ = v_reuseFailAlloc_2579_;
goto v_reusejp_2577_;
}
v_reusejp_2577_:
{
return v___x_2578_;
}
}
}
}
else
{
lean_object* v_a_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2588_; 
lean_dec(v_val_2557_);
lean_dec(v_mvarId_2535_);
v_a_2581_ = lean_ctor_get(v___x_2558_, 0);
v_isSharedCheck_2588_ = !lean_is_exclusive(v___x_2558_);
if (v_isSharedCheck_2588_ == 0)
{
v___x_2583_ = v___x_2558_;
v_isShared_2584_ = v_isSharedCheck_2588_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_a_2581_);
lean_dec(v___x_2558_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2588_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
lean_object* v___x_2586_; 
if (v_isShared_2584_ == 0)
{
v___x_2586_ = v___x_2583_;
goto v_reusejp_2585_;
}
else
{
lean_object* v_reuseFailAlloc_2587_; 
v_reuseFailAlloc_2587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2587_, 0, v_a_2581_);
v___x_2586_ = v_reuseFailAlloc_2587_;
goto v_reusejp_2585_;
}
v_reusejp_2585_:
{
return v___x_2586_;
}
}
}
}
else
{
uint8_t v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2592_; 
lean_dec(v_a_2553_);
lean_dec(v_mvarId_2535_);
v___x_2589_ = 0;
v___x_2590_ = lean_box(v___x_2589_);
if (v_isShared_2556_ == 0)
{
lean_ctor_set(v___x_2555_, 0, v___x_2590_);
v___x_2592_ = v___x_2555_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v___x_2590_);
v___x_2592_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
return v___x_2592_;
}
}
}
}
else
{
lean_object* v_a_2595_; lean_object* v___x_2597_; uint8_t v_isShared_2598_; uint8_t v_isSharedCheck_2602_; 
lean_dec(v_mvarId_2535_);
v_a_2595_ = lean_ctor_get(v___x_2552_, 0);
v_isSharedCheck_2602_ = !lean_is_exclusive(v___x_2552_);
if (v_isSharedCheck_2602_ == 0)
{
v___x_2597_ = v___x_2552_;
v_isShared_2598_ = v_isSharedCheck_2602_;
goto v_resetjp_2596_;
}
else
{
lean_inc(v_a_2595_);
lean_dec(v___x_2552_);
v___x_2597_ = lean_box(0);
v_isShared_2598_ = v_isSharedCheck_2602_;
goto v_resetjp_2596_;
}
v_resetjp_2596_:
{
lean_object* v___x_2600_; 
if (v_isShared_2598_ == 0)
{
v___x_2600_ = v___x_2597_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2601_; 
v_reuseFailAlloc_2601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2601_, 0, v_a_2595_);
v___x_2600_ = v_reuseFailAlloc_2601_;
goto v_reusejp_2599_;
}
v_reusejp_2599_:
{
return v___x_2600_;
}
}
}
}
else
{
lean_object* v_a_2603_; lean_object* v___x_2605_; uint8_t v_isShared_2606_; uint8_t v_isSharedCheck_2610_; 
lean_dec(v_mvarId_2535_);
v_a_2603_ = lean_ctor_get(v___x_2548_, 0);
v_isSharedCheck_2610_ = !lean_is_exclusive(v___x_2548_);
if (v_isSharedCheck_2610_ == 0)
{
v___x_2605_ = v___x_2548_;
v_isShared_2606_ = v_isSharedCheck_2610_;
goto v_resetjp_2604_;
}
else
{
lean_inc(v_a_2603_);
lean_dec(v___x_2548_);
v___x_2605_ = lean_box(0);
v_isShared_2606_ = v_isSharedCheck_2610_;
goto v_resetjp_2604_;
}
v_resetjp_2604_:
{
lean_object* v___x_2608_; 
if (v_isShared_2606_ == 0)
{
v___x_2608_ = v___x_2605_;
goto v_reusejp_2607_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v_a_2603_);
v___x_2608_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2607_;
}
v_reusejp_2607_:
{
return v___x_2608_;
}
}
}
}
else
{
lean_object* v_a_2611_; lean_object* v___x_2613_; uint8_t v_isShared_2614_; uint8_t v_isSharedCheck_2618_; 
lean_dec(v_mvarId_2535_);
lean_dec_ref(v_proof_2533_);
v_a_2611_ = lean_ctor_get(v___x_2541_, 0);
v_isSharedCheck_2618_ = !lean_is_exclusive(v___x_2541_);
if (v_isSharedCheck_2618_ == 0)
{
v___x_2613_ = v___x_2541_;
v_isShared_2614_ = v_isSharedCheck_2618_;
goto v_resetjp_2612_;
}
else
{
lean_inc(v_a_2611_);
lean_dec(v___x_2541_);
v___x_2613_ = lean_box(0);
v_isShared_2614_ = v_isSharedCheck_2618_;
goto v_resetjp_2612_;
}
v_resetjp_2612_:
{
lean_object* v___x_2616_; 
if (v_isShared_2614_ == 0)
{
v___x_2616_ = v___x_2613_;
goto v_reusejp_2615_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v_a_2611_);
v___x_2616_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2615_;
}
v_reusejp_2615_:
{
return v___x_2616_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0___boxed(lean_object* v_hyp_2619_, lean_object* v_proof_2620_, lean_object* v_kept_2621_, lean_object* v_mvarId_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_){
_start:
{
lean_object* v_res_2628_; 
v_res_2628_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0(v_hyp_2619_, v_proof_2620_, v_kept_2621_, v_mvarId_2622_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_);
lean_dec(v___y_2626_);
lean_dec_ref(v___y_2625_);
lean_dec(v___y_2624_);
lean_dec_ref(v___y_2623_);
lean_dec_ref(v_kept_2621_);
return v_res_2628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(lean_object* v_mvarId_2629_, lean_object* v_kept_2630_, lean_object* v_hyp_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_){
_start:
{
lean_object* v_proof_2637_; lean_object* v___f_2638_; lean_object* v___x_2639_; 
lean_inc(v_hyp_2631_);
v_proof_2637_ = l_Lean_mkFVar(v_hyp_2631_);
lean_inc(v_mvarId_2629_);
v___f_2638_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2638_, 0, v_hyp_2631_);
lean_closure_set(v___f_2638_, 1, v_proof_2637_);
lean_closure_set(v___f_2638_, 2, v_kept_2630_);
lean_closure_set(v___f_2638_, 3, v_mvarId_2629_);
v___x_2639_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2629_, v___f_2638_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_);
return v___x_2639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___boxed(lean_object* v_mvarId_2640_, lean_object* v_kept_2641_, lean_object* v_hyp_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_, lean_object* v_a_2647_){
_start:
{
lean_object* v_res_2648_; 
v_res_2648_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(v_mvarId_2640_, v_kept_2641_, v_hyp_2642_, v_a_2643_, v_a_2644_, v_a_2645_, v_a_2646_);
lean_dec(v_a_2646_);
lean_dec_ref(v_a_2645_);
lean_dec(v_a_2644_);
lean_dec_ref(v_a_2643_);
return v_res_2648_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1(lean_object* v_mvarId_2649_, lean_object* v_val_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_){
_start:
{
lean_object* v___x_2656_; 
v___x_2656_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2649_, v_val_2650_, v___y_2652_);
return v___x_2656_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___boxed(lean_object* v_mvarId_2657_, lean_object* v_val_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_){
_start:
{
lean_object* v_res_2664_; 
v_res_2664_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1(v_mvarId_2657_, v_val_2658_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_);
lean_dec(v___y_2662_);
lean_dec_ref(v___y_2661_);
lean_dec(v___y_2660_);
lean_dec_ref(v___y_2659_);
return v_res_2664_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1(lean_object* v_00_u03b2_2665_, lean_object* v_x_2666_, lean_object* v_x_2667_, lean_object* v_x_2668_){
_start:
{
lean_object* v___x_2669_; 
v___x_2669_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(v_x_2666_, v_x_2667_, v_x_2668_);
return v___x_2669_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_2670_, lean_object* v_x_2671_, size_t v_x_2672_, size_t v_x_2673_, lean_object* v_x_2674_, lean_object* v_x_2675_){
_start:
{
lean_object* v___x_2676_; 
v___x_2676_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2671_, v_x_2672_, v_x_2673_, v_x_2674_, v_x_2675_);
return v___x_2676_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2677_, lean_object* v_x_2678_, lean_object* v_x_2679_, lean_object* v_x_2680_, lean_object* v_x_2681_, lean_object* v_x_2682_){
_start:
{
size_t v_x_2831__boxed_2683_; size_t v_x_2832__boxed_2684_; lean_object* v_res_2685_; 
v_x_2831__boxed_2683_ = lean_unbox_usize(v_x_2679_);
lean_dec(v_x_2679_);
v_x_2832__boxed_2684_ = lean_unbox_usize(v_x_2680_);
lean_dec(v_x_2680_);
v_res_2685_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3(v_00_u03b2_2677_, v_x_2678_, v_x_2831__boxed_2683_, v_x_2832__boxed_2684_, v_x_2681_, v_x_2682_);
return v_res_2685_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_2686_, lean_object* v_n_2687_, lean_object* v_k_2688_, lean_object* v_v_2689_){
_start:
{
lean_object* v___x_2690_; 
v___x_2690_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(v_n_2687_, v_k_2688_, v_v_2689_);
return v___x_2690_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_2691_, size_t v_depth_2692_, lean_object* v_keys_2693_, lean_object* v_vals_2694_, lean_object* v_heq_2695_, lean_object* v_i_2696_, lean_object* v_entries_2697_){
_start:
{
lean_object* v___x_2698_; 
v___x_2698_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_2692_, v_keys_2693_, v_vals_2694_, v_i_2696_, v_entries_2697_);
return v___x_2698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b2_2699_, lean_object* v_depth_2700_, lean_object* v_keys_2701_, lean_object* v_vals_2702_, lean_object* v_heq_2703_, lean_object* v_i_2704_, lean_object* v_entries_2705_){
_start:
{
size_t v_depth_boxed_2706_; lean_object* v_res_2707_; 
v_depth_boxed_2706_ = lean_unbox_usize(v_depth_2700_);
lean_dec(v_depth_2700_);
v_res_2707_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5(v_00_u03b2_2699_, v_depth_boxed_2706_, v_keys_2701_, v_vals_2702_, v_heq_2703_, v_i_2704_, v_entries_2705_);
lean_dec_ref(v_vals_2702_);
lean_dec_ref(v_keys_2701_);
return v_res_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_2708_, lean_object* v_x_2709_, lean_object* v_x_2710_, lean_object* v_x_2711_, lean_object* v_x_2712_){
_start:
{
lean_object* v___x_2713_; 
v___x_2713_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_x_2709_, v_x_2710_, v_x_2711_, v_x_2712_);
return v___x_2713_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(lean_object* v___x_2714_, lean_object* v___x_2715_, lean_object* v_lhs_2716_, lean_object* v_rhs_2717_, lean_object* v_type_2718_){
_start:
{
lean_object* v___x_2719_; lean_object* v___x_2720_; 
v___x_2719_ = l_Lean_mkConst(v___x_2714_, v___x_2715_);
v___x_2720_ = l_Lean_mkApp3(v___x_2719_, v_type_2718_, v_lhs_2716_, v_rhs_2717_);
return v___x_2720_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2(void){
_start:
{
lean_object* v___x_2725_; lean_object* v___x_2726_; 
v___x_2725_ = lean_unsigned_to_nat(0u);
v___x_2726_ = l_Lean_mkBVar(v___x_2725_);
return v___x_2726_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; 
v___x_2727_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2);
v___x_2728_ = lean_unsigned_to_nat(1u);
v___x_2729_ = lean_mk_empty_array_with_capacity(v___x_2728_);
v___x_2730_ = lean_array_push(v___x_2729_, v___x_2727_);
return v___x_2730_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1(lean_object* v_mvarId_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_){
_start:
{
lean_object* v___x_2752_; 
lean_inc(v_mvarId_2737_);
v___x_2752_ = l_Lean_MVarId_getType(v_mvarId_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2752_) == 0)
{
lean_object* v_a_2753_; lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_3002_; 
v_a_2753_ = lean_ctor_get(v___x_2752_, 0);
v_isSharedCheck_3002_ = !lean_is_exclusive(v___x_2752_);
if (v_isSharedCheck_3002_ == 0)
{
v___x_2755_ = v___x_2752_;
v_isShared_2756_ = v_isSharedCheck_3002_;
goto v_resetjp_2754_;
}
else
{
lean_inc(v_a_2753_);
lean_dec(v___x_2752_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_3002_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
lean_object* v___x_2762_; lean_object* v___x_2763_; uint8_t v___x_2764_; 
v___x_2762_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_2763_ = lean_unsigned_to_nat(3u);
v___x_2764_ = l_Lean_Expr_isAppOfArity(v_a_2753_, v___x_2762_, v___x_2763_);
if (v___x_2764_ == 0)
{
lean_object* v___x_2765_; lean_object* v___x_2766_; 
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
v___x_2765_ = lean_box(0);
v___x_2766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2766_, 0, v___x_2765_);
return v___x_2766_;
}
else
{
lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; uint8_t v___x_2770_; 
v___x_2767_ = l_Lean_Expr_appFn_x21(v_a_2753_);
v___x_2768_ = l_Lean_Expr_appArg_x21(v___x_2767_);
lean_dec_ref(v___x_2767_);
v___x_2769_ = l_Lean_Expr_cleanupAnnotations(v___x_2768_);
lean_dec_ref(v___x_2768_);
v___x_2770_ = l_Lean_Expr_isApp(v___x_2769_);
if (v___x_2770_ == 0)
{
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2749_;
}
else
{
lean_object* v___x_2771_; uint8_t v___x_2772_; 
v___x_2771_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2769_);
v___x_2772_ = l_Lean_Expr_isApp(v___x_2771_);
if (v___x_2772_ == 0)
{
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2749_;
}
else
{
lean_object* v___x_2773_; uint8_t v___x_2774_; 
v___x_2773_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2771_);
v___x_2774_ = l_Lean_Expr_isApp(v___x_2773_);
if (v___x_2774_ == 0)
{
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2749_;
}
else
{
lean_object* v___x_2775_; uint8_t v___x_2776_; 
v___x_2775_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2773_);
v___x_2776_ = l_Lean_Expr_isApp(v___x_2775_);
if (v___x_2776_ == 0)
{
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2749_;
}
else
{
lean_object* v___x_2777_; uint8_t v___x_2778_; 
v___x_2777_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2775_);
v___x_2778_ = l_Lean_Expr_isApp(v___x_2777_);
if (v___x_2778_ == 0)
{
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2749_;
}
else
{
lean_object* v___x_2779_; lean_object* v___x_2780_; uint8_t v___x_2781_; 
v___x_2779_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2777_);
v___x_2780_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__1));
v___x_2781_ = l_Lean_Expr_isConstOf(v___x_2779_, v___x_2780_);
if (v___x_2781_ == 0)
{
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2749_;
}
else
{
lean_object* v_arg_2782_; lean_object* v___x_2783_; uint8_t v___x_2784_; 
v_arg_2782_ = lean_ctor_get(v___x_2775_, 1);
lean_inc_ref(v_arg_2782_);
lean_dec_ref(v___x_2775_);
v___x_2783_ = l_Lean_Expr_cleanupAnnotations(v_arg_2782_);
v___x_2784_ = l_Lean_Expr_isApp(v___x_2783_);
if (v___x_2784_ == 0)
{
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2746_;
}
else
{
lean_object* v___x_2785_; uint8_t v___x_2786_; 
v___x_2785_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2783_);
v___x_2786_ = l_Lean_Expr_isApp(v___x_2785_);
if (v___x_2786_ == 0)
{
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2746_;
}
else
{
lean_object* v___x_2787_; uint8_t v___x_2788_; 
v___x_2787_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2785_);
v___x_2788_ = l_Lean_Expr_isApp(v___x_2787_);
if (v___x_2788_ == 0)
{
lean_dec_ref(v___x_2787_);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2746_;
}
else
{
lean_object* v___x_2789_; uint8_t v___x_2790_; 
v___x_2789_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2787_);
v___x_2790_ = l_Lean_Expr_isConstOf(v___x_2789_, v___x_2762_);
if (v___x_2790_ == 0)
{
lean_dec_ref(v___x_2789_);
lean_dec_ref(v___x_2787_);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2746_;
}
else
{
lean_object* v_arg_2791_; 
v_arg_2791_ = lean_ctor_get(v___x_2785_, 1);
lean_inc_ref(v_arg_2791_);
lean_dec_ref(v___x_2785_);
if (lean_ptr_tag(v_arg_2791_) == 1)
{
lean_object* v_fvarId_2792_; lean_object* v_arg_2793_; uint8_t v___x_2794_; 
v_fvarId_2792_ = lean_ctor_get(v_arg_2791_, 0);
lean_inc(v_fvarId_2792_);
v_arg_2793_ = lean_ctor_get(v___x_2783_, 1);
lean_inc_ref(v_arg_2793_);
lean_dec_ref(v___x_2783_);
v___x_2794_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(v_arg_2793_);
if (v___x_2794_ == 0)
{
lean_object* v___x_2795_; lean_object* v___x_2796_; 
lean_dec_ref(v_arg_2793_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec(v_fvarId_2792_);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v___x_2787_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
v___x_2795_ = lean_box(0);
v___x_2796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2795_);
return v___x_2796_;
}
else
{
lean_object* v_arg_2797_; lean_object* v___x_2798_; uint8_t v___x_2799_; 
v_arg_2797_ = lean_ctor_get(v___x_2771_, 1);
lean_inc_ref(v_arg_2797_);
lean_dec_ref(v___x_2771_);
v___x_2798_ = l_Lean_Expr_cleanupAnnotations(v_arg_2797_);
lean_dec_ref(v_arg_2797_);
v___x_2799_ = l_Lean_Expr_isApp(v___x_2798_);
if (v___x_2799_ == 0)
{
lean_dec_ref(v___x_2798_);
lean_dec_ref(v_arg_2793_);
lean_dec(v_fvarId_2792_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v___x_2787_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2743_;
}
else
{
lean_object* v___x_2800_; uint8_t v___x_2801_; 
v___x_2800_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2798_);
v___x_2801_ = l_Lean_Expr_isApp(v___x_2800_);
if (v___x_2801_ == 0)
{
lean_dec_ref(v___x_2800_);
lean_dec_ref(v___x_2798_);
lean_dec_ref(v_arg_2793_);
lean_dec(v_fvarId_2792_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v___x_2787_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2743_;
}
else
{
lean_object* v___x_2802_; uint8_t v___x_2803_; 
v___x_2802_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2800_);
v___x_2803_ = l_Lean_Expr_isApp(v___x_2802_);
if (v___x_2803_ == 0)
{
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2800_);
lean_dec_ref(v___x_2798_);
lean_dec_ref(v_arg_2793_);
lean_dec(v_fvarId_2792_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v___x_2787_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2743_;
}
else
{
lean_object* v___x_2804_; uint8_t v___x_2805_; 
v___x_2804_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2802_);
v___x_2805_ = l_Lean_Expr_isApp(v___x_2804_);
if (v___x_2805_ == 0)
{
lean_dec_ref(v___x_2804_);
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2800_);
lean_dec_ref(v___x_2798_);
lean_dec_ref(v_arg_2793_);
lean_dec(v_fvarId_2792_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v___x_2787_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2743_;
}
else
{
lean_object* v___x_2806_; uint8_t v___x_2807_; 
v___x_2806_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2804_);
v___x_2807_ = l_Lean_Expr_isApp(v___x_2806_);
if (v___x_2807_ == 0)
{
lean_dec_ref(v___x_2806_);
lean_dec_ref(v___x_2804_);
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2800_);
lean_dec_ref(v___x_2798_);
lean_dec_ref(v_arg_2793_);
lean_dec(v_fvarId_2792_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v___x_2787_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2743_;
}
else
{
lean_object* v___x_2808_; lean_object* v___x_2809_; uint8_t v___x_2810_; 
v___x_2808_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2806_);
lean_dec_ref(v___x_2806_);
v___x_2809_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__1));
v___x_2810_ = l_Lean_Expr_isConstOf(v___x_2808_, v___x_2809_);
lean_dec_ref(v___x_2808_);
if (v___x_2810_ == 0)
{
lean_dec_ref(v___x_2804_);
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2800_);
lean_dec_ref(v___x_2798_);
lean_dec_ref(v_arg_2793_);
lean_dec(v_fvarId_2792_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v___x_2787_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2743_;
}
else
{
lean_object* v_arg_2811_; uint8_t v___x_2812_; 
v_arg_2811_ = lean_ctor_get(v___x_2804_, 1);
lean_inc_ref(v_arg_2811_);
lean_dec_ref(v___x_2804_);
v___x_2812_ = lean_expr_eqv(v_arg_2811_, v_arg_2793_);
lean_dec_ref(v_arg_2811_);
if (v___x_2812_ == 0)
{
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2800_);
lean_dec_ref(v___x_2798_);
lean_dec_ref(v_arg_2793_);
lean_dec(v_fvarId_2792_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v___x_2787_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2757_;
}
else
{
lean_object* v_arg_2813_; uint8_t v___x_2814_; 
v_arg_2813_ = lean_ctor_get(v___x_2798_, 1);
lean_inc_ref(v_arg_2813_);
lean_dec_ref(v___x_2798_);
v___x_2814_ = lean_expr_eqv(v_arg_2813_, v_arg_2791_);
lean_dec_ref(v_arg_2813_);
if (v___x_2814_ == 0)
{
lean_dec_ref(v___x_2802_);
lean_dec_ref(v___x_2800_);
lean_dec_ref(v_arg_2793_);
lean_dec(v_fvarId_2792_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v___x_2787_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
goto v___jp_2757_;
}
else
{
lean_object* v_arg_2815_; lean_object* v_arg_2816_; lean_object* v_arg_2817_; lean_object* v_arg_2818_; lean_object* v_arg_2819_; lean_object* v_arg_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; uint8_t v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; 
lean_del_object(v___x_2755_);
v_arg_2815_ = lean_ctor_get(v___x_2769_, 1);
lean_inc_ref(v_arg_2815_);
lean_dec_ref(v___x_2769_);
v_arg_2816_ = lean_ctor_get(v___x_2773_, 1);
lean_inc_ref(v_arg_2816_);
lean_dec_ref(v___x_2773_);
v_arg_2817_ = lean_ctor_get(v___x_2777_, 1);
lean_inc_ref(v_arg_2817_);
lean_dec_ref(v___x_2777_);
v_arg_2818_ = lean_ctor_get(v___x_2787_, 1);
lean_inc_ref_n(v_arg_2818_, 2);
lean_dec_ref(v___x_2787_);
v_arg_2819_ = lean_ctor_get(v___x_2800_, 1);
lean_inc_ref(v_arg_2819_);
lean_dec_ref(v___x_2800_);
v_arg_2820_ = lean_ctor_get(v___x_2802_, 1);
lean_inc_ref(v_arg_2820_);
lean_dec_ref(v___x_2802_);
v___x_2821_ = l_Lean_Expr_appArg_x21(v_a_2753_);
lean_dec(v_a_2753_);
v___x_2822_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1));
v___x_2823_ = 0;
v___x_2824_ = lean_unsigned_to_nat(1u);
v___x_2825_ = lean_mk_empty_array_with_capacity(v___x_2824_);
lean_inc_ref(v_arg_2791_);
lean_inc_ref(v___x_2825_);
v___x_2826_ = lean_array_push(v___x_2825_, v_arg_2791_);
v___x_2827_ = lean_expr_abstract(v___x_2821_, v___x_2826_);
lean_dec_ref(v___x_2826_);
v___x_2828_ = l_Lean_mkLambda(v___x_2822_, v___x_2823_, v_arg_2818_, v___x_2827_);
lean_inc_ref(v___x_2828_);
v___x_2829_ = l_Lean_Meta_isTypeCorrect(v___x_2828_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2829_) == 0)
{
lean_object* v_a_2830_; lean_object* v___x_2832_; uint8_t v_isShared_2833_; uint8_t v_isSharedCheck_2991_; 
v_a_2830_ = lean_ctor_get(v___x_2829_, 0);
v_isSharedCheck_2991_ = !lean_is_exclusive(v___x_2829_);
if (v_isSharedCheck_2991_ == 0)
{
v___x_2832_ = v___x_2829_;
v_isShared_2833_ = v_isSharedCheck_2991_;
goto v_resetjp_2831_;
}
else
{
lean_inc(v_a_2830_);
lean_dec(v___x_2829_);
v___x_2832_ = lean_box(0);
v_isShared_2833_ = v_isSharedCheck_2991_;
goto v_resetjp_2831_;
}
v_resetjp_2831_:
{
uint8_t v___x_2834_; 
v___x_2834_ = lean_unbox(v_a_2830_);
lean_dec(v_a_2830_);
if (v___x_2834_ == 0)
{
lean_object* v___x_2835_; lean_object* v___x_2837_; 
lean_dec_ref(v___x_2828_);
lean_dec_ref(v___x_2825_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v_arg_2820_);
lean_dec_ref(v_arg_2819_);
lean_dec_ref(v_arg_2818_);
lean_dec_ref(v_arg_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec(v_fvarId_2792_);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec(v_mvarId_2737_);
v___x_2835_ = lean_box(0);
if (v_isShared_2833_ == 0)
{
lean_ctor_set(v___x_2832_, 0, v___x_2835_);
v___x_2837_ = v___x_2832_;
goto v_reusejp_2836_;
}
else
{
lean_object* v_reuseFailAlloc_2838_; 
v_reuseFailAlloc_2838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2838_, 0, v___x_2835_);
v___x_2837_ = v_reuseFailAlloc_2838_;
goto v_reusejp_2836_;
}
v_reusejp_2836_:
{
return v___x_2837_;
}
}
else
{
lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; 
lean_del_object(v___x_2832_);
v___x_2839_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3);
lean_inc_ref(v_arg_2820_);
v___x_2840_ = l_Lean_Expr_beta(v_arg_2820_, v___x_2839_);
lean_inc_ref(v_arg_2818_);
v___x_2841_ = l_Lean_mkForall(v___x_2822_, v___x_2823_, v_arg_2818_, v___x_2840_);
lean_inc_ref(v___x_2828_);
v___x_2842_ = lean_infer_type(v___x_2828_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2842_) == 0)
{
lean_object* v_a_2843_; lean_object* v___x_2844_; 
v_a_2843_ = lean_ctor_get(v___x_2842_, 0);
lean_inc(v_a_2843_);
lean_dec_ref_known(v___x_2842_, 1);
v___x_2844_ = l_Lean_Meta_isExprDefEq(v_a_2843_, v___x_2841_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2844_) == 0)
{
lean_object* v_a_2845_; lean_object* v___x_2847_; uint8_t v_isShared_2848_; uint8_t v_isSharedCheck_2974_; 
v_a_2845_ = lean_ctor_get(v___x_2844_, 0);
v_isSharedCheck_2974_ = !lean_is_exclusive(v___x_2844_);
if (v_isSharedCheck_2974_ == 0)
{
v___x_2847_ = v___x_2844_;
v_isShared_2848_ = v_isSharedCheck_2974_;
goto v_resetjp_2846_;
}
else
{
lean_inc(v_a_2845_);
lean_dec(v___x_2844_);
v___x_2847_ = lean_box(0);
v_isShared_2848_ = v_isSharedCheck_2974_;
goto v_resetjp_2846_;
}
v_resetjp_2846_:
{
uint8_t v___x_2849_; 
v___x_2849_ = lean_unbox(v_a_2845_);
lean_dec(v_a_2845_);
if (v___x_2849_ == 0)
{
lean_object* v___x_2850_; lean_object* v___x_2852_; 
lean_dec_ref(v___x_2828_);
lean_dec_ref(v___x_2825_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v_arg_2820_);
lean_dec_ref(v_arg_2819_);
lean_dec_ref(v_arg_2818_);
lean_dec_ref(v_arg_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec(v_fvarId_2792_);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec(v_mvarId_2737_);
v___x_2850_ = lean_box(0);
if (v_isShared_2848_ == 0)
{
lean_ctor_set(v___x_2847_, 0, v___x_2850_);
v___x_2852_ = v___x_2847_;
goto v_reusejp_2851_;
}
else
{
lean_object* v_reuseFailAlloc_2853_; 
v_reuseFailAlloc_2853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2853_, 0, v___x_2850_);
v___x_2852_ = v_reuseFailAlloc_2853_;
goto v_reusejp_2851_;
}
v_reusejp_2851_:
{
return v___x_2852_;
}
}
else
{
lean_object* v___x_2854_; lean_object* v___x_2855_; 
lean_del_object(v___x_2847_);
v___x_2854_ = l_Lean_Expr_constLevels_x21(v___x_2779_);
lean_dec_ref(v___x_2779_);
lean_inc(v_mvarId_2737_);
v___x_2855_ = l_Lean_MVarId_getTag(v_mvarId_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2855_) == 0)
{
lean_object* v_a_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; 
v_a_2856_ = lean_ctor_get(v___x_2855_, 0);
lean_inc(v_a_2856_);
lean_dec_ref_known(v___x_2855_, 1);
lean_inc_ref(v_arg_2791_);
v___x_2857_ = l_Lean_Expr_replaceFVar(v___x_2821_, v_arg_2791_, v_arg_2793_);
lean_inc_ref(v_arg_2793_);
v___x_2858_ = lean_array_push(v___x_2825_, v_arg_2793_);
lean_inc_ref(v_arg_2820_);
v___x_2859_ = l_Lean_Expr_beta(v_arg_2820_, v___x_2858_);
lean_inc_ref(v_arg_2819_);
lean_inc(v___x_2854_);
v___x_2860_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(v___x_2762_, v___x_2854_, v_arg_2819_, v___x_2857_, v___x_2859_);
lean_inc_ref(v_arg_2782_);
v___x_2861_ = l_Lean_mkArrow(v_arg_2782_, v___x_2860_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2861_) == 0)
{
lean_object* v_a_2862_; lean_object* v___x_2863_; 
v_a_2862_ = lean_ctor_get(v___x_2861_, 0);
lean_inc(v_a_2862_);
lean_dec_ref_known(v___x_2861_, 1);
lean_inc(v_a_2856_);
v___x_2863_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_2862_, v_a_2856_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2863_) == 0)
{
lean_object* v_a_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; 
v_a_2864_ = lean_ctor_get(v___x_2863_, 0);
lean_inc(v_a_2864_);
lean_dec_ref_known(v___x_2863_, 1);
v___x_2865_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__5));
v___x_2866_ = l_Lean_mkNot(v_arg_2782_);
lean_inc_ref(v_arg_2815_);
v___x_2867_ = l_Lean_Expr_beta(v_arg_2815_, v___x_2839_);
lean_inc(v___x_2854_);
v___x_2868_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(v___x_2762_, v___x_2854_, v___x_2867_, v___x_2821_, v_arg_2817_);
v___x_2869_ = l_Lean_mkForall(v___x_2865_, v___x_2823_, v___x_2866_, v___x_2868_);
v___x_2870_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_2869_, v_a_2856_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2870_) == 0)
{
lean_object* v_a_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2891_; uint8_t v_isShared_2892_; uint8_t v_isSharedCheck_2940_; 
v_a_2871_ = lean_ctor_get(v___x_2870_, 0);
lean_inc_n(v_a_2871_, 2);
lean_dec_ref_known(v___x_2870_, 1);
v___x_2872_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__7));
v___x_2873_ = l_Lean_Expr_constLevels_x21(v___x_2789_);
lean_dec_ref(v___x_2789_);
v___x_2874_ = l_List_appendTR___redArg(v___x_2873_, v___x_2854_);
v___x_2875_ = l_Lean_mkConst(v___x_2872_, v___x_2874_);
v___x_2876_ = lean_unsigned_to_nat(10u);
v___x_2877_ = lean_mk_empty_array_with_capacity(v___x_2876_);
v___x_2878_ = lean_array_push(v___x_2877_, v_arg_2818_);
lean_inc_ref(v_arg_2793_);
v___x_2879_ = lean_array_push(v___x_2878_, v_arg_2793_);
v___x_2880_ = lean_array_push(v___x_2879_, v_arg_2791_);
v___x_2881_ = lean_array_push(v___x_2880_, v_arg_2816_);
v___x_2882_ = lean_array_push(v___x_2881_, v_arg_2820_);
v___x_2883_ = lean_array_push(v___x_2882_, v_arg_2819_);
v___x_2884_ = lean_array_push(v___x_2883_, v_arg_2815_);
v___x_2885_ = lean_array_push(v___x_2884_, v___x_2828_);
lean_inc(v_a_2864_);
v___x_2886_ = lean_array_push(v___x_2885_, v_a_2864_);
v___x_2887_ = lean_array_push(v___x_2886_, v_a_2871_);
v___x_2888_ = l_Lean_mkAppN(v___x_2875_, v___x_2887_);
lean_dec_ref(v___x_2887_);
v___x_2889_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2737_, v___x_2888_, v___y_2739_);
v_isSharedCheck_2940_ = !lean_is_exclusive(v___x_2889_);
if (v_isSharedCheck_2940_ == 0)
{
lean_object* v_unused_2941_; 
v_unused_2941_ = lean_ctor_get(v___x_2889_, 0);
lean_dec(v_unused_2941_);
v___x_2891_ = v___x_2889_;
v_isShared_2892_ = v_isSharedCheck_2940_;
goto v_resetjp_2890_;
}
else
{
lean_dec(v___x_2889_);
v___x_2891_ = lean_box(0);
v_isShared_2892_ = v_isSharedCheck_2940_;
goto v_resetjp_2890_;
}
v_resetjp_2890_:
{
lean_object* v___x_2893_; uint8_t v___x_2894_; lean_object* v___x_2895_; 
v___x_2893_ = l_Lean_Expr_mvarId_x21(v_a_2864_);
lean_dec(v_a_2864_);
v___x_2894_ = 0;
v___x_2895_ = l_Lean_Meta_intro1Core(v___x_2893_, v___x_2894_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2895_) == 0)
{
lean_object* v_a_2896_; lean_object* v_fst_2897_; lean_object* v_snd_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; 
v_a_2896_ = lean_ctor_get(v___x_2895_, 0);
lean_inc(v_a_2896_);
lean_dec_ref_known(v___x_2895_, 1);
v_fst_2897_ = lean_ctor_get(v_a_2896_, 0);
lean_inc(v_fst_2897_);
v_snd_2898_ = lean_ctor_get(v_a_2896_, 1);
lean_inc(v_snd_2898_);
lean_dec(v_a_2896_);
v___x_2899_ = l_Lean_Expr_mvarId_x21(v_a_2871_);
lean_dec(v_a_2871_);
v___x_2900_ = l_Lean_Meta_intro1Core(v___x_2899_, v___x_2894_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2900_) == 0)
{
lean_object* v_a_2901_; lean_object* v_snd_2902_; lean_object* v___x_2903_; 
v_a_2901_ = lean_ctor_get(v___x_2900_, 0);
lean_inc(v_a_2901_);
lean_dec_ref_known(v___x_2900_, 1);
v_snd_2902_ = lean_ctor_get(v_a_2901_, 1);
lean_inc(v_snd_2902_);
lean_dec(v_a_2901_);
lean_inc_ref(v_arg_2793_);
v___x_2903_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(v_fvarId_2792_, v_arg_2793_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
if (lean_ptr_tag(v___x_2903_) == 0)
{
lean_object* v_a_2904_; lean_object* v___x_2906_; uint8_t v_isShared_2907_; uint8_t v_isSharedCheck_2915_; 
v_a_2904_ = lean_ctor_get(v___x_2903_, 0);
v_isSharedCheck_2915_ = !lean_is_exclusive(v___x_2903_);
if (v_isSharedCheck_2915_ == 0)
{
v___x_2906_ = v___x_2903_;
v_isShared_2907_ = v_isSharedCheck_2915_;
goto v_resetjp_2905_;
}
else
{
lean_inc(v_a_2904_);
lean_dec(v___x_2903_);
v___x_2906_ = lean_box(0);
v_isShared_2907_ = v_isSharedCheck_2915_;
goto v_resetjp_2905_;
}
v_resetjp_2905_:
{
lean_object* v___x_2908_; lean_object* v___x_2910_; 
v___x_2908_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2908_, 0, v_a_2904_);
lean_ctor_set(v___x_2908_, 1, v_arg_2793_);
lean_ctor_set(v___x_2908_, 2, v_snd_2898_);
lean_ctor_set(v___x_2908_, 3, v_fst_2897_);
lean_ctor_set(v___x_2908_, 4, v_snd_2902_);
if (v_isShared_2892_ == 0)
{
lean_ctor_set_tag(v___x_2891_, 1);
lean_ctor_set(v___x_2891_, 0, v___x_2908_);
v___x_2910_ = v___x_2891_;
goto v_reusejp_2909_;
}
else
{
lean_object* v_reuseFailAlloc_2914_; 
v_reuseFailAlloc_2914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2914_, 0, v___x_2908_);
v___x_2910_ = v_reuseFailAlloc_2914_;
goto v_reusejp_2909_;
}
v_reusejp_2909_:
{
lean_object* v___x_2912_; 
if (v_isShared_2907_ == 0)
{
lean_ctor_set(v___x_2906_, 0, v___x_2910_);
v___x_2912_ = v___x_2906_;
goto v_reusejp_2911_;
}
else
{
lean_object* v_reuseFailAlloc_2913_; 
v_reuseFailAlloc_2913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2913_, 0, v___x_2910_);
v___x_2912_ = v_reuseFailAlloc_2913_;
goto v_reusejp_2911_;
}
v_reusejp_2911_:
{
return v___x_2912_;
}
}
}
}
else
{
lean_object* v_a_2916_; lean_object* v___x_2918_; uint8_t v_isShared_2919_; uint8_t v_isSharedCheck_2923_; 
lean_dec(v_snd_2902_);
lean_dec(v_snd_2898_);
lean_dec(v_fst_2897_);
lean_del_object(v___x_2891_);
lean_dec_ref(v_arg_2793_);
v_a_2916_ = lean_ctor_get(v___x_2903_, 0);
v_isSharedCheck_2923_ = !lean_is_exclusive(v___x_2903_);
if (v_isSharedCheck_2923_ == 0)
{
v___x_2918_ = v___x_2903_;
v_isShared_2919_ = v_isSharedCheck_2923_;
goto v_resetjp_2917_;
}
else
{
lean_inc(v_a_2916_);
lean_dec(v___x_2903_);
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
lean_dec(v_snd_2898_);
lean_dec(v_fst_2897_);
lean_del_object(v___x_2891_);
lean_dec_ref(v_arg_2793_);
lean_dec(v_fvarId_2792_);
v_a_2924_ = lean_ctor_get(v___x_2900_, 0);
v_isSharedCheck_2931_ = !lean_is_exclusive(v___x_2900_);
if (v_isSharedCheck_2931_ == 0)
{
v___x_2926_ = v___x_2900_;
v_isShared_2927_ = v_isSharedCheck_2931_;
goto v_resetjp_2925_;
}
else
{
lean_inc(v_a_2924_);
lean_dec(v___x_2900_);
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
lean_del_object(v___x_2891_);
lean_dec(v_a_2871_);
lean_dec_ref(v_arg_2793_);
lean_dec(v_fvarId_2792_);
v_a_2932_ = lean_ctor_get(v___x_2895_, 0);
v_isSharedCheck_2939_ = !lean_is_exclusive(v___x_2895_);
if (v_isSharedCheck_2939_ == 0)
{
v___x_2934_ = v___x_2895_;
v_isShared_2935_ = v_isSharedCheck_2939_;
goto v_resetjp_2933_;
}
else
{
lean_inc(v_a_2932_);
lean_dec(v___x_2895_);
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
}
else
{
lean_object* v_a_2942_; lean_object* v___x_2944_; uint8_t v_isShared_2945_; uint8_t v_isSharedCheck_2949_; 
lean_dec(v_a_2864_);
lean_dec(v___x_2854_);
lean_dec_ref(v___x_2828_);
lean_dec_ref(v_arg_2820_);
lean_dec_ref(v_arg_2819_);
lean_dec_ref(v_arg_2818_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2793_);
lean_dec(v_fvarId_2792_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec_ref(v___x_2789_);
lean_dec(v_mvarId_2737_);
v_a_2942_ = lean_ctor_get(v___x_2870_, 0);
v_isSharedCheck_2949_ = !lean_is_exclusive(v___x_2870_);
if (v_isSharedCheck_2949_ == 0)
{
v___x_2944_ = v___x_2870_;
v_isShared_2945_ = v_isSharedCheck_2949_;
goto v_resetjp_2943_;
}
else
{
lean_inc(v_a_2942_);
lean_dec(v___x_2870_);
v___x_2944_ = lean_box(0);
v_isShared_2945_ = v_isSharedCheck_2949_;
goto v_resetjp_2943_;
}
v_resetjp_2943_:
{
lean_object* v___x_2947_; 
if (v_isShared_2945_ == 0)
{
v___x_2947_ = v___x_2944_;
goto v_reusejp_2946_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v_a_2942_);
v___x_2947_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2946_;
}
v_reusejp_2946_:
{
return v___x_2947_;
}
}
}
}
else
{
lean_object* v_a_2950_; lean_object* v___x_2952_; uint8_t v_isShared_2953_; uint8_t v_isSharedCheck_2957_; 
lean_dec(v_a_2856_);
lean_dec(v___x_2854_);
lean_dec_ref(v___x_2828_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v_arg_2820_);
lean_dec_ref(v_arg_2819_);
lean_dec_ref(v_arg_2818_);
lean_dec_ref(v_arg_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec(v_fvarId_2792_);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v_arg_2782_);
lean_dec(v_mvarId_2737_);
v_a_2950_ = lean_ctor_get(v___x_2863_, 0);
v_isSharedCheck_2957_ = !lean_is_exclusive(v___x_2863_);
if (v_isSharedCheck_2957_ == 0)
{
v___x_2952_ = v___x_2863_;
v_isShared_2953_ = v_isSharedCheck_2957_;
goto v_resetjp_2951_;
}
else
{
lean_inc(v_a_2950_);
lean_dec(v___x_2863_);
v___x_2952_ = lean_box(0);
v_isShared_2953_ = v_isSharedCheck_2957_;
goto v_resetjp_2951_;
}
v_resetjp_2951_:
{
lean_object* v___x_2955_; 
if (v_isShared_2953_ == 0)
{
v___x_2955_ = v___x_2952_;
goto v_reusejp_2954_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v_a_2950_);
v___x_2955_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2954_;
}
v_reusejp_2954_:
{
return v___x_2955_;
}
}
}
}
else
{
lean_object* v_a_2958_; lean_object* v___x_2960_; uint8_t v_isShared_2961_; uint8_t v_isSharedCheck_2965_; 
lean_dec(v_a_2856_);
lean_dec(v___x_2854_);
lean_dec_ref(v___x_2828_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v_arg_2820_);
lean_dec_ref(v_arg_2819_);
lean_dec_ref(v_arg_2818_);
lean_dec_ref(v_arg_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec(v_fvarId_2792_);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v_arg_2782_);
lean_dec(v_mvarId_2737_);
v_a_2958_ = lean_ctor_get(v___x_2861_, 0);
v_isSharedCheck_2965_ = !lean_is_exclusive(v___x_2861_);
if (v_isSharedCheck_2965_ == 0)
{
v___x_2960_ = v___x_2861_;
v_isShared_2961_ = v_isSharedCheck_2965_;
goto v_resetjp_2959_;
}
else
{
lean_inc(v_a_2958_);
lean_dec(v___x_2861_);
v___x_2960_ = lean_box(0);
v_isShared_2961_ = v_isSharedCheck_2965_;
goto v_resetjp_2959_;
}
v_resetjp_2959_:
{
lean_object* v___x_2963_; 
if (v_isShared_2961_ == 0)
{
v___x_2963_ = v___x_2960_;
goto v_reusejp_2962_;
}
else
{
lean_object* v_reuseFailAlloc_2964_; 
v_reuseFailAlloc_2964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2964_, 0, v_a_2958_);
v___x_2963_ = v_reuseFailAlloc_2964_;
goto v_reusejp_2962_;
}
v_reusejp_2962_:
{
return v___x_2963_;
}
}
}
}
else
{
lean_object* v_a_2966_; lean_object* v___x_2968_; uint8_t v_isShared_2969_; uint8_t v_isSharedCheck_2973_; 
lean_dec(v___x_2854_);
lean_dec_ref(v___x_2828_);
lean_dec_ref(v___x_2825_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v_arg_2820_);
lean_dec_ref(v_arg_2819_);
lean_dec_ref(v_arg_2818_);
lean_dec_ref(v_arg_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec(v_fvarId_2792_);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v_arg_2782_);
lean_dec(v_mvarId_2737_);
v_a_2966_ = lean_ctor_get(v___x_2855_, 0);
v_isSharedCheck_2973_ = !lean_is_exclusive(v___x_2855_);
if (v_isSharedCheck_2973_ == 0)
{
v___x_2968_ = v___x_2855_;
v_isShared_2969_ = v_isSharedCheck_2973_;
goto v_resetjp_2967_;
}
else
{
lean_inc(v_a_2966_);
lean_dec(v___x_2855_);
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
else
{
lean_object* v_a_2975_; lean_object* v___x_2977_; uint8_t v_isShared_2978_; uint8_t v_isSharedCheck_2982_; 
lean_dec_ref(v___x_2828_);
lean_dec_ref(v___x_2825_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v_arg_2820_);
lean_dec_ref(v_arg_2819_);
lean_dec_ref(v_arg_2818_);
lean_dec_ref(v_arg_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec(v_fvarId_2792_);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec(v_mvarId_2737_);
v_a_2975_ = lean_ctor_get(v___x_2844_, 0);
v_isSharedCheck_2982_ = !lean_is_exclusive(v___x_2844_);
if (v_isSharedCheck_2982_ == 0)
{
v___x_2977_ = v___x_2844_;
v_isShared_2978_ = v_isSharedCheck_2982_;
goto v_resetjp_2976_;
}
else
{
lean_inc(v_a_2975_);
lean_dec(v___x_2844_);
v___x_2977_ = lean_box(0);
v_isShared_2978_ = v_isSharedCheck_2982_;
goto v_resetjp_2976_;
}
v_resetjp_2976_:
{
lean_object* v___x_2980_; 
if (v_isShared_2978_ == 0)
{
v___x_2980_ = v___x_2977_;
goto v_reusejp_2979_;
}
else
{
lean_object* v_reuseFailAlloc_2981_; 
v_reuseFailAlloc_2981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2981_, 0, v_a_2975_);
v___x_2980_ = v_reuseFailAlloc_2981_;
goto v_reusejp_2979_;
}
v_reusejp_2979_:
{
return v___x_2980_;
}
}
}
}
else
{
lean_object* v_a_2983_; lean_object* v___x_2985_; uint8_t v_isShared_2986_; uint8_t v_isSharedCheck_2990_; 
lean_dec_ref(v___x_2841_);
lean_dec_ref(v___x_2828_);
lean_dec_ref(v___x_2825_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v_arg_2820_);
lean_dec_ref(v_arg_2819_);
lean_dec_ref(v_arg_2818_);
lean_dec_ref(v_arg_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec(v_fvarId_2792_);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec(v_mvarId_2737_);
v_a_2983_ = lean_ctor_get(v___x_2842_, 0);
v_isSharedCheck_2990_ = !lean_is_exclusive(v___x_2842_);
if (v_isSharedCheck_2990_ == 0)
{
v___x_2985_ = v___x_2842_;
v_isShared_2986_ = v_isSharedCheck_2990_;
goto v_resetjp_2984_;
}
else
{
lean_inc(v_a_2983_);
lean_dec(v___x_2842_);
v___x_2985_ = lean_box(0);
v_isShared_2986_ = v_isSharedCheck_2990_;
goto v_resetjp_2984_;
}
v_resetjp_2984_:
{
lean_object* v___x_2988_; 
if (v_isShared_2986_ == 0)
{
v___x_2988_ = v___x_2985_;
goto v_reusejp_2987_;
}
else
{
lean_object* v_reuseFailAlloc_2989_; 
v_reuseFailAlloc_2989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2989_, 0, v_a_2983_);
v___x_2988_ = v_reuseFailAlloc_2989_;
goto v_reusejp_2987_;
}
v_reusejp_2987_:
{
return v___x_2988_;
}
}
}
}
}
}
else
{
lean_object* v_a_2992_; lean_object* v___x_2994_; uint8_t v_isShared_2995_; uint8_t v_isSharedCheck_2999_; 
lean_dec_ref(v___x_2828_);
lean_dec_ref(v___x_2825_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v_arg_2820_);
lean_dec_ref(v_arg_2819_);
lean_dec_ref(v_arg_2818_);
lean_dec_ref(v_arg_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2793_);
lean_dec_ref_known(v_arg_2791_, 1);
lean_dec(v_fvarId_2792_);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec(v_mvarId_2737_);
v_a_2992_ = lean_ctor_get(v___x_2829_, 0);
v_isSharedCheck_2999_ = !lean_is_exclusive(v___x_2829_);
if (v_isSharedCheck_2999_ == 0)
{
v___x_2994_ = v___x_2829_;
v_isShared_2995_ = v_isSharedCheck_2999_;
goto v_resetjp_2993_;
}
else
{
lean_inc(v_a_2992_);
lean_dec(v___x_2829_);
v___x_2994_ = lean_box(0);
v_isShared_2995_ = v_isSharedCheck_2999_;
goto v_resetjp_2993_;
}
v_resetjp_2993_:
{
lean_object* v___x_2997_; 
if (v_isShared_2995_ == 0)
{
v___x_2997_ = v___x_2994_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v_a_2992_);
v___x_2997_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
return v___x_2997_;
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
lean_object* v___x_3000_; lean_object* v___x_3001_; 
lean_dec_ref(v_arg_2791_);
lean_dec_ref(v___x_2789_);
lean_dec_ref(v___x_2787_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2782_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2777_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_del_object(v___x_2755_);
lean_dec(v_a_2753_);
lean_dec(v_mvarId_2737_);
v___x_3000_ = lean_box(0);
v___x_3001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3001_, 0, v___x_3000_);
return v___x_3001_;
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
v___jp_2757_:
{
lean_object* v___x_2758_; lean_object* v___x_2760_; 
v___x_2758_ = lean_box(0);
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 0, v___x_2758_);
v___x_2760_ = v___x_2755_;
goto v_reusejp_2759_;
}
else
{
lean_object* v_reuseFailAlloc_2761_; 
v_reuseFailAlloc_2761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2761_, 0, v___x_2758_);
v___x_2760_ = v_reuseFailAlloc_2761_;
goto v_reusejp_2759_;
}
v_reusejp_2759_:
{
return v___x_2760_;
}
}
}
}
else
{
lean_object* v_a_3003_; lean_object* v___x_3005_; uint8_t v_isShared_3006_; uint8_t v_isSharedCheck_3010_; 
lean_dec(v_mvarId_2737_);
v_a_3003_ = lean_ctor_get(v___x_2752_, 0);
v_isSharedCheck_3010_ = !lean_is_exclusive(v___x_2752_);
if (v_isSharedCheck_3010_ == 0)
{
v___x_3005_ = v___x_2752_;
v_isShared_3006_ = v_isSharedCheck_3010_;
goto v_resetjp_3004_;
}
else
{
lean_inc(v_a_3003_);
lean_dec(v___x_2752_);
v___x_3005_ = lean_box(0);
v_isShared_3006_ = v_isSharedCheck_3010_;
goto v_resetjp_3004_;
}
v_resetjp_3004_:
{
lean_object* v___x_3008_; 
if (v_isShared_3006_ == 0)
{
v___x_3008_ = v___x_3005_;
goto v_reusejp_3007_;
}
else
{
lean_object* v_reuseFailAlloc_3009_; 
v_reuseFailAlloc_3009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3009_, 0, v_a_3003_);
v___x_3008_ = v_reuseFailAlloc_3009_;
goto v_reusejp_3007_;
}
v_reusejp_3007_:
{
return v___x_3008_;
}
}
}
v___jp_2743_:
{
lean_object* v___x_2744_; lean_object* v___x_2745_; 
v___x_2744_ = lean_box(0);
v___x_2745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2745_, 0, v___x_2744_);
return v___x_2745_;
}
v___jp_2746_:
{
lean_object* v___x_2747_; lean_object* v___x_2748_; 
v___x_2747_ = lean_box(0);
v___x_2748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2748_, 0, v___x_2747_);
return v___x_2748_;
}
v___jp_2749_:
{
lean_object* v___x_2750_; lean_object* v___x_2751_; 
v___x_2750_ = lean_box(0);
v___x_2751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2751_, 0, v___x_2750_);
return v___x_2751_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___boxed(lean_object* v_mvarId_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_){
_start:
{
lean_object* v_res_3017_; 
v_res_3017_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1(v_mvarId_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_);
lean_dec(v___y_3015_);
lean_dec_ref(v___y_3014_);
lean_dec(v___y_3013_);
lean_dec_ref(v___y_3012_);
return v_res_3017_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(lean_object* v_mvarId_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_, lean_object* v_a_3022_){
_start:
{
lean_object* v___f_3024_; lean_object* v___x_3025_; 
lean_inc(v_mvarId_3018_);
v___f_3024_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___boxed), 6, 1);
lean_closure_set(v___f_3024_, 0, v_mvarId_3018_);
v___x_3025_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_3018_, v___f_3024_, v_a_3019_, v_a_3020_, v_a_3021_, v_a_3022_);
return v___x_3025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___boxed(lean_object* v_mvarId_3026_, lean_object* v_a_3027_, lean_object* v_a_3028_, lean_object* v_a_3029_, lean_object* v_a_3030_, lean_object* v_a_3031_){
_start:
{
lean_object* v_res_3032_; 
v_res_3032_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v_mvarId_3026_, v_a_3027_, v_a_3028_, v_a_3029_, v_a_3030_);
lean_dec(v_a_3030_);
lean_dec_ref(v_a_3029_);
lean_dec(v_a_3028_);
lean_dec_ref(v_a_3027_);
return v_res_3032_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(lean_object* v_as_3033_, size_t v_sz_3034_, size_t v_i_3035_, lean_object* v_b_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_){
_start:
{
uint8_t v___x_3042_; 
v___x_3042_ = lean_usize_dec_lt(v_i_3035_, v_sz_3034_);
if (v___x_3042_ == 0)
{
lean_object* v___x_3043_; 
v___x_3043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3043_, 0, v_b_3036_);
return v___x_3043_;
}
else
{
lean_object* v_a_3044_; lean_object* v_h_3045_; lean_object* v_fst_3046_; lean_object* v_snd_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; uint8_t v___x_3050_; lean_object* v___x_3051_; 
v_a_3044_ = lean_array_uget_borrowed(v_as_3033_, v_i_3035_);
v_h_3045_ = lean_ctor_get(v_a_3044_, 2);
v_fst_3046_ = lean_ctor_get(v_b_3036_, 0);
lean_inc(v_fst_3046_);
v_snd_3047_ = lean_ctor_get(v_b_3036_, 1);
lean_inc(v_snd_3047_);
lean_dec_ref(v_b_3036_);
lean_inc(v_h_3045_);
v___x_3048_ = l_Lean_Meta_FVarSubst_get(v_snd_3047_, v_h_3045_);
v___x_3049_ = l_Lean_Expr_fvarId_x21(v___x_3048_);
lean_dec_ref(v___x_3048_);
v___x_3050_ = 0;
v___x_3051_ = l_Lean_Meta_substCore(v_fst_3046_, v___x_3049_, v___x_3050_, v_snd_3047_, v___x_3042_, v___x_3050_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_);
if (lean_ptr_tag(v___x_3051_) == 0)
{
lean_object* v_a_3052_; lean_object* v_fst_3053_; lean_object* v_snd_3054_; lean_object* v___x_3056_; uint8_t v_isShared_3057_; uint8_t v_isSharedCheck_3064_; 
v_a_3052_ = lean_ctor_get(v___x_3051_, 0);
lean_inc(v_a_3052_);
lean_dec_ref_known(v___x_3051_, 1);
v_fst_3053_ = lean_ctor_get(v_a_3052_, 0);
v_snd_3054_ = lean_ctor_get(v_a_3052_, 1);
v_isSharedCheck_3064_ = !lean_is_exclusive(v_a_3052_);
if (v_isSharedCheck_3064_ == 0)
{
v___x_3056_ = v_a_3052_;
v_isShared_3057_ = v_isSharedCheck_3064_;
goto v_resetjp_3055_;
}
else
{
lean_inc(v_snd_3054_);
lean_inc(v_fst_3053_);
lean_dec(v_a_3052_);
v___x_3056_ = lean_box(0);
v_isShared_3057_ = v_isSharedCheck_3064_;
goto v_resetjp_3055_;
}
v_resetjp_3055_:
{
lean_object* v___x_3059_; 
if (v_isShared_3057_ == 0)
{
lean_ctor_set(v___x_3056_, 1, v_fst_3053_);
lean_ctor_set(v___x_3056_, 0, v_snd_3054_);
v___x_3059_ = v___x_3056_;
goto v_reusejp_3058_;
}
else
{
lean_object* v_reuseFailAlloc_3063_; 
v_reuseFailAlloc_3063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3063_, 0, v_snd_3054_);
lean_ctor_set(v_reuseFailAlloc_3063_, 1, v_fst_3053_);
v___x_3059_ = v_reuseFailAlloc_3063_;
goto v_reusejp_3058_;
}
v_reusejp_3058_:
{
size_t v___x_3060_; size_t v___x_3061_; 
v___x_3060_ = ((size_t)1ULL);
v___x_3061_ = lean_usize_add(v_i_3035_, v___x_3060_);
v_i_3035_ = v___x_3061_;
v_b_3036_ = v___x_3059_;
goto _start;
}
}
}
else
{
lean_object* v_a_3065_; lean_object* v___x_3067_; uint8_t v_isShared_3068_; uint8_t v_isSharedCheck_3072_; 
v_a_3065_ = lean_ctor_get(v___x_3051_, 0);
v_isSharedCheck_3072_ = !lean_is_exclusive(v___x_3051_);
if (v_isSharedCheck_3072_ == 0)
{
v___x_3067_ = v___x_3051_;
v_isShared_3068_ = v_isSharedCheck_3072_;
goto v_resetjp_3066_;
}
else
{
lean_inc(v_a_3065_);
lean_dec(v___x_3051_);
v___x_3067_ = lean_box(0);
v_isShared_3068_ = v_isSharedCheck_3072_;
goto v_resetjp_3066_;
}
v_resetjp_3066_:
{
lean_object* v___x_3070_; 
if (v_isShared_3068_ == 0)
{
v___x_3070_ = v___x_3067_;
goto v_reusejp_3069_;
}
else
{
lean_object* v_reuseFailAlloc_3071_; 
v_reuseFailAlloc_3071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3071_, 0, v_a_3065_);
v___x_3070_ = v_reuseFailAlloc_3071_;
goto v_reusejp_3069_;
}
v_reusejp_3069_:
{
return v___x_3070_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0___boxed(lean_object* v_as_3073_, lean_object* v_sz_3074_, lean_object* v_i_3075_, lean_object* v_b_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_, lean_object* v___y_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_){
_start:
{
size_t v_sz_boxed_3082_; size_t v_i_boxed_3083_; lean_object* v_res_3084_; 
v_sz_boxed_3082_ = lean_unbox_usize(v_sz_3074_);
lean_dec(v_sz_3074_);
v_i_boxed_3083_ = lean_unbox_usize(v_i_3075_);
lean_dec(v_i_3075_);
v_res_3084_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(v_as_3073_, v_sz_boxed_3082_, v_i_boxed_3083_, v_b_3076_, v___y_3077_, v___y_3078_, v___y_3079_, v___y_3080_);
lean_dec(v___y_3080_);
lean_dec_ref(v___y_3079_);
lean_dec(v___y_3078_);
lean_dec_ref(v___y_3077_);
lean_dec_ref(v_as_3073_);
return v_res_3084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(lean_object* v_mvarId_3085_, lean_object* v_kept_3086_, lean_object* v_a_3087_, lean_object* v_a_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_){
_start:
{
lean_object* v_fvarSubst_3092_; lean_object* v___x_3093_; size_t v_sz_3094_; size_t v___x_3095_; lean_object* v___x_3096_; 
v_fvarSubst_3092_ = lean_box(0);
v___x_3093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3093_, 0, v_mvarId_3085_);
lean_ctor_set(v___x_3093_, 1, v_fvarSubst_3092_);
v_sz_3094_ = lean_array_size(v_kept_3086_);
v___x_3095_ = ((size_t)0ULL);
v___x_3096_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(v_kept_3086_, v_sz_3094_, v___x_3095_, v___x_3093_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_);
if (lean_ptr_tag(v___x_3096_) == 0)
{
lean_object* v_a_3097_; lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3105_; 
v_a_3097_ = lean_ctor_get(v___x_3096_, 0);
v_isSharedCheck_3105_ = !lean_is_exclusive(v___x_3096_);
if (v_isSharedCheck_3105_ == 0)
{
v___x_3099_ = v___x_3096_;
v_isShared_3100_ = v_isSharedCheck_3105_;
goto v_resetjp_3098_;
}
else
{
lean_inc(v_a_3097_);
lean_dec(v___x_3096_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3105_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
lean_object* v_fst_3101_; lean_object* v___x_3103_; 
v_fst_3101_ = lean_ctor_get(v_a_3097_, 0);
lean_inc(v_fst_3101_);
lean_dec(v_a_3097_);
if (v_isShared_3100_ == 0)
{
lean_ctor_set(v___x_3099_, 0, v_fst_3101_);
v___x_3103_ = v___x_3099_;
goto v_reusejp_3102_;
}
else
{
lean_object* v_reuseFailAlloc_3104_; 
v_reuseFailAlloc_3104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3104_, 0, v_fst_3101_);
v___x_3103_ = v_reuseFailAlloc_3104_;
goto v_reusejp_3102_;
}
v_reusejp_3102_:
{
return v___x_3103_;
}
}
}
else
{
lean_object* v_a_3106_; lean_object* v___x_3108_; uint8_t v_isShared_3109_; uint8_t v_isSharedCheck_3113_; 
v_a_3106_ = lean_ctor_get(v___x_3096_, 0);
v_isSharedCheck_3113_ = !lean_is_exclusive(v___x_3096_);
if (v_isSharedCheck_3113_ == 0)
{
v___x_3108_ = v___x_3096_;
v_isShared_3109_ = v_isSharedCheck_3113_;
goto v_resetjp_3107_;
}
else
{
lean_inc(v_a_3106_);
lean_dec(v___x_3096_);
v___x_3108_ = lean_box(0);
v_isShared_3109_ = v_isSharedCheck_3113_;
goto v_resetjp_3107_;
}
v_resetjp_3107_:
{
lean_object* v___x_3111_; 
if (v_isShared_3109_ == 0)
{
v___x_3111_ = v___x_3108_;
goto v_reusejp_3110_;
}
else
{
lean_object* v_reuseFailAlloc_3112_; 
v_reuseFailAlloc_3112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3112_, 0, v_a_3106_);
v___x_3111_ = v_reuseFailAlloc_3112_;
goto v_reusejp_3110_;
}
v_reusejp_3110_:
{
return v___x_3111_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept___boxed(lean_object* v_mvarId_3114_, lean_object* v_kept_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_, lean_object* v_a_3118_, lean_object* v_a_3119_, lean_object* v_a_3120_){
_start:
{
lean_object* v_res_3121_; 
v_res_3121_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(v_mvarId_3114_, v_kept_3115_, v_a_3116_, v_a_3117_, v_a_3118_, v_a_3119_);
lean_dec(v_a_3119_);
lean_dec_ref(v_a_3118_);
lean_dec(v_a_3117_);
lean_dec_ref(v_a_3116_);
lean_dec_ref(v_kept_3115_);
return v_res_3121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(lean_object* v_s_3122_, lean_object* v_keptTrue_3123_, lean_object* v_as_3124_, size_t v_i_3125_, size_t v_stop_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_){
_start:
{
uint8_t v___x_3132_; 
v___x_3132_ = lean_usize_dec_eq(v_i_3125_, v_stop_3126_);
if (v___x_3132_ == 0)
{
lean_object* v_mvarIdTrue_3133_; uint8_t v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; 
v_mvarIdTrue_3133_ = lean_ctor_get(v_s_3122_, 2);
v___x_3134_ = 1;
v___x_3135_ = lean_array_uget_borrowed(v_as_3124_, v_i_3125_);
lean_inc(v___x_3135_);
lean_inc_ref(v_keptTrue_3123_);
lean_inc(v_mvarIdTrue_3133_);
v___x_3136_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(v_mvarIdTrue_3133_, v_keptTrue_3123_, v___x_3135_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_);
if (lean_ptr_tag(v___x_3136_) == 0)
{
lean_object* v_a_3137_; lean_object* v___x_3139_; uint8_t v_isShared_3140_; uint8_t v_isSharedCheck_3149_; 
v_a_3137_ = lean_ctor_get(v___x_3136_, 0);
v_isSharedCheck_3149_ = !lean_is_exclusive(v___x_3136_);
if (v_isSharedCheck_3149_ == 0)
{
v___x_3139_ = v___x_3136_;
v_isShared_3140_ = v_isSharedCheck_3149_;
goto v_resetjp_3138_;
}
else
{
lean_inc(v_a_3137_);
lean_dec(v___x_3136_);
v___x_3139_ = lean_box(0);
v_isShared_3140_ = v_isSharedCheck_3149_;
goto v_resetjp_3138_;
}
v_resetjp_3138_:
{
uint8_t v___x_3141_; 
v___x_3141_ = lean_unbox(v_a_3137_);
lean_dec(v_a_3137_);
if (v___x_3141_ == 0)
{
size_t v___x_3142_; size_t v___x_3143_; 
lean_del_object(v___x_3139_);
v___x_3142_ = ((size_t)1ULL);
v___x_3143_ = lean_usize_add(v_i_3125_, v___x_3142_);
v_i_3125_ = v___x_3143_;
goto _start;
}
else
{
lean_object* v___x_3145_; lean_object* v___x_3147_; 
lean_dec_ref(v_keptTrue_3123_);
lean_dec_ref(v_s_3122_);
v___x_3145_ = lean_box(v___x_3134_);
if (v_isShared_3140_ == 0)
{
lean_ctor_set(v___x_3139_, 0, v___x_3145_);
v___x_3147_ = v___x_3139_;
goto v_reusejp_3146_;
}
else
{
lean_object* v_reuseFailAlloc_3148_; 
v_reuseFailAlloc_3148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3148_, 0, v___x_3145_);
v___x_3147_ = v_reuseFailAlloc_3148_;
goto v_reusejp_3146_;
}
v_reusejp_3146_:
{
return v___x_3147_;
}
}
}
}
else
{
lean_dec_ref(v_keptTrue_3123_);
lean_dec_ref(v_s_3122_);
return v___x_3136_;
}
}
else
{
uint8_t v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; 
lean_dec_ref(v_keptTrue_3123_);
lean_dec_ref(v_s_3122_);
v___x_3150_ = 0;
v___x_3151_ = lean_box(v___x_3150_);
v___x_3152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3152_, 0, v___x_3151_);
return v___x_3152_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg___boxed(lean_object* v_s_3153_, lean_object* v_keptTrue_3154_, lean_object* v_as_3155_, lean_object* v_i_3156_, lean_object* v_stop_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_){
_start:
{
size_t v_i_boxed_3163_; size_t v_stop_boxed_3164_; lean_object* v_res_3165_; 
v_i_boxed_3163_ = lean_unbox_usize(v_i_3156_);
lean_dec(v_i_3156_);
v_stop_boxed_3164_ = lean_unbox_usize(v_stop_3157_);
lean_dec(v_stop_3157_);
v_res_3165_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_3153_, v_keptTrue_3154_, v_as_3155_, v_i_boxed_3163_, v_stop_boxed_3164_, v___y_3158_, v___y_3159_, v___y_3160_, v___y_3161_);
lean_dec(v___y_3161_);
lean_dec_ref(v___y_3160_);
lean_dec(v___y_3159_);
lean_dec_ref(v___y_3158_);
lean_dec_ref(v_as_3155_);
return v_res_3165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(lean_object* v_index_3167_, lean_object* v_mvarId_3168_, lean_object* v_kept_3169_, lean_object* v_a_3170_, lean_object* v_a_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_, lean_object* v_a_3174_){
_start:
{
lean_object* v___x_3176_; lean_object* v___x_3177_; 
v___x_3176_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___closed__0));
v___x_3177_ = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_3168_, v___x_3176_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_);
if (lean_ptr_tag(v___x_3177_) == 0)
{
lean_object* v_a_3178_; lean_object* v___x_3179_; 
v_a_3178_ = lean_ctor_get(v___x_3177_, 0);
lean_inc_n(v_a_3178_, 2);
lean_dec_ref_known(v___x_3177_, 1);
v___x_3179_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v_a_3178_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_);
if (lean_ptr_tag(v___x_3179_) == 0)
{
lean_object* v_a_3180_; 
v_a_3180_ = lean_ctor_get(v___x_3179_, 0);
lean_inc(v_a_3180_);
lean_dec_ref_known(v___x_3179_, 1);
if (lean_obj_tag(v_a_3180_) == 1)
{
lean_object* v_val_3181_; lean_object* v___x_3182_; 
lean_dec(v_a_3178_);
v_val_3181_ = lean_ctor_get(v_a_3180_, 0);
lean_inc(v_val_3181_);
lean_dec_ref_known(v_a_3180_, 1);
v___x_3182_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v_index_3167_, v_val_3181_, v_kept_3169_, v_a_3170_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_);
return v___x_3182_;
}
else
{
uint8_t v___x_3183_; lean_object* v___x_3184_; 
lean_dec(v_a_3180_);
v___x_3183_ = 1;
v___x_3184_ = l_Lean_Meta_saveState___redArg(v_a_3172_, v_a_3174_);
if (lean_ptr_tag(v___x_3184_) == 0)
{
lean_object* v_a_3185_; lean_object* v___x_3186_; 
v_a_3185_ = lean_ctor_get(v___x_3184_, 0);
lean_inc(v_a_3185_);
lean_dec_ref_known(v___x_3184_, 1);
lean_inc(v_a_3178_);
v___x_3186_ = l_Lean_MVarId_refl(v_a_3178_, v___x_3183_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_);
if (lean_ptr_tag(v___x_3186_) == 0)
{
lean_object* v___x_3188_; uint8_t v_isShared_3189_; uint8_t v_isSharedCheck_3194_; 
lean_dec(v_a_3185_);
lean_dec(v_a_3178_);
lean_dec_ref(v_kept_3169_);
v_isSharedCheck_3194_ = !lean_is_exclusive(v___x_3186_);
if (v_isSharedCheck_3194_ == 0)
{
lean_object* v_unused_3195_; 
v_unused_3195_ = lean_ctor_get(v___x_3186_, 0);
lean_dec(v_unused_3195_);
v___x_3188_ = v___x_3186_;
v_isShared_3189_ = v_isSharedCheck_3194_;
goto v_resetjp_3187_;
}
else
{
lean_dec(v___x_3186_);
v___x_3188_ = lean_box(0);
v_isShared_3189_ = v_isSharedCheck_3194_;
goto v_resetjp_3187_;
}
v_resetjp_3187_:
{
lean_object* v___x_3190_; lean_object* v___x_3192_; 
v___x_3190_ = lean_box(0);
if (v_isShared_3189_ == 0)
{
lean_ctor_set(v___x_3188_, 0, v___x_3190_);
v___x_3192_ = v___x_3188_;
goto v_reusejp_3191_;
}
else
{
lean_object* v_reuseFailAlloc_3193_; 
v_reuseFailAlloc_3193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3193_, 0, v___x_3190_);
v___x_3192_ = v_reuseFailAlloc_3193_;
goto v_reusejp_3191_;
}
v_reusejp_3191_:
{
return v___x_3192_;
}
}
}
else
{
lean_object* v_a_3196_; uint8_t v___x_3197_; 
v_a_3196_ = lean_ctor_get(v___x_3186_, 0);
v___x_3197_ = l_Lean_Exception_isInterrupt(v_a_3196_);
if (v___x_3197_ == 0)
{
uint8_t v___x_3198_; 
lean_inc(v_a_3196_);
v___x_3198_ = l_Lean_Exception_isRuntime(v_a_3196_);
if (v___x_3198_ == 0)
{
lean_object* v___x_3199_; 
lean_dec_ref_known(v___x_3186_, 1);
v___x_3199_ = l_Lean_Meta_SavedState_restore___redArg(v_a_3185_, v_a_3172_, v_a_3174_);
if (lean_ptr_tag(v___x_3199_) == 0)
{
lean_object* v___x_3200_; 
lean_dec_ref_known(v___x_3199_, 1);
v___x_3200_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(v_a_3178_, v_kept_3169_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_);
lean_dec_ref(v_kept_3169_);
if (lean_ptr_tag(v___x_3200_) == 0)
{
lean_object* v_a_3201_; lean_object* v___x_3203_; uint8_t v_isShared_3204_; uint8_t v_isSharedCheck_3212_; 
v_a_3201_ = lean_ctor_get(v___x_3200_, 0);
v_isSharedCheck_3212_ = !lean_is_exclusive(v___x_3200_);
if (v_isSharedCheck_3212_ == 0)
{
v___x_3203_ = v___x_3200_;
v_isShared_3204_ = v_isSharedCheck_3212_;
goto v_resetjp_3202_;
}
else
{
lean_inc(v_a_3201_);
lean_dec(v___x_3200_);
v___x_3203_ = lean_box(0);
v_isShared_3204_ = v_isSharedCheck_3212_;
goto v_resetjp_3202_;
}
v_resetjp_3202_:
{
lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3210_; 
v___x_3205_ = lean_st_ref_take(v_a_3170_);
v___x_3206_ = lean_box(0);
v___x_3207_ = lean_array_push(v___x_3205_, v_a_3201_);
v___x_3208_ = lean_st_ref_put(v_a_3170_, v___x_3207_);
if (v_isShared_3204_ == 0)
{
lean_ctor_set(v___x_3203_, 0, v___x_3206_);
v___x_3210_ = v___x_3203_;
goto v_reusejp_3209_;
}
else
{
lean_object* v_reuseFailAlloc_3211_; 
v_reuseFailAlloc_3211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3211_, 0, v___x_3206_);
v___x_3210_ = v_reuseFailAlloc_3211_;
goto v_reusejp_3209_;
}
v_reusejp_3209_:
{
return v___x_3210_;
}
}
}
else
{
lean_object* v_a_3213_; lean_object* v___x_3215_; uint8_t v_isShared_3216_; uint8_t v_isSharedCheck_3220_; 
v_a_3213_ = lean_ctor_get(v___x_3200_, 0);
v_isSharedCheck_3220_ = !lean_is_exclusive(v___x_3200_);
if (v_isSharedCheck_3220_ == 0)
{
v___x_3215_ = v___x_3200_;
v_isShared_3216_ = v_isSharedCheck_3220_;
goto v_resetjp_3214_;
}
else
{
lean_inc(v_a_3213_);
lean_dec(v___x_3200_);
v___x_3215_ = lean_box(0);
v_isShared_3216_ = v_isSharedCheck_3220_;
goto v_resetjp_3214_;
}
v_resetjp_3214_:
{
lean_object* v___x_3218_; 
if (v_isShared_3216_ == 0)
{
v___x_3218_ = v___x_3215_;
goto v_reusejp_3217_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v_a_3213_);
v___x_3218_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3217_;
}
v_reusejp_3217_:
{
return v___x_3218_;
}
}
}
}
else
{
lean_dec(v_a_3178_);
lean_dec_ref(v_kept_3169_);
return v___x_3199_;
}
}
else
{
lean_dec(v_a_3185_);
lean_dec(v_a_3178_);
lean_dec_ref(v_kept_3169_);
return v___x_3186_;
}
}
else
{
lean_dec(v_a_3185_);
lean_dec(v_a_3178_);
lean_dec_ref(v_kept_3169_);
return v___x_3186_;
}
}
}
else
{
lean_object* v_a_3221_; lean_object* v___x_3223_; uint8_t v_isShared_3224_; uint8_t v_isSharedCheck_3228_; 
lean_dec(v_a_3178_);
lean_dec_ref(v_kept_3169_);
v_a_3221_ = lean_ctor_get(v___x_3184_, 0);
v_isSharedCheck_3228_ = !lean_is_exclusive(v___x_3184_);
if (v_isSharedCheck_3228_ == 0)
{
v___x_3223_ = v___x_3184_;
v_isShared_3224_ = v_isSharedCheck_3228_;
goto v_resetjp_3222_;
}
else
{
lean_inc(v_a_3221_);
lean_dec(v___x_3184_);
v___x_3223_ = lean_box(0);
v_isShared_3224_ = v_isSharedCheck_3228_;
goto v_resetjp_3222_;
}
v_resetjp_3222_:
{
lean_object* v___x_3226_; 
if (v_isShared_3224_ == 0)
{
v___x_3226_ = v___x_3223_;
goto v_reusejp_3225_;
}
else
{
lean_object* v_reuseFailAlloc_3227_; 
v_reuseFailAlloc_3227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3227_, 0, v_a_3221_);
v___x_3226_ = v_reuseFailAlloc_3227_;
goto v_reusejp_3225_;
}
v_reusejp_3225_:
{
return v___x_3226_;
}
}
}
}
}
else
{
lean_object* v_a_3229_; lean_object* v___x_3231_; uint8_t v_isShared_3232_; uint8_t v_isSharedCheck_3236_; 
lean_dec(v_a_3178_);
lean_dec_ref(v_kept_3169_);
v_a_3229_ = lean_ctor_get(v___x_3179_, 0);
v_isSharedCheck_3236_ = !lean_is_exclusive(v___x_3179_);
if (v_isSharedCheck_3236_ == 0)
{
v___x_3231_ = v___x_3179_;
v_isShared_3232_ = v_isSharedCheck_3236_;
goto v_resetjp_3230_;
}
else
{
lean_inc(v_a_3229_);
lean_dec(v___x_3179_);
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
lean_object* v_a_3237_; lean_object* v___x_3239_; uint8_t v_isShared_3240_; uint8_t v_isSharedCheck_3244_; 
lean_dec_ref(v_kept_3169_);
v_a_3237_ = lean_ctor_get(v___x_3177_, 0);
v_isSharedCheck_3244_ = !lean_is_exclusive(v___x_3177_);
if (v_isSharedCheck_3244_ == 0)
{
v___x_3239_ = v___x_3177_;
v_isShared_3240_ = v_isSharedCheck_3244_;
goto v_resetjp_3238_;
}
else
{
lean_inc(v_a_3237_);
lean_dec(v___x_3177_);
v___x_3239_ = lean_box(0);
v_isShared_3240_ = v_isSharedCheck_3244_;
goto v_resetjp_3238_;
}
v_resetjp_3238_:
{
lean_object* v___x_3242_; 
if (v_isShared_3240_ == 0)
{
v___x_3242_ = v___x_3239_;
goto v_reusejp_3241_;
}
else
{
lean_object* v_reuseFailAlloc_3243_; 
v_reuseFailAlloc_3243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3243_, 0, v_a_3237_);
v___x_3242_ = v_reuseFailAlloc_3243_;
goto v_reusejp_3241_;
}
v_reusejp_3241_:
{
return v___x_3242_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(lean_object* v_index_3245_, lean_object* v_s_3246_, lean_object* v_kept_3247_, lean_object* v_a_3248_, lean_object* v_a_3249_, lean_object* v_a_3250_, lean_object* v_a_3251_, lean_object* v_a_3252_){
_start:
{
lean_object* v_test_3254_; lean_object* v_v_3255_; lean_object* v_mvarIdTrue_3256_; lean_object* v_h_3257_; lean_object* v_mvarIdFalse_3258_; lean_object* v___x_3259_; lean_object* v_keptTrue_3260_; lean_object* v_hyps_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; uint8_t v___x_3267_; 
v_test_3254_ = lean_ctor_get(v_s_3246_, 0);
v_v_3255_ = lean_ctor_get(v_s_3246_, 1);
v_mvarIdTrue_3256_ = lean_ctor_get(v_s_3246_, 2);
lean_inc(v_mvarIdTrue_3256_);
v_h_3257_ = lean_ctor_get(v_s_3246_, 3);
v_mvarIdFalse_3258_ = lean_ctor_get(v_s_3246_, 4);
lean_inc(v_mvarIdFalse_3258_);
lean_inc(v_h_3257_);
lean_inc_ref(v_v_3255_);
lean_inc_ref(v_test_3254_);
v___x_3259_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3259_, 0, v_test_3254_);
lean_ctor_set(v___x_3259_, 1, v_v_3255_);
lean_ctor_set(v___x_3259_, 2, v_h_3257_);
lean_inc_ref(v_kept_3247_);
v_keptTrue_3260_ = lean_array_push(v_kept_3247_, v___x_3259_);
v_hyps_3264_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(v_index_3245_, v_keptTrue_3260_, v_test_3254_);
v___x_3265_ = lean_unsigned_to_nat(0u);
v___x_3266_ = lean_array_get_size(v_hyps_3264_);
v___x_3267_ = lean_nat_dec_lt(v___x_3265_, v___x_3266_);
if (v___x_3267_ == 0)
{
lean_dec_ref(v_hyps_3264_);
lean_dec_ref(v_s_3246_);
goto v___jp_3261_;
}
else
{
if (v___x_3267_ == 0)
{
lean_dec_ref(v_hyps_3264_);
lean_dec_ref(v_s_3246_);
goto v___jp_3261_;
}
else
{
size_t v___x_3268_; size_t v___x_3269_; lean_object* v___x_3270_; 
v___x_3268_ = ((size_t)0ULL);
v___x_3269_ = lean_usize_of_nat(v___x_3266_);
lean_inc_ref(v_keptTrue_3260_);
v___x_3270_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_3246_, v_keptTrue_3260_, v_hyps_3264_, v___x_3268_, v___x_3269_, v_a_3249_, v_a_3250_, v_a_3251_, v_a_3252_);
lean_dec_ref(v_hyps_3264_);
if (lean_ptr_tag(v___x_3270_) == 0)
{
lean_object* v_a_3271_; uint8_t v___x_3272_; 
v_a_3271_ = lean_ctor_get(v___x_3270_, 0);
lean_inc(v_a_3271_);
lean_dec_ref_known(v___x_3270_, 1);
v___x_3272_ = lean_unbox(v_a_3271_);
lean_dec(v_a_3271_);
if (v___x_3272_ == 0)
{
goto v___jp_3261_;
}
else
{
lean_object* v___x_3273_; 
lean_dec_ref(v_keptTrue_3260_);
lean_dec(v_mvarIdTrue_3256_);
v___x_3273_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3245_, v_mvarIdFalse_3258_, v_kept_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_, v_a_3252_);
return v___x_3273_;
}
}
else
{
lean_object* v_a_3274_; lean_object* v___x_3276_; uint8_t v_isShared_3277_; uint8_t v_isSharedCheck_3281_; 
lean_dec_ref(v_keptTrue_3260_);
lean_dec(v_mvarIdFalse_3258_);
lean_dec(v_mvarIdTrue_3256_);
lean_dec_ref(v_kept_3247_);
v_a_3274_ = lean_ctor_get(v___x_3270_, 0);
v_isSharedCheck_3281_ = !lean_is_exclusive(v___x_3270_);
if (v_isSharedCheck_3281_ == 0)
{
v___x_3276_ = v___x_3270_;
v_isShared_3277_ = v_isSharedCheck_3281_;
goto v_resetjp_3275_;
}
else
{
lean_inc(v_a_3274_);
lean_dec(v___x_3270_);
v___x_3276_ = lean_box(0);
v_isShared_3277_ = v_isSharedCheck_3281_;
goto v_resetjp_3275_;
}
v_resetjp_3275_:
{
lean_object* v___x_3279_; 
if (v_isShared_3277_ == 0)
{
v___x_3279_ = v___x_3276_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3280_; 
v_reuseFailAlloc_3280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3280_, 0, v_a_3274_);
v___x_3279_ = v_reuseFailAlloc_3280_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
return v___x_3279_;
}
}
}
}
}
v___jp_3261_:
{
lean_object* v___x_3262_; 
v___x_3262_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3245_, v_mvarIdTrue_3256_, v_keptTrue_3260_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_, v_a_3252_);
if (lean_ptr_tag(v___x_3262_) == 0)
{
lean_object* v___x_3263_; 
lean_dec_ref_known(v___x_3262_, 1);
v___x_3263_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3245_, v_mvarIdFalse_3258_, v_kept_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_, v_a_3252_);
return v___x_3263_;
}
else
{
lean_dec(v_mvarIdFalse_3258_);
lean_dec_ref(v_kept_3247_);
return v___x_3262_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit___boxed(lean_object* v_index_3282_, lean_object* v_s_3283_, lean_object* v_kept_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_, lean_object* v_a_3287_, lean_object* v_a_3288_, lean_object* v_a_3289_, lean_object* v_a_3290_){
_start:
{
lean_object* v_res_3291_; 
v_res_3291_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v_index_3282_, v_s_3283_, v_kept_3284_, v_a_3285_, v_a_3286_, v_a_3287_, v_a_3288_, v_a_3289_);
lean_dec(v_a_3289_);
lean_dec_ref(v_a_3288_);
lean_dec(v_a_3287_);
lean_dec_ref(v_a_3286_);
lean_dec(v_a_3285_);
lean_dec_ref(v_index_3282_);
return v_res_3291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___boxed(lean_object* v_index_3292_, lean_object* v_mvarId_3293_, lean_object* v_kept_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_, lean_object* v_a_3297_, lean_object* v_a_3298_, lean_object* v_a_3299_, lean_object* v_a_3300_){
_start:
{
lean_object* v_res_3301_; 
v_res_3301_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3292_, v_mvarId_3293_, v_kept_3294_, v_a_3295_, v_a_3296_, v_a_3297_, v_a_3298_, v_a_3299_);
lean_dec(v_a_3299_);
lean_dec_ref(v_a_3298_);
lean_dec(v_a_3297_);
lean_dec_ref(v_a_3296_);
lean_dec(v_a_3295_);
lean_dec_ref(v_index_3292_);
return v_res_3301_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1(lean_object* v_s_3302_, lean_object* v_keptTrue_3303_, lean_object* v_as_3304_, size_t v_i_3305_, size_t v_stop_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_){
_start:
{
lean_object* v___x_3313_; 
v___x_3313_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_3302_, v_keptTrue_3303_, v_as_3304_, v_i_3305_, v_stop_3306_, v___y_3308_, v___y_3309_, v___y_3310_, v___y_3311_);
return v___x_3313_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___boxed(lean_object* v_s_3314_, lean_object* v_keptTrue_3315_, lean_object* v_as_3316_, lean_object* v_i_3317_, lean_object* v_stop_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_){
_start:
{
size_t v_i_boxed_3325_; size_t v_stop_boxed_3326_; lean_object* v_res_3327_; 
v_i_boxed_3325_ = lean_unbox_usize(v_i_3317_);
lean_dec(v_i_3317_);
v_stop_boxed_3326_ = lean_unbox_usize(v_stop_3318_);
lean_dec(v_stop_3318_);
v_res_3327_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1(v_s_3314_, v_keptTrue_3315_, v_as_3316_, v_i_boxed_3325_, v_stop_boxed_3326_, v___y_3319_, v___y_3320_, v___y_3321_, v___y_3322_, v___y_3323_);
lean_dec(v___y_3323_);
lean_dec_ref(v___y_3322_);
lean_dec(v___y_3321_);
lean_dec_ref(v___y_3320_);
lean_dec(v___y_3319_);
lean_dec_ref(v_as_3316_);
return v_res_3327_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(lean_object* v_msgData_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_){
_start:
{
lean_object* v___x_3334_; lean_object* v_env_3335_; uint8_t v___x_3336_; lean_object* v_env_3337_; lean_object* v___x_3338_; lean_object* v_toCold_3339_; lean_object* v_mctx_3340_; lean_object* v_lctx_3341_; lean_object* v_options_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; 
v___x_3334_ = lean_st_ref_get(v___y_3332_);
v_env_3335_ = lean_ctor_get(v___x_3334_, 0);
lean_inc_ref(v_env_3335_);
lean_dec(v___x_3334_);
v___x_3336_ = 0;
v_env_3337_ = l_Lean_Environment_setRecordingDeps(v_env_3335_, v___x_3336_);
v___x_3338_ = lean_st_ref_get(v___y_3330_);
v_toCold_3339_ = lean_ctor_get(v___y_3331_, 0);
v_mctx_3340_ = lean_ctor_get(v___x_3338_, 0);
lean_inc_ref(v_mctx_3340_);
lean_dec(v___x_3338_);
v_lctx_3341_ = lean_ctor_get(v___y_3329_, 2);
v_options_3342_ = lean_ctor_get(v_toCold_3339_, 2);
lean_inc_ref(v_options_3342_);
lean_inc_ref(v_lctx_3341_);
v___x_3343_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3343_, 0, v_env_3337_);
lean_ctor_set(v___x_3343_, 1, v_mctx_3340_);
lean_ctor_set(v___x_3343_, 2, v_lctx_3341_);
lean_ctor_set(v___x_3343_, 3, v_options_3342_);
v___x_3344_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3344_, 0, v___x_3343_);
lean_ctor_set(v___x_3344_, 1, v_msgData_3328_);
v___x_3345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3345_, 0, v___x_3344_);
return v___x_3345_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0___boxed(lean_object* v_msgData_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_){
_start:
{
lean_object* v_res_3352_; 
v_res_3352_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(v_msgData_3346_, v___y_3347_, v___y_3348_, v___y_3349_, v___y_3350_);
lean_dec(v___y_3350_);
lean_dec_ref(v___y_3349_);
lean_dec(v___y_3348_);
lean_dec_ref(v___y_3347_);
return v_res_3352_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(lean_object* v_msg_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_){
_start:
{
lean_object* v_ref_3359_; lean_object* v___x_3360_; lean_object* v_a_3361_; lean_object* v___x_3363_; uint8_t v_isShared_3364_; uint8_t v_isSharedCheck_3369_; 
v_ref_3359_ = lean_ctor_get(v___y_3356_, 2);
v___x_3360_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(v_msg_3353_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
v_a_3361_ = lean_ctor_get(v___x_3360_, 0);
v_isSharedCheck_3369_ = !lean_is_exclusive(v___x_3360_);
if (v_isSharedCheck_3369_ == 0)
{
v___x_3363_ = v___x_3360_;
v_isShared_3364_ = v_isSharedCheck_3369_;
goto v_resetjp_3362_;
}
else
{
lean_inc(v_a_3361_);
lean_dec(v___x_3360_);
v___x_3363_ = lean_box(0);
v_isShared_3364_ = v_isSharedCheck_3369_;
goto v_resetjp_3362_;
}
v_resetjp_3362_:
{
lean_object* v___x_3365_; lean_object* v___x_3367_; 
lean_inc(v_ref_3359_);
v___x_3365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3365_, 0, v_ref_3359_);
lean_ctor_set(v___x_3365_, 1, v_a_3361_);
if (v_isShared_3364_ == 0)
{
lean_ctor_set_tag(v___x_3363_, 1);
lean_ctor_set(v___x_3363_, 0, v___x_3365_);
v___x_3367_ = v___x_3363_;
goto v_reusejp_3366_;
}
else
{
lean_object* v_reuseFailAlloc_3368_; 
v_reuseFailAlloc_3368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3368_, 0, v___x_3365_);
v___x_3367_ = v_reuseFailAlloc_3368_;
goto v_reusejp_3366_;
}
v_reusejp_3366_:
{
return v___x_3367_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg___boxed(lean_object* v_msg_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_){
_start:
{
lean_object* v_res_3376_; 
v_res_3376_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v_msg_3370_, v___y_3371_, v___y_3372_, v___y_3373_, v___y_3374_);
lean_dec(v___y_3374_);
lean_dec_ref(v___y_3373_);
lean_dec(v___y_3372_);
lean_dec_ref(v___y_3371_);
return v_res_3376_;
}
}
static lean_object* _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3378_; lean_object* v___x_3379_; 
v___x_3378_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__0));
v___x_3379_ = l_Lean_stringToMessageData(v___x_3378_);
return v___x_3379_;
}
}
static lean_object* _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4(void){
_start:
{
lean_object* v___x_3383_; lean_object* v___x_3384_; 
v___x_3383_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__3));
v___x_3384_ = l_Lean_stringToMessageData(v___x_3383_);
return v___x_3384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0(lean_object* v_mvarId_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_){
_start:
{
lean_object* v___x_3391_; 
lean_inc(v_mvarId_3385_);
v___x_3391_ = l_Lean_MVarId_getType(v_mvarId_3385_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_);
if (lean_ptr_tag(v___x_3391_) == 0)
{
lean_object* v_a_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; uint8_t v___x_3395_; 
v_a_3392_ = lean_ctor_get(v___x_3391_, 0);
lean_inc(v_a_3392_);
lean_dec_ref_known(v___x_3391_, 1);
v___x_3393_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_3394_ = lean_unsigned_to_nat(3u);
v___x_3395_ = l_Lean_Expr_isAppOfArity(v_a_3392_, v___x_3393_, v___x_3394_);
if (v___x_3395_ == 0)
{
lean_object* v___x_3396_; lean_object* v___x_3397_; 
lean_dec(v_a_3392_);
lean_dec(v_mvarId_3385_);
v___x_3396_ = lean_obj_once(&l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1, &l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1_once, _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1);
v___x_3397_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v___x_3396_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_);
return v___x_3397_;
}
else
{
lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; 
v___x_3398_ = l_Lean_Expr_appFn_x21(v_a_3392_);
lean_dec(v_a_3392_);
v___x_3399_ = l_Lean_Expr_appArg_x21(v___x_3398_);
lean_dec_ref(v___x_3398_);
v___x_3400_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v_mvarId_3385_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_);
if (lean_ptr_tag(v___x_3400_) == 0)
{
lean_object* v_a_3401_; 
v_a_3401_ = lean_ctor_get(v___x_3400_, 0);
lean_inc(v_a_3401_);
lean_dec_ref_known(v___x_3400_, 1);
if (lean_obj_tag(v_a_3401_) == 1)
{
lean_object* v_val_3402_; lean_object* v___x_3403_; 
v_val_3402_ = lean_ctor_get(v_a_3401_, 0);
lean_inc(v_val_3402_);
lean_dec_ref_known(v_a_3401_, 1);
v___x_3403_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(v___x_3399_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_);
if (lean_ptr_tag(v___x_3403_) == 0)
{
lean_object* v_a_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; 
v_a_3404_ = lean_ctor_get(v___x_3403_, 0);
lean_inc(v_a_3404_);
lean_dec_ref_known(v___x_3403_, 1);
v___x_3405_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__2));
v___x_3406_ = lean_st_mk_ref(v___x_3405_);
v___x_3407_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v_a_3404_, v_val_3402_, v___x_3405_, v___x_3406_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_);
lean_dec(v_a_3404_);
if (lean_ptr_tag(v___x_3407_) == 0)
{
lean_object* v___x_3409_; uint8_t v_isShared_3410_; uint8_t v_isSharedCheck_3415_; 
v_isSharedCheck_3415_ = !lean_is_exclusive(v___x_3407_);
if (v_isSharedCheck_3415_ == 0)
{
lean_object* v_unused_3416_; 
v_unused_3416_ = lean_ctor_get(v___x_3407_, 0);
lean_dec(v_unused_3416_);
v___x_3409_ = v___x_3407_;
v_isShared_3410_ = v_isSharedCheck_3415_;
goto v_resetjp_3408_;
}
else
{
lean_dec(v___x_3407_);
v___x_3409_ = lean_box(0);
v_isShared_3410_ = v_isSharedCheck_3415_;
goto v_resetjp_3408_;
}
v_resetjp_3408_:
{
lean_object* v___x_3411_; lean_object* v___x_3413_; 
v___x_3411_ = lean_st_ref_get(v___x_3406_);
lean_dec(v___x_3406_);
if (v_isShared_3410_ == 0)
{
lean_ctor_set(v___x_3409_, 0, v___x_3411_);
v___x_3413_ = v___x_3409_;
goto v_reusejp_3412_;
}
else
{
lean_object* v_reuseFailAlloc_3414_; 
v_reuseFailAlloc_3414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3414_, 0, v___x_3411_);
v___x_3413_ = v_reuseFailAlloc_3414_;
goto v_reusejp_3412_;
}
v_reusejp_3412_:
{
return v___x_3413_;
}
}
}
else
{
lean_object* v_a_3417_; lean_object* v___x_3419_; uint8_t v_isShared_3420_; uint8_t v_isSharedCheck_3424_; 
lean_dec(v___x_3406_);
v_a_3417_ = lean_ctor_get(v___x_3407_, 0);
v_isSharedCheck_3424_ = !lean_is_exclusive(v___x_3407_);
if (v_isSharedCheck_3424_ == 0)
{
v___x_3419_ = v___x_3407_;
v_isShared_3420_ = v_isSharedCheck_3424_;
goto v_resetjp_3418_;
}
else
{
lean_inc(v_a_3417_);
lean_dec(v___x_3407_);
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
else
{
lean_object* v_a_3425_; lean_object* v___x_3427_; uint8_t v_isShared_3428_; uint8_t v_isSharedCheck_3432_; 
lean_dec(v_val_3402_);
v_a_3425_ = lean_ctor_get(v___x_3403_, 0);
v_isSharedCheck_3432_ = !lean_is_exclusive(v___x_3403_);
if (v_isSharedCheck_3432_ == 0)
{
v___x_3427_ = v___x_3403_;
v_isShared_3428_ = v_isSharedCheck_3432_;
goto v_resetjp_3426_;
}
else
{
lean_inc(v_a_3425_);
lean_dec(v___x_3403_);
v___x_3427_ = lean_box(0);
v_isShared_3428_ = v_isSharedCheck_3432_;
goto v_resetjp_3426_;
}
v_resetjp_3426_:
{
lean_object* v___x_3430_; 
if (v_isShared_3428_ == 0)
{
v___x_3430_ = v___x_3427_;
goto v_reusejp_3429_;
}
else
{
lean_object* v_reuseFailAlloc_3431_; 
v_reuseFailAlloc_3431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3431_, 0, v_a_3425_);
v___x_3430_ = v_reuseFailAlloc_3431_;
goto v_reusejp_3429_;
}
v_reusejp_3429_:
{
return v___x_3430_;
}
}
}
}
else
{
lean_object* v___x_3433_; lean_object* v___x_3434_; 
lean_dec(v_a_3401_);
lean_dec_ref(v___x_3399_);
v___x_3433_ = lean_obj_once(&l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4, &l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4_once, _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4);
v___x_3434_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v___x_3433_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_);
return v___x_3434_;
}
}
else
{
lean_object* v_a_3435_; lean_object* v___x_3437_; uint8_t v_isShared_3438_; uint8_t v_isSharedCheck_3442_; 
lean_dec_ref(v___x_3399_);
v_a_3435_ = lean_ctor_get(v___x_3400_, 0);
v_isSharedCheck_3442_ = !lean_is_exclusive(v___x_3400_);
if (v_isSharedCheck_3442_ == 0)
{
v___x_3437_ = v___x_3400_;
v_isShared_3438_ = v_isSharedCheck_3442_;
goto v_resetjp_3436_;
}
else
{
lean_inc(v_a_3435_);
lean_dec(v___x_3400_);
v___x_3437_ = lean_box(0);
v_isShared_3438_ = v_isSharedCheck_3442_;
goto v_resetjp_3436_;
}
v_resetjp_3436_:
{
lean_object* v___x_3440_; 
if (v_isShared_3438_ == 0)
{
v___x_3440_ = v___x_3437_;
goto v_reusejp_3439_;
}
else
{
lean_object* v_reuseFailAlloc_3441_; 
v_reuseFailAlloc_3441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3441_, 0, v_a_3435_);
v___x_3440_ = v_reuseFailAlloc_3441_;
goto v_reusejp_3439_;
}
v_reusejp_3439_:
{
return v___x_3440_;
}
}
}
}
}
else
{
lean_object* v_a_3443_; lean_object* v___x_3445_; uint8_t v_isShared_3446_; uint8_t v_isSharedCheck_3450_; 
lean_dec(v_mvarId_3385_);
v_a_3443_ = lean_ctor_get(v___x_3391_, 0);
v_isSharedCheck_3450_ = !lean_is_exclusive(v___x_3391_);
if (v_isSharedCheck_3450_ == 0)
{
v___x_3445_ = v___x_3391_;
v_isShared_3446_ = v_isSharedCheck_3450_;
goto v_resetjp_3444_;
}
else
{
lean_inc(v_a_3443_);
lean_dec(v___x_3391_);
v___x_3445_ = lean_box(0);
v_isShared_3446_ = v_isSharedCheck_3450_;
goto v_resetjp_3444_;
}
v_resetjp_3444_:
{
lean_object* v___x_3448_; 
if (v_isShared_3446_ == 0)
{
v___x_3448_ = v___x_3445_;
goto v_reusejp_3447_;
}
else
{
lean_object* v_reuseFailAlloc_3449_; 
v_reuseFailAlloc_3449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3449_, 0, v_a_3443_);
v___x_3448_ = v_reuseFailAlloc_3449_;
goto v_reusejp_3447_;
}
v_reusejp_3447_:
{
return v___x_3448_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0___boxed(lean_object* v_mvarId_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_){
_start:
{
lean_object* v_res_3457_; 
v_res_3457_ = l_Lean_Meta_Match_splitDiteTree___lam__0(v_mvarId_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_);
lean_dec(v___y_3455_);
lean_dec_ref(v___y_3454_);
lean_dec(v___y_3453_);
lean_dec_ref(v___y_3452_);
return v_res_3457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree(lean_object* v_mvarId_3458_, lean_object* v_a_3459_, lean_object* v_a_3460_, lean_object* v_a_3461_, lean_object* v_a_3462_){
_start:
{
lean_object* v___f_3464_; lean_object* v___x_3465_; 
lean_inc(v_mvarId_3458_);
v___f_3464_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_splitDiteTree___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3464_, 0, v_mvarId_3458_);
v___x_3465_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_3458_, v___f_3464_, v_a_3459_, v_a_3460_, v_a_3461_, v_a_3462_);
return v___x_3465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___boxed(lean_object* v_mvarId_3466_, lean_object* v_a_3467_, lean_object* v_a_3468_, lean_object* v_a_3469_, lean_object* v_a_3470_, lean_object* v_a_3471_){
_start:
{
lean_object* v_res_3472_; 
v_res_3472_ = l_Lean_Meta_Match_splitDiteTree(v_mvarId_3466_, v_a_3467_, v_a_3468_, v_a_3469_, v_a_3470_);
lean_dec(v_a_3470_);
lean_dec_ref(v_a_3469_);
lean_dec(v_a_3468_);
lean_dec_ref(v_a_3467_);
return v_res_3472_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0(lean_object* v_00_u03b1_3473_, lean_object* v_msg_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_){
_start:
{
lean_object* v___x_3480_; 
v___x_3480_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v_msg_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_);
return v___x_3480_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___boxed(lean_object* v_00_u03b1_3481_, lean_object* v_msg_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_){
_start:
{
lean_object* v_res_3488_; 
v_res_3488_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0(v_00_u03b1_3481_, v_msg_3482_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_);
lean_dec(v___y_3486_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3484_);
lean_dec_ref(v___y_3483_);
return v_res_3488_;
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
