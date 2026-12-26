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
if (lean_obj_tag(v___x_16_) == 0)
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
if (lean_obj_tag(v___x_40_) == 0)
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
if (lean_obj_tag(v___y_59_) == 0)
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
if (lean_obj_tag(v___x_65_) == 0)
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
if (lean_obj_tag(v_x_132_) == 0)
{
uint8_t v___x_133_; 
v___x_133_ = 0;
return v___x_133_;
}
else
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
if (lean_obj_tag(v_x_166_) == 0)
{
lean_dec(v_b_165_);
lean_dec(v_a_164_);
return v_x_166_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_182_, lean_object* v_x_183_){
_start:
{
if (lean_obj_tag(v_x_183_) == 0)
{
return v_x_182_;
}
else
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
lean_object* v_es_215_; lean_object* v___x_216_; lean_object* v_source_217_; lean_object* v_target_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v_es_215_ = lean_array_fget(v_source_211_, v_i_210_);
v___x_216_ = lean_box(0);
v_source_217_ = lean_array_fset(v_source_211_, v_i_210_, v___x_216_);
v_target_218_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4___redArg(v_target_212_, v_es_215_);
v___x_219_ = lean_unsigned_to_nat(1u);
v___x_220_ = lean_nat_add(v_i_210_, v___x_219_);
lean_dec(v_i_210_);
v_i_210_ = v___x_220_;
v_source_211_ = v_source_217_;
v_target_212_ = v_target_218_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2___redArg(lean_object* v_data_222_){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v_nbuckets_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_223_ = lean_array_get_size(v_data_222_);
v___x_224_ = lean_unsigned_to_nat(2u);
v_nbuckets_225_ = lean_nat_mul(v___x_223_, v___x_224_);
v___x_226_ = lean_unsigned_to_nat(0u);
v___x_227_ = lean_box(0);
v___x_228_ = lean_mk_array(v_nbuckets_225_, v___x_227_);
v___x_229_ = lean_array_propagate_mark(v_data_222_, v___x_228_);
v___x_230_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3___redArg(v___x_226_, v_data_222_, v___x_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1___redArg(lean_object* v_m_231_, lean_object* v_a_232_, lean_object* v_b_233_){
_start:
{
lean_object* v_size_234_; lean_object* v_buckets_235_; lean_object* v___x_237_; uint8_t v_isShared_238_; uint8_t v_isSharedCheck_278_; 
v_size_234_ = lean_ctor_get(v_m_231_, 0);
v_buckets_235_ = lean_ctor_get(v_m_231_, 1);
v_isSharedCheck_278_ = !lean_is_exclusive(v_m_231_);
if (v_isSharedCheck_278_ == 0)
{
v___x_237_ = v_m_231_;
v_isShared_238_ = v_isSharedCheck_278_;
goto v_resetjp_236_;
}
else
{
lean_inc(v_buckets_235_);
lean_inc(v_size_234_);
lean_dec(v_m_231_);
v___x_237_ = lean_box(0);
v_isShared_238_ = v_isSharedCheck_278_;
goto v_resetjp_236_;
}
v_resetjp_236_:
{
lean_object* v___x_239_; uint64_t v___x_240_; uint64_t v___x_241_; uint64_t v___x_242_; uint64_t v_fold_243_; uint64_t v___x_244_; uint64_t v___x_245_; uint64_t v___x_246_; size_t v___x_247_; size_t v___x_248_; size_t v___x_249_; size_t v___x_250_; size_t v___x_251_; lean_object* v_bkt_252_; uint8_t v___x_253_; 
v___x_239_ = lean_array_get_size(v_buckets_235_);
v___x_240_ = l_Lean_instHashableFVarId_hash(v_a_232_);
v___x_241_ = 32ULL;
v___x_242_ = lean_uint64_shift_right(v___x_240_, v___x_241_);
v_fold_243_ = lean_uint64_xor(v___x_240_, v___x_242_);
v___x_244_ = 16ULL;
v___x_245_ = lean_uint64_shift_right(v_fold_243_, v___x_244_);
v___x_246_ = lean_uint64_xor(v_fold_243_, v___x_245_);
v___x_247_ = lean_uint64_to_usize(v___x_246_);
v___x_248_ = lean_usize_of_nat(v___x_239_);
v___x_249_ = ((size_t)1ULL);
v___x_250_ = lean_usize_sub(v___x_248_, v___x_249_);
v___x_251_ = lean_usize_land(v___x_247_, v___x_250_);
v_bkt_252_ = lean_array_uget_borrowed(v_buckets_235_, v___x_251_);
v___x_253_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(v_a_232_, v_bkt_252_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; lean_object* v_size_x27_255_; lean_object* v___x_256_; lean_object* v_buckets_x27_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_254_ = lean_unsigned_to_nat(1u);
v_size_x27_255_ = lean_nat_add(v_size_234_, v___x_254_);
lean_dec(v_size_234_);
lean_inc(v_bkt_252_);
v___x_256_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_256_, 0, v_a_232_);
lean_ctor_set(v___x_256_, 1, v_b_233_);
lean_ctor_set(v___x_256_, 2, v_bkt_252_);
v_buckets_x27_257_ = lean_array_uset(v_buckets_235_, v___x_251_, v___x_256_);
v___x_258_ = lean_unsigned_to_nat(4u);
v___x_259_ = lean_nat_mul(v_size_x27_255_, v___x_258_);
v___x_260_ = lean_unsigned_to_nat(3u);
v___x_261_ = lean_nat_div(v___x_259_, v___x_260_);
lean_dec(v___x_259_);
v___x_262_ = lean_array_get_size(v_buckets_x27_257_);
v___x_263_ = lean_nat_dec_le(v___x_261_, v___x_262_);
lean_dec(v___x_261_);
if (v___x_263_ == 0)
{
lean_object* v_val_264_; lean_object* v___x_266_; 
v_val_264_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2___redArg(v_buckets_x27_257_);
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 1, v_val_264_);
lean_ctor_set(v___x_237_, 0, v_size_x27_255_);
v___x_266_ = v___x_237_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_size_x27_255_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v_val_264_);
v___x_266_ = v_reuseFailAlloc_267_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
return v___x_266_;
}
}
else
{
lean_object* v___x_269_; 
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 1, v_buckets_x27_257_);
lean_ctor_set(v___x_237_, 0, v_size_x27_255_);
v___x_269_ = v___x_237_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v_size_x27_255_);
lean_ctor_set(v_reuseFailAlloc_270_, 1, v_buckets_x27_257_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
}
else
{
lean_object* v___x_271_; lean_object* v_buckets_x27_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_276_; 
lean_inc(v_bkt_252_);
v___x_271_ = lean_box(0);
v_buckets_x27_272_ = lean_array_uset(v_buckets_235_, v___x_251_, v___x_271_);
v___x_273_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3___redArg(v_a_232_, v_b_233_, v_bkt_252_);
v___x_274_ = lean_array_uset(v_buckets_x27_272_, v___x_251_, v___x_273_);
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 1, v___x_274_);
v___x_276_ = v___x_237_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v_size_234_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v___x_274_);
v___x_276_ = v_reuseFailAlloc_277_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
return v___x_276_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(lean_object* v_e_285_, lean_object* v_a_286_){
_start:
{
lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_294_ = l_Lean_Expr_cleanupAnnotations(v_e_285_);
v___x_295_ = l_Lean_Expr_isApp(v___x_294_);
if (v___x_295_ == 0)
{
lean_dec_ref(v___x_294_);
goto v___jp_291_;
}
else
{
lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_296_ = l_Lean_Expr_appFnCleanup___redArg(v___x_294_);
lean_dec_ref(v___x_294_);
v___x_297_ = l_Lean_Expr_isApp(v___x_296_);
if (v___x_297_ == 0)
{
lean_dec_ref(v___x_296_);
goto v___jp_291_;
}
else
{
lean_object* v___x_298_; uint8_t v___x_299_; 
v___x_298_ = l_Lean_Expr_appFnCleanup___redArg(v___x_296_);
lean_dec_ref(v___x_296_);
v___x_299_ = l_Lean_Expr_isApp(v___x_298_);
if (v___x_299_ == 0)
{
lean_dec_ref(v___x_298_);
goto v___jp_291_;
}
else
{
lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_300_ = l_Lean_Expr_appFnCleanup___redArg(v___x_298_);
lean_dec_ref(v___x_298_);
v___x_301_ = l_Lean_Expr_isApp(v___x_300_);
if (v___x_301_ == 0)
{
lean_dec_ref(v___x_300_);
goto v___jp_291_;
}
else
{
lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_302_ = l_Lean_Expr_appFnCleanup___redArg(v___x_300_);
v___x_303_ = l_Lean_Expr_isApp(v___x_302_);
if (v___x_303_ == 0)
{
lean_dec_ref(v___x_302_);
lean_dec_ref(v___x_300_);
goto v___jp_291_;
}
else
{
lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v___x_306_; 
v___x_304_ = l_Lean_Expr_appFnCleanup___redArg(v___x_302_);
lean_dec_ref(v___x_302_);
v___x_305_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__1));
v___x_306_ = l_Lean_Expr_isConstOf(v___x_304_, v___x_305_);
lean_dec_ref(v___x_304_);
if (v___x_306_ == 0)
{
lean_dec_ref(v___x_300_);
goto v___jp_291_;
}
else
{
lean_object* v_arg_307_; lean_object* v___x_308_; uint8_t v___x_309_; 
v_arg_307_ = lean_ctor_get(v___x_300_, 1);
lean_inc_ref(v_arg_307_);
lean_dec_ref(v___x_300_);
v___x_308_ = l_Lean_Expr_cleanupAnnotations(v_arg_307_);
lean_dec_ref(v_arg_307_);
v___x_309_ = l_Lean_Expr_isApp(v___x_308_);
if (v___x_309_ == 0)
{
lean_dec_ref(v___x_308_);
goto v___jp_288_;
}
else
{
lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_310_ = l_Lean_Expr_appFnCleanup___redArg(v___x_308_);
v___x_311_ = l_Lean_Expr_isApp(v___x_310_);
if (v___x_311_ == 0)
{
lean_dec_ref(v___x_310_);
lean_dec_ref(v___x_308_);
goto v___jp_288_;
}
else
{
lean_object* v___x_312_; uint8_t v___x_313_; 
v___x_312_ = l_Lean_Expr_appFnCleanup___redArg(v___x_310_);
v___x_313_ = l_Lean_Expr_isApp(v___x_312_);
if (v___x_313_ == 0)
{
lean_dec_ref(v___x_312_);
lean_dec_ref(v___x_310_);
lean_dec_ref(v___x_308_);
goto v___jp_288_;
}
else
{
lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_314_ = l_Lean_Expr_appFnCleanup___redArg(v___x_312_);
lean_dec_ref(v___x_312_);
v___x_315_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_316_ = l_Lean_Expr_isConstOf(v___x_314_, v___x_315_);
lean_dec_ref(v___x_314_);
if (v___x_316_ == 0)
{
lean_dec_ref(v___x_310_);
lean_dec_ref(v___x_308_);
goto v___jp_288_;
}
else
{
lean_object* v_arg_317_; 
v_arg_317_ = lean_ctor_get(v___x_310_, 1);
lean_inc_ref(v_arg_317_);
lean_dec_ref(v___x_310_);
if (lean_obj_tag(v_arg_317_) == 1)
{
lean_object* v_fvarId_318_; lean_object* v_arg_319_; uint8_t v___x_320_; 
v_fvarId_318_ = lean_ctor_get(v_arg_317_, 0);
lean_inc(v_fvarId_318_);
lean_dec_ref_known(v_arg_317_, 1);
v_arg_319_ = lean_ctor_get(v___x_308_, 1);
lean_inc_ref(v_arg_319_);
lean_dec_ref(v___x_308_);
v___x_320_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(v_arg_319_);
lean_dec_ref(v_arg_319_);
if (v___x_320_ == 0)
{
lean_object* v___x_321_; lean_object* v___x_322_; 
lean_dec(v_fvarId_318_);
v___x_321_ = lean_box(0);
v___x_322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
return v___x_322_;
}
else
{
lean_object* v___x_323_; lean_object* v_fst_325_; lean_object* v_snd_326_; lean_object* v___x_329_; uint8_t v___x_330_; 
v___x_323_ = lean_st_ref_take(v_a_286_);
v___x_329_ = lean_box(0);
v___x_330_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v___x_323_, v_fvarId_318_);
if (v___x_330_ == 0)
{
lean_object* v_size_331_; lean_object* v___x_332_; 
v_size_331_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_size_331_);
v___x_332_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1___redArg(v___x_323_, v_fvarId_318_, v_size_331_);
v_fst_325_ = v___x_329_;
v_snd_326_ = v___x_332_;
goto v___jp_324_;
}
else
{
lean_dec(v_fvarId_318_);
v_fst_325_ = v___x_329_;
v_snd_326_ = v___x_323_;
goto v___jp_324_;
}
v___jp_324_:
{
lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_327_ = lean_st_ref_put(v_a_286_, v_snd_326_);
v___x_328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_328_, 0, v_fst_325_);
return v___x_328_;
}
}
}
else
{
lean_object* v___x_333_; lean_object* v___x_334_; 
lean_dec_ref(v_arg_317_);
lean_dec_ref(v___x_308_);
v___x_333_ = lean_box(0);
v___x_334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
return v___x_334_;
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
v___jp_288_:
{
lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_289_ = lean_box(0);
v___x_290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
return v___x_290_;
}
v___jp_291_:
{
lean_object* v___x_292_; lean_object* v___x_293_; 
v___x_292_ = lean_box(0);
v___x_293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_293_, 0, v___x_292_);
return v___x_293_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___boxed(lean_object* v_e_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
lean_object* v_res_338_; 
v_res_338_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(v_e_335_, v_a_336_);
lean_dec(v_a_336_);
lean_dec_ref(v_e_335_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit(lean_object* v_e_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_){
_start:
{
lean_object* v___x_346_; 
v___x_346_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(v_e_339_, v_a_340_);
return v___x_346_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___boxed(lean_object* v_e_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit(v_e_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_);
lean_dec(v_a_352_);
lean_dec_ref(v_a_351_);
lean_dec(v_a_350_);
lean_dec_ref(v_a_349_);
lean_dec(v_a_348_);
lean_dec_ref(v_e_347_);
return v_res_354_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0(lean_object* v_00_u03b2_355_, lean_object* v_m_356_, lean_object* v_a_357_){
_start:
{
uint8_t v___x_358_; 
v___x_358_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_m_356_, v_a_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___boxed(lean_object* v_00_u03b2_359_, lean_object* v_m_360_, lean_object* v_a_361_){
_start:
{
uint8_t v_res_362_; lean_object* v_r_363_; 
v_res_362_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0(v_00_u03b2_359_, v_m_360_, v_a_361_);
lean_dec(v_a_361_);
lean_dec_ref(v_m_360_);
v_r_363_ = lean_box(v_res_362_);
return v_r_363_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1(lean_object* v_00_u03b2_364_, lean_object* v_m_365_, lean_object* v_a_366_, lean_object* v_b_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1___redArg(v_m_365_, v_a_366_, v_b_367_);
return v___x_368_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0(lean_object* v_00_u03b2_369_, lean_object* v_a_370_, lean_object* v_x_371_){
_start:
{
uint8_t v___x_372_; 
v___x_372_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___redArg(v_a_370_, v_x_371_);
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_373_, lean_object* v_a_374_, lean_object* v_x_375_){
_start:
{
uint8_t v_res_376_; lean_object* v_r_377_; 
v_res_376_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0_spec__0(v_00_u03b2_373_, v_a_374_, v_x_375_);
lean_dec(v_x_375_);
lean_dec(v_a_374_);
v_r_377_ = lean_box(v_res_376_);
return v_r_377_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2(lean_object* v_00_u03b2_378_, lean_object* v_data_379_){
_start:
{
lean_object* v___x_380_; 
v___x_380_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2___redArg(v_data_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3(lean_object* v_00_u03b2_381_, lean_object* v_a_382_, lean_object* v_b_383_, lean_object* v_x_384_){
_start:
{
lean_object* v___x_385_; 
v___x_385_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__3___redArg(v_a_382_, v_b_383_, v_x_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_386_, lean_object* v_i_387_, lean_object* v_source_388_, lean_object* v_target_389_){
_start:
{
lean_object* v___x_390_; 
v___x_390_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3___redArg(v_i_387_, v_source_388_, v_target_389_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_391_, lean_object* v_x_392_, lean_object* v_x_393_){
_start:
{
lean_object* v___x_394_; 
v___x_394_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__1_spec__2_spec__3_spec__4___redArg(v_x_392_, v_x_393_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0(lean_object* v_e_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_){
_start:
{
lean_object* v___x_402_; lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_411_; 
v___x_402_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg(v_e_395_, v___y_396_);
v_isSharedCheck_411_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_411_ == 0)
{
lean_object* v_unused_412_; 
v_unused_412_ = lean_ctor_get(v___x_402_, 0);
lean_dec(v_unused_412_);
v___x_404_ = v___x_402_;
v_isShared_405_ = v_isSharedCheck_411_;
goto v_resetjp_403_;
}
else
{
lean_dec(v___x_402_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_411_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
uint8_t v___x_406_; lean_object* v___x_407_; lean_object* v___x_409_; 
v___x_406_ = 1;
v___x_407_ = lean_box(v___x_406_);
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 0, v___x_407_);
v___x_409_ = v___x_404_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v___x_407_);
v___x_409_ = v_reuseFailAlloc_410_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
return v___x_409_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0___boxed(lean_object* v_e_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
lean_object* v_res_420_; 
v_res_420_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___lam__0(v_e_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
lean_dec(v___y_418_);
lean_dec_ref(v___y_417_);
lean_dec(v___y_416_);
lean_dec_ref(v___y_415_);
lean_dec(v___y_414_);
lean_dec_ref(v_e_413_);
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(lean_object* v_a_421_, lean_object* v_x_422_){
_start:
{
if (lean_obj_tag(v_x_422_) == 0)
{
lean_object* v___x_423_; 
v___x_423_ = lean_box(0);
return v___x_423_;
}
else
{
lean_object* v_key_424_; lean_object* v_value_425_; lean_object* v_tail_426_; uint8_t v___x_427_; 
v_key_424_ = lean_ctor_get(v_x_422_, 0);
v_value_425_ = lean_ctor_get(v_x_422_, 1);
v_tail_426_ = lean_ctor_get(v_x_422_, 2);
v___x_427_ = lean_expr_eqv(v_key_424_, v_a_421_);
if (v___x_427_ == 0)
{
v_x_422_ = v_tail_426_;
goto _start;
}
else
{
lean_object* v___x_429_; 
lean_inc(v_value_425_);
v___x_429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_429_, 0, v_value_425_);
return v___x_429_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_a_430_, lean_object* v_x_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(v_a_430_, v_x_431_);
lean_dec(v_x_431_);
lean_dec_ref(v_a_430_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(lean_object* v_m_433_, lean_object* v_a_434_){
_start:
{
lean_object* v_buckets_435_; lean_object* v___x_436_; uint64_t v___x_437_; uint64_t v___x_438_; uint64_t v___x_439_; uint64_t v_fold_440_; uint64_t v___x_441_; uint64_t v___x_442_; uint64_t v___x_443_; size_t v___x_444_; size_t v___x_445_; size_t v___x_446_; size_t v___x_447_; size_t v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; 
v_buckets_435_ = lean_ctor_get(v_m_433_, 1);
v___x_436_ = lean_array_get_size(v_buckets_435_);
v___x_437_ = l_Lean_Expr_hash(v_a_434_);
v___x_438_ = 32ULL;
v___x_439_ = lean_uint64_shift_right(v___x_437_, v___x_438_);
v_fold_440_ = lean_uint64_xor(v___x_437_, v___x_439_);
v___x_441_ = 16ULL;
v___x_442_ = lean_uint64_shift_right(v_fold_440_, v___x_441_);
v___x_443_ = lean_uint64_xor(v_fold_440_, v___x_442_);
v___x_444_ = lean_uint64_to_usize(v___x_443_);
v___x_445_ = lean_usize_of_nat(v___x_436_);
v___x_446_ = ((size_t)1ULL);
v___x_447_ = lean_usize_sub(v___x_445_, v___x_446_);
v___x_448_ = lean_usize_land(v___x_444_, v___x_447_);
v___x_449_ = lean_array_uget_borrowed(v_buckets_435_, v___x_448_);
v___x_450_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(v_a_434_, v___x_449_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg___boxed(lean_object* v_m_451_, lean_object* v_a_452_){
_start:
{
lean_object* v_res_453_; 
v_res_453_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(v_m_451_, v_a_452_);
lean_dec_ref(v_a_452_);
lean_dec_ref(v_m_451_);
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_x_454_, lean_object* v_x_455_){
_start:
{
if (lean_obj_tag(v_x_455_) == 0)
{
return v_x_454_;
}
else
{
lean_object* v_key_456_; lean_object* v_value_457_; lean_object* v_tail_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_481_; 
v_key_456_ = lean_ctor_get(v_x_455_, 0);
v_value_457_ = lean_ctor_get(v_x_455_, 1);
v_tail_458_ = lean_ctor_get(v_x_455_, 2);
v_isSharedCheck_481_ = !lean_is_exclusive(v_x_455_);
if (v_isSharedCheck_481_ == 0)
{
v___x_460_ = v_x_455_;
v_isShared_461_ = v_isSharedCheck_481_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_tail_458_);
lean_inc(v_value_457_);
lean_inc(v_key_456_);
lean_dec(v_x_455_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_481_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_462_; uint64_t v___x_463_; uint64_t v___x_464_; uint64_t v___x_465_; uint64_t v_fold_466_; uint64_t v___x_467_; uint64_t v___x_468_; uint64_t v___x_469_; size_t v___x_470_; size_t v___x_471_; size_t v___x_472_; size_t v___x_473_; size_t v___x_474_; lean_object* v___x_475_; lean_object* v___x_477_; 
v___x_462_ = lean_array_get_size(v_x_454_);
v___x_463_ = l_Lean_Expr_hash(v_key_456_);
v___x_464_ = 32ULL;
v___x_465_ = lean_uint64_shift_right(v___x_463_, v___x_464_);
v_fold_466_ = lean_uint64_xor(v___x_463_, v___x_465_);
v___x_467_ = 16ULL;
v___x_468_ = lean_uint64_shift_right(v_fold_466_, v___x_467_);
v___x_469_ = lean_uint64_xor(v_fold_466_, v___x_468_);
v___x_470_ = lean_uint64_to_usize(v___x_469_);
v___x_471_ = lean_usize_of_nat(v___x_462_);
v___x_472_ = ((size_t)1ULL);
v___x_473_ = lean_usize_sub(v___x_471_, v___x_472_);
v___x_474_ = lean_usize_land(v___x_470_, v___x_473_);
v___x_475_ = lean_array_uget_borrowed(v_x_454_, v___x_474_);
lean_inc(v___x_475_);
if (v_isShared_461_ == 0)
{
lean_ctor_set(v___x_460_, 2, v___x_475_);
v___x_477_ = v___x_460_;
goto v_reusejp_476_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v_key_456_);
lean_ctor_set(v_reuseFailAlloc_480_, 1, v_value_457_);
lean_ctor_set(v_reuseFailAlloc_480_, 2, v___x_475_);
v___x_477_ = v_reuseFailAlloc_480_;
goto v_reusejp_476_;
}
v_reusejp_476_:
{
lean_object* v___x_478_; 
v___x_478_ = lean_array_uset(v_x_454_, v___x_474_, v___x_477_);
v_x_454_ = v___x_478_;
v_x_455_ = v_tail_458_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5___redArg(lean_object* v_i_482_, lean_object* v_source_483_, lean_object* v_target_484_){
_start:
{
lean_object* v___x_485_; uint8_t v___x_486_; 
v___x_485_ = lean_array_get_size(v_source_483_);
v___x_486_ = lean_nat_dec_lt(v_i_482_, v___x_485_);
if (v___x_486_ == 0)
{
lean_dec_ref(v_source_483_);
lean_dec(v_i_482_);
return v_target_484_;
}
else
{
lean_object* v_es_487_; lean_object* v___x_488_; lean_object* v_source_489_; lean_object* v_target_490_; lean_object* v___x_491_; lean_object* v___x_492_; 
v_es_487_ = lean_array_fget(v_source_483_, v_i_482_);
v___x_488_ = lean_box(0);
v_source_489_ = lean_array_fset(v_source_483_, v_i_482_, v___x_488_);
v_target_490_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(v_target_484_, v_es_487_);
v___x_491_ = lean_unsigned_to_nat(1u);
v___x_492_ = lean_nat_add(v_i_482_, v___x_491_);
lean_dec(v_i_482_);
v_i_482_ = v___x_492_;
v_source_483_ = v_source_489_;
v_target_484_ = v_target_490_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4___redArg(lean_object* v_data_494_){
_start:
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v_nbuckets_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
v___x_495_ = lean_array_get_size(v_data_494_);
v___x_496_ = lean_unsigned_to_nat(2u);
v_nbuckets_497_ = lean_nat_mul(v___x_495_, v___x_496_);
v___x_498_ = lean_unsigned_to_nat(0u);
v___x_499_ = lean_box(0);
v___x_500_ = lean_mk_array(v_nbuckets_497_, v___x_499_);
v___x_501_ = lean_array_propagate_mark(v_data_494_, v___x_500_);
v___x_502_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5___redArg(v___x_498_, v_data_494_, v___x_501_);
return v___x_502_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(lean_object* v_a_503_, lean_object* v_x_504_){
_start:
{
if (lean_obj_tag(v_x_504_) == 0)
{
uint8_t v___x_505_; 
v___x_505_ = 0;
return v___x_505_;
}
else
{
lean_object* v_key_506_; lean_object* v_tail_507_; uint8_t v___x_508_; 
v_key_506_ = lean_ctor_get(v_x_504_, 0);
v_tail_507_ = lean_ctor_get(v_x_504_, 2);
v___x_508_ = lean_expr_eqv(v_key_506_, v_a_503_);
if (v___x_508_ == 0)
{
v_x_504_ = v_tail_507_;
goto _start;
}
else
{
return v___x_508_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_a_510_, lean_object* v_x_511_){
_start:
{
uint8_t v_res_512_; lean_object* v_r_513_; 
v_res_512_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(v_a_510_, v_x_511_);
lean_dec(v_x_511_);
lean_dec_ref(v_a_510_);
v_r_513_ = lean_box(v_res_512_);
return v_r_513_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(lean_object* v_a_514_, lean_object* v_b_515_, lean_object* v_x_516_){
_start:
{
if (lean_obj_tag(v_x_516_) == 0)
{
lean_dec(v_b_515_);
lean_dec_ref(v_a_514_);
return v_x_516_;
}
else
{
lean_object* v_key_517_; lean_object* v_value_518_; lean_object* v_tail_519_; lean_object* v___x_521_; uint8_t v_isShared_522_; uint8_t v_isSharedCheck_531_; 
v_key_517_ = lean_ctor_get(v_x_516_, 0);
v_value_518_ = lean_ctor_get(v_x_516_, 1);
v_tail_519_ = lean_ctor_get(v_x_516_, 2);
v_isSharedCheck_531_ = !lean_is_exclusive(v_x_516_);
if (v_isSharedCheck_531_ == 0)
{
v___x_521_ = v_x_516_;
v_isShared_522_ = v_isSharedCheck_531_;
goto v_resetjp_520_;
}
else
{
lean_inc(v_tail_519_);
lean_inc(v_value_518_);
lean_inc(v_key_517_);
lean_dec(v_x_516_);
v___x_521_ = lean_box(0);
v_isShared_522_ = v_isSharedCheck_531_;
goto v_resetjp_520_;
}
v_resetjp_520_:
{
uint8_t v___x_523_; 
v___x_523_ = lean_expr_eqv(v_key_517_, v_a_514_);
if (v___x_523_ == 0)
{
lean_object* v___x_524_; lean_object* v___x_526_; 
v___x_524_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(v_a_514_, v_b_515_, v_tail_519_);
if (v_isShared_522_ == 0)
{
lean_ctor_set(v___x_521_, 2, v___x_524_);
v___x_526_ = v___x_521_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_key_517_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v_value_518_);
lean_ctor_set(v_reuseFailAlloc_527_, 2, v___x_524_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
else
{
lean_object* v___x_529_; 
lean_dec(v_value_518_);
lean_dec(v_key_517_);
if (v_isShared_522_ == 0)
{
lean_ctor_set(v___x_521_, 1, v_b_515_);
lean_ctor_set(v___x_521_, 0, v_a_514_);
v___x_529_ = v___x_521_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_a_514_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v_b_515_);
lean_ctor_set(v_reuseFailAlloc_530_, 2, v_tail_519_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1___redArg(lean_object* v_m_532_, lean_object* v_a_533_, lean_object* v_b_534_){
_start:
{
lean_object* v_size_535_; lean_object* v_buckets_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_579_; 
v_size_535_ = lean_ctor_get(v_m_532_, 0);
v_buckets_536_ = lean_ctor_get(v_m_532_, 1);
v_isSharedCheck_579_ = !lean_is_exclusive(v_m_532_);
if (v_isSharedCheck_579_ == 0)
{
v___x_538_ = v_m_532_;
v_isShared_539_ = v_isSharedCheck_579_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_buckets_536_);
lean_inc(v_size_535_);
lean_dec(v_m_532_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_579_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_540_; uint64_t v___x_541_; uint64_t v___x_542_; uint64_t v___x_543_; uint64_t v_fold_544_; uint64_t v___x_545_; uint64_t v___x_546_; uint64_t v___x_547_; size_t v___x_548_; size_t v___x_549_; size_t v___x_550_; size_t v___x_551_; size_t v___x_552_; lean_object* v_bkt_553_; uint8_t v___x_554_; 
v___x_540_ = lean_array_get_size(v_buckets_536_);
v___x_541_ = l_Lean_Expr_hash(v_a_533_);
v___x_542_ = 32ULL;
v___x_543_ = lean_uint64_shift_right(v___x_541_, v___x_542_);
v_fold_544_ = lean_uint64_xor(v___x_541_, v___x_543_);
v___x_545_ = 16ULL;
v___x_546_ = lean_uint64_shift_right(v_fold_544_, v___x_545_);
v___x_547_ = lean_uint64_xor(v_fold_544_, v___x_546_);
v___x_548_ = lean_uint64_to_usize(v___x_547_);
v___x_549_ = lean_usize_of_nat(v___x_540_);
v___x_550_ = ((size_t)1ULL);
v___x_551_ = lean_usize_sub(v___x_549_, v___x_550_);
v___x_552_ = lean_usize_land(v___x_548_, v___x_551_);
v_bkt_553_ = lean_array_uget_borrowed(v_buckets_536_, v___x_552_);
v___x_554_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(v_a_533_, v_bkt_553_);
if (v___x_554_ == 0)
{
lean_object* v___x_555_; lean_object* v_size_x27_556_; lean_object* v___x_557_; lean_object* v_buckets_x27_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_555_ = lean_unsigned_to_nat(1u);
v_size_x27_556_ = lean_nat_add(v_size_535_, v___x_555_);
lean_dec(v_size_535_);
lean_inc(v_bkt_553_);
v___x_557_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_557_, 0, v_a_533_);
lean_ctor_set(v___x_557_, 1, v_b_534_);
lean_ctor_set(v___x_557_, 2, v_bkt_553_);
v_buckets_x27_558_ = lean_array_uset(v_buckets_536_, v___x_552_, v___x_557_);
v___x_559_ = lean_unsigned_to_nat(4u);
v___x_560_ = lean_nat_mul(v_size_x27_556_, v___x_559_);
v___x_561_ = lean_unsigned_to_nat(3u);
v___x_562_ = lean_nat_div(v___x_560_, v___x_561_);
lean_dec(v___x_560_);
v___x_563_ = lean_array_get_size(v_buckets_x27_558_);
v___x_564_ = lean_nat_dec_le(v___x_562_, v___x_563_);
lean_dec(v___x_562_);
if (v___x_564_ == 0)
{
lean_object* v_val_565_; lean_object* v___x_567_; 
v_val_565_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4___redArg(v_buckets_x27_558_);
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 1, v_val_565_);
lean_ctor_set(v___x_538_, 0, v_size_x27_556_);
v___x_567_ = v___x_538_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_size_x27_556_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v_val_565_);
v___x_567_ = v_reuseFailAlloc_568_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
return v___x_567_;
}
}
else
{
lean_object* v___x_570_; 
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 1, v_buckets_x27_558_);
lean_ctor_set(v___x_538_, 0, v_size_x27_556_);
v___x_570_ = v___x_538_;
goto v_reusejp_569_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v_size_x27_556_);
lean_ctor_set(v_reuseFailAlloc_571_, 1, v_buckets_x27_558_);
v___x_570_ = v_reuseFailAlloc_571_;
goto v_reusejp_569_;
}
v_reusejp_569_:
{
return v___x_570_;
}
}
}
else
{
lean_object* v___x_572_; lean_object* v_buckets_x27_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_577_; 
lean_inc(v_bkt_553_);
v___x_572_ = lean_box(0);
v_buckets_x27_573_ = lean_array_uset(v_buckets_536_, v___x_552_, v___x_572_);
v___x_574_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(v_a_533_, v_b_534_, v_bkt_553_);
v___x_575_ = lean_array_uset(v_buckets_x27_573_, v___x_552_, v___x_574_);
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 1, v___x_575_);
v___x_577_ = v___x_538_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_578_; 
v_reuseFailAlloc_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_578_, 0, v_size_535_);
lean_ctor_set(v_reuseFailAlloc_578_, 1, v___x_575_);
v___x_577_ = v_reuseFailAlloc_578_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
return v___x_577_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(lean_object* v_g_580_, lean_object* v_e_581_, lean_object* v_a_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v_a_590_; lean_object* v___y_596_; lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_598_ = lean_st_ref_get(v_a_582_);
v___x_599_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(v___x_598_, v_e_581_);
lean_dec(v___x_598_);
if (lean_obj_tag(v___x_599_) == 0)
{
lean_object* v___x_600_; 
lean_inc_ref(v_g_580_);
lean_inc(v___y_587_);
lean_inc_ref(v___y_586_);
lean_inc(v___y_585_);
lean_inc_ref(v___y_584_);
lean_inc(v___y_583_);
lean_inc_ref(v_e_581_);
v___x_600_ = lean_apply_7(v_g_580_, v_e_581_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, lean_box(0));
if (lean_obj_tag(v___x_600_) == 0)
{
lean_object* v_a_601_; lean_object* v_d_603_; lean_object* v_b_604_; lean_object* v___y_605_; uint8_t v___x_608_; 
v_a_601_ = lean_ctor_get(v___x_600_, 0);
lean_inc(v_a_601_);
lean_dec_ref_known(v___x_600_, 1);
v___x_608_ = lean_unbox(v_a_601_);
lean_dec(v_a_601_);
if (v___x_608_ == 0)
{
lean_object* v___x_609_; 
lean_dec_ref(v_g_580_);
v___x_609_ = lean_box(0);
v_a_590_ = v___x_609_;
goto v___jp_589_;
}
else
{
switch(lean_obj_tag(v_e_581_))
{
case 7:
{
lean_object* v_binderType_610_; lean_object* v_body_611_; 
v_binderType_610_ = lean_ctor_get(v_e_581_, 1);
v_body_611_ = lean_ctor_get(v_e_581_, 2);
lean_inc_ref(v_body_611_);
lean_inc_ref(v_binderType_610_);
v_d_603_ = v_binderType_610_;
v_b_604_ = v_body_611_;
v___y_605_ = v_a_582_;
goto v___jp_602_;
}
case 6:
{
lean_object* v_binderType_612_; lean_object* v_body_613_; 
v_binderType_612_ = lean_ctor_get(v_e_581_, 1);
v_body_613_ = lean_ctor_get(v_e_581_, 2);
lean_inc_ref(v_body_613_);
lean_inc_ref(v_binderType_612_);
v_d_603_ = v_binderType_612_;
v_b_604_ = v_body_613_;
v___y_605_ = v_a_582_;
goto v___jp_602_;
}
case 8:
{
lean_object* v_type_614_; lean_object* v_value_615_; lean_object* v_body_616_; lean_object* v___x_617_; 
v_type_614_ = lean_ctor_get(v_e_581_, 1);
v_value_615_ = lean_ctor_get(v_e_581_, 2);
v_body_616_ = lean_ctor_get(v_e_581_, 3);
lean_inc_ref(v_type_614_);
lean_inc_ref(v_g_580_);
v___x_617_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_580_, v_type_614_, v_a_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
if (lean_obj_tag(v___x_617_) == 0)
{
lean_object* v___x_618_; 
lean_dec_ref_known(v___x_617_, 1);
lean_inc_ref(v_value_615_);
lean_inc_ref(v_g_580_);
v___x_618_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_580_, v_value_615_, v_a_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
if (lean_obj_tag(v___x_618_) == 0)
{
lean_object* v___x_619_; 
lean_dec_ref_known(v___x_618_, 1);
lean_inc_ref(v_body_616_);
v___x_619_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_580_, v_body_616_, v_a_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v___y_596_ = v___x_619_;
goto v___jp_595_;
}
else
{
lean_dec_ref_known(v_e_581_, 4);
lean_dec_ref(v_g_580_);
return v___x_618_;
}
}
else
{
lean_dec_ref_known(v_e_581_, 4);
lean_dec_ref(v_g_580_);
return v___x_617_;
}
}
case 5:
{
lean_object* v_fn_620_; lean_object* v_arg_621_; lean_object* v___x_622_; 
v_fn_620_ = lean_ctor_get(v_e_581_, 0);
v_arg_621_ = lean_ctor_get(v_e_581_, 1);
lean_inc_ref(v_fn_620_);
lean_inc_ref(v_g_580_);
v___x_622_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_580_, v_fn_620_, v_a_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
if (lean_obj_tag(v___x_622_) == 0)
{
lean_object* v___x_623_; 
lean_dec_ref_known(v___x_622_, 1);
lean_inc_ref(v_arg_621_);
v___x_623_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_580_, v_arg_621_, v_a_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v___y_596_ = v___x_623_;
goto v___jp_595_;
}
else
{
lean_dec_ref_known(v_e_581_, 2);
lean_dec_ref(v_g_580_);
return v___x_622_;
}
}
case 10:
{
lean_object* v_expr_624_; lean_object* v___x_625_; 
v_expr_624_ = lean_ctor_get(v_e_581_, 1);
lean_inc_ref(v_expr_624_);
v___x_625_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_580_, v_expr_624_, v_a_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v___y_596_ = v___x_625_;
goto v___jp_595_;
}
case 11:
{
lean_object* v_struct_626_; lean_object* v___x_627_; 
v_struct_626_ = lean_ctor_get(v_e_581_, 2);
lean_inc_ref(v_struct_626_);
v___x_627_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_580_, v_struct_626_, v_a_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v___y_596_ = v___x_627_;
goto v___jp_595_;
}
default: 
{
lean_object* v___x_628_; 
lean_dec_ref(v_g_580_);
v___x_628_ = lean_box(0);
v_a_590_ = v___x_628_;
goto v___jp_589_;
}
}
}
v___jp_602_:
{
lean_object* v___x_606_; 
lean_inc_ref(v_g_580_);
v___x_606_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_580_, v_d_603_, v___y_605_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
if (lean_obj_tag(v___x_606_) == 0)
{
lean_object* v___x_607_; 
lean_dec_ref_known(v___x_606_, 1);
v___x_607_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_580_, v_b_604_, v___y_605_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v___y_596_ = v___x_607_;
goto v___jp_595_;
}
else
{
lean_dec_ref(v_b_604_);
lean_dec_ref(v_e_581_);
lean_dec_ref(v_g_580_);
return v___x_606_;
}
}
}
else
{
lean_object* v_a_629_; lean_object* v___x_631_; uint8_t v_isShared_632_; uint8_t v_isSharedCheck_636_; 
lean_dec_ref(v_e_581_);
lean_dec_ref(v_g_580_);
v_a_629_ = lean_ctor_get(v___x_600_, 0);
v_isSharedCheck_636_ = !lean_is_exclusive(v___x_600_);
if (v_isSharedCheck_636_ == 0)
{
v___x_631_ = v___x_600_;
v_isShared_632_ = v_isSharedCheck_636_;
goto v_resetjp_630_;
}
else
{
lean_inc(v_a_629_);
lean_dec(v___x_600_);
v___x_631_ = lean_box(0);
v_isShared_632_ = v_isSharedCheck_636_;
goto v_resetjp_630_;
}
v_resetjp_630_:
{
lean_object* v___x_634_; 
if (v_isShared_632_ == 0)
{
v___x_634_ = v___x_631_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v_a_629_);
v___x_634_ = v_reuseFailAlloc_635_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
return v___x_634_;
}
}
}
}
else
{
lean_object* v_val_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_644_; 
lean_dec_ref(v_e_581_);
lean_dec_ref(v_g_580_);
v_val_637_ = lean_ctor_get(v___x_599_, 0);
v_isSharedCheck_644_ = !lean_is_exclusive(v___x_599_);
if (v_isSharedCheck_644_ == 0)
{
v___x_639_ = v___x_599_;
v_isShared_640_ = v_isSharedCheck_644_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_val_637_);
lean_dec(v___x_599_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_644_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_642_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set_tag(v___x_639_, 0);
v___x_642_ = v___x_639_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v_val_637_);
v___x_642_ = v_reuseFailAlloc_643_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
return v___x_642_;
}
}
}
v___jp_589_:
{
lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_591_ = lean_st_ref_take(v_a_582_);
v___x_592_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1___redArg(v___x_591_, v_e_581_, v_a_590_);
v___x_593_ = lean_st_ref_put(v_a_582_, v___x_592_);
v___x_594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_594_, 0, v_a_590_);
return v___x_594_;
}
v___jp_595_:
{
if (lean_obj_tag(v___y_596_) == 0)
{
lean_object* v_a_597_; 
v_a_597_ = lean_ctor_get(v___y_596_, 0);
lean_inc(v_a_597_);
lean_dec_ref_known(v___y_596_, 1);
v_a_590_ = v_a_597_;
goto v___jp_589_;
}
else
{
lean_dec_ref(v_e_581_);
return v___y_596_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0___boxed(lean_object* v_g_645_, lean_object* v_e_646_, lean_object* v_a_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
lean_object* v_res_654_; 
v_res_654_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v_g_645_, v_e_646_, v_a_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
lean_dec(v___y_652_);
lean_dec_ref(v___y_651_);
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
lean_dec(v___y_648_);
lean_dec(v_a_647_);
return v_res_654_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1(void){
_start:
{
lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_656_ = lean_box(0);
v___x_657_ = lean_unsigned_to_nat(16u);
v___x_658_ = lean_mk_array(v___x_657_, v___x_656_);
return v___x_658_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2(void){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_659_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__1);
v___x_660_ = lean_unsigned_to_nat(0u);
v___x_661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_661_, 0, v___x_660_);
lean_ctor_set(v___x_661_, 1, v___x_659_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(lean_object* v_tree_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_){
_start:
{
lean_object* v___f_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
v___f_668_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__0));
v___x_669_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___closed__2);
v___x_670_ = lean_st_mk_ref(v___x_669_);
v___x_671_ = lean_st_mk_ref(v___x_669_);
v___x_672_ = l_Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0(v___f_668_, v_tree_662_, v___x_671_, v___x_670_, v_a_663_, v_a_664_, v_a_665_, v_a_666_);
if (lean_obj_tag(v___x_672_) == 0)
{
lean_object* v___x_674_; uint8_t v_isShared_675_; uint8_t v_isSharedCheck_681_; 
v_isSharedCheck_681_ = !lean_is_exclusive(v___x_672_);
if (v_isSharedCheck_681_ == 0)
{
lean_object* v_unused_682_; 
v_unused_682_ = lean_ctor_get(v___x_672_, 0);
lean_dec(v_unused_682_);
v___x_674_ = v___x_672_;
v_isShared_675_ = v_isSharedCheck_681_;
goto v_resetjp_673_;
}
else
{
lean_dec(v___x_672_);
v___x_674_ = lean_box(0);
v_isShared_675_ = v_isSharedCheck_681_;
goto v_resetjp_673_;
}
v_resetjp_673_:
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_679_; 
v___x_676_ = lean_st_ref_get(v___x_671_);
lean_dec(v___x_671_);
lean_dec(v___x_676_);
v___x_677_ = lean_st_ref_get(v___x_670_);
lean_dec(v___x_670_);
if (v_isShared_675_ == 0)
{
lean_ctor_set(v___x_674_, 0, v___x_677_);
v___x_679_ = v___x_674_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_677_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
else
{
lean_object* v_a_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_690_; 
lean_dec(v___x_671_);
lean_dec(v___x_670_);
v_a_683_ = lean_ctor_get(v___x_672_, 0);
v_isSharedCheck_690_ = !lean_is_exclusive(v___x_672_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v___x_672_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_a_683_);
lean_dec(v___x_672_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_688_; 
if (v_isShared_686_ == 0)
{
v___x_688_ = v___x_685_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_a_683_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars___boxed(lean_object* v_tree_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_){
_start:
{
lean_object* v_res_697_; 
v_res_697_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(v_tree_691_, v_a_692_, v_a_693_, v_a_694_, v_a_695_);
lean_dec(v_a_695_);
lean_dec_ref(v_a_694_);
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0(lean_object* v_00_u03b2_698_, lean_object* v_m_699_, lean_object* v_a_700_){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___redArg(v_m_699_, v_a_700_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0___boxed(lean_object* v_00_u03b2_702_, lean_object* v_m_703_, lean_object* v_a_704_){
_start:
{
lean_object* v_res_705_; 
v_res_705_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0(v_00_u03b2_702_, v_m_703_, v_a_704_);
lean_dec_ref(v_a_704_);
lean_dec_ref(v_m_703_);
return v_res_705_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1(lean_object* v_00_u03b2_706_, lean_object* v_m_707_, lean_object* v_a_708_, lean_object* v_b_709_){
_start:
{
lean_object* v___x_710_; 
v___x_710_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1___redArg(v_m_707_, v_a_708_, v_b_709_);
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_711_, lean_object* v_a_712_, lean_object* v_x_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___redArg(v_a_712_, v_x_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_715_, lean_object* v_a_716_, lean_object* v_x_717_){
_start:
{
lean_object* v_res_718_; 
v_res_718_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__0_spec__1(v_00_u03b2_715_, v_a_716_, v_x_717_);
lean_dec(v_x_717_);
lean_dec_ref(v_a_716_);
return v_res_718_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_719_, lean_object* v_a_720_, lean_object* v_x_721_){
_start:
{
uint8_t v___x_722_; 
v___x_722_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___redArg(v_a_720_, v_x_721_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_723_, lean_object* v_a_724_, lean_object* v_x_725_){
_start:
{
uint8_t v_res_726_; lean_object* v_r_727_; 
v_res_726_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__3(v_00_u03b2_723_, v_a_724_, v_x_725_);
lean_dec(v_x_725_);
lean_dec_ref(v_a_724_);
v_r_727_ = lean_box(v_res_726_);
return v_r_727_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_728_, lean_object* v_data_729_){
_start:
{
lean_object* v___x_730_; 
v___x_730_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4___redArg(v_data_729_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_731_, lean_object* v_a_732_, lean_object* v_b_733_, lean_object* v_x_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__5___redArg(v_a_732_, v_b_733_, v_x_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5(lean_object* v_00_u03b2_736_, lean_object* v_i_737_, lean_object* v_source_738_, lean_object* v_target_739_){
_start:
{
lean_object* v___x_740_; 
v___x_740_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5___redArg(v_i_737_, v_source_738_, v_target_739_);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_741_, lean_object* v_x_742_, lean_object* v_x_743_){
_start:
{
lean_object* v___x_744_; 
v___x_744_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(v_x_742_, v_x_743_);
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(lean_object* v_varPos_747_, lean_object* v_lhs_748_, lean_object* v_rhs_749_, lean_object* v_tests_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_){
_start:
{
lean_object* v___y_757_; lean_object* v___y_758_; lean_object* v___y_781_; 
if (lean_obj_tag(v_lhs_748_) == 1)
{
lean_object* v_fvarId_789_; uint8_t v___x_790_; 
v_fvarId_789_ = lean_ctor_get(v_lhs_748_, 0);
lean_inc(v_fvarId_789_);
lean_dec_ref_known(v_lhs_748_, 1);
v___x_790_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_varPos_747_, v_fvarId_789_);
if (v___x_790_ == 0)
{
lean_object* v___x_791_; 
lean_dec(v_fvarId_789_);
lean_dec_ref(v_rhs_749_);
v___x_791_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_791_, 0, v_tests_750_);
return v___x_791_;
}
else
{
uint8_t v___x_792_; 
v___x_792_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(v_rhs_749_);
if (v___x_792_ == 0)
{
lean_object* v___x_793_; 
lean_dec(v_fvarId_789_);
lean_dec_ref(v_rhs_749_);
v___x_793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_793_, 0, v_tests_750_);
return v___x_793_;
}
else
{
lean_object* v___x_794_; 
v___x_794_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(v_fvarId_789_, v_rhs_749_, v_a_751_, v_a_752_, v_a_753_, v_a_754_);
if (lean_obj_tag(v___x_794_) == 0)
{
lean_object* v_a_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_803_; 
v_a_795_ = lean_ctor_get(v___x_794_, 0);
v_isSharedCheck_803_ = !lean_is_exclusive(v___x_794_);
if (v_isSharedCheck_803_ == 0)
{
v___x_797_ = v___x_794_;
v_isShared_798_ = v_isSharedCheck_803_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_a_795_);
lean_dec(v___x_794_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_803_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___x_799_; lean_object* v___x_801_; 
v___x_799_ = lean_array_push(v_tests_750_, v_a_795_);
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 0, v___x_799_);
v___x_801_ = v___x_797_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v___x_799_);
v___x_801_ = v_reuseFailAlloc_802_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
return v___x_801_;
}
}
}
else
{
lean_object* v_a_804_; lean_object* v___x_806_; uint8_t v_isShared_807_; uint8_t v_isSharedCheck_811_; 
lean_dec_ref(v_tests_750_);
v_a_804_ = lean_ctor_get(v___x_794_, 0);
v_isSharedCheck_811_ = !lean_is_exclusive(v___x_794_);
if (v_isSharedCheck_811_ == 0)
{
v___x_806_ = v___x_794_;
v_isShared_807_ = v_isSharedCheck_811_;
goto v_resetjp_805_;
}
else
{
lean_inc(v_a_804_);
lean_dec(v___x_794_);
v___x_806_ = lean_box(0);
v_isShared_807_ = v_isSharedCheck_811_;
goto v_resetjp_805_;
}
v_resetjp_805_:
{
lean_object* v___x_809_; 
if (v_isShared_807_ == 0)
{
v___x_809_ = v___x_806_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_810_; 
v_reuseFailAlloc_810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_810_, 0, v_a_804_);
v___x_809_ = v_reuseFailAlloc_810_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
return v___x_809_;
}
}
}
}
}
}
else
{
lean_object* v___x_812_; 
v___x_812_ = l_Lean_Expr_getAppFn(v_lhs_748_);
if (lean_obj_tag(v___x_812_) == 4)
{
lean_object* v_declName_813_; lean_object* v___x_814_; 
v_declName_813_ = lean_ctor_get(v___x_812_, 0);
lean_inc(v_declName_813_);
lean_dec_ref_known(v___x_812_, 2);
v___x_814_ = l_Lean_Expr_getAppFn(v_rhs_749_);
if (lean_obj_tag(v___x_814_) == 4)
{
lean_object* v_declName_815_; uint8_t v___x_816_; 
v_declName_815_ = lean_ctor_get(v___x_814_, 0);
lean_inc(v_declName_815_);
lean_dec_ref_known(v___x_814_, 2);
v___x_816_ = lean_name_eq(v_declName_813_, v_declName_815_);
lean_dec(v_declName_815_);
lean_dec(v_declName_813_);
if (v___x_816_ == 0)
{
lean_object* v___x_817_; 
lean_dec_ref(v_rhs_749_);
lean_dec_ref(v_lhs_748_);
v___x_817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_817_, 0, v_tests_750_);
return v___x_817_;
}
else
{
lean_object* v___x_818_; lean_object* v___x_819_; uint8_t v___x_820_; 
v___x_818_ = l_Lean_Expr_getAppNumArgs(v_lhs_748_);
v___x_819_ = l_Lean_Expr_getAppNumArgs(v_rhs_749_);
v___x_820_ = lean_nat_dec_eq(v___x_818_, v___x_819_);
lean_dec(v___x_818_);
if (v___x_820_ == 0)
{
lean_object* v___x_821_; 
lean_dec(v___x_819_);
lean_dec_ref(v_rhs_749_);
lean_dec_ref(v_lhs_748_);
v___x_821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_821_, 0, v_tests_750_);
return v___x_821_;
}
else
{
uint8_t v___x_822_; 
v___x_822_ = l_Lean_Expr_isApp(v_rhs_749_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; 
lean_dec(v___x_819_);
lean_dec_ref(v_rhs_749_);
v___x_823_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___closed__0));
v___y_781_ = v___x_823_;
goto v___jp_780_;
}
else
{
lean_object* v___x_824_; 
v___x_824_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_819_, v_rhs_749_);
lean_dec_ref(v_rhs_749_);
lean_dec(v___x_819_);
v___y_781_ = v___x_824_;
goto v___jp_780_;
}
}
}
}
else
{
lean_object* v___x_825_; 
lean_dec_ref(v___x_814_);
lean_dec(v_declName_813_);
lean_dec_ref(v_rhs_749_);
lean_dec_ref(v_lhs_748_);
v___x_825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_825_, 0, v_tests_750_);
return v___x_825_;
}
}
else
{
lean_object* v___x_826_; 
lean_dec_ref(v___x_812_);
lean_dec_ref(v_rhs_749_);
lean_dec_ref(v_lhs_748_);
v___x_826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_826_, 0, v_tests_750_);
return v___x_826_;
}
}
v___jp_756_:
{
lean_object* v___x_759_; size_t v_sz_760_; size_t v___x_761_; lean_object* v___x_762_; 
v___x_759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_759_, 0, v_tests_750_);
lean_ctor_set(v___x_759_, 1, v___y_757_);
v_sz_760_ = lean_array_size(v___y_758_);
v___x_761_ = ((size_t)0ULL);
v___x_762_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0(v_varPos_747_, v___y_758_, v_sz_760_, v___x_761_, v___x_759_, v_a_751_, v_a_752_, v_a_753_, v_a_754_);
lean_dec_ref(v___y_758_);
if (lean_obj_tag(v___x_762_) == 0)
{
lean_object* v_a_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_771_; 
v_a_763_ = lean_ctor_get(v___x_762_, 0);
v_isSharedCheck_771_ = !lean_is_exclusive(v___x_762_);
if (v_isSharedCheck_771_ == 0)
{
v___x_765_ = v___x_762_;
v_isShared_766_ = v_isSharedCheck_771_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_a_763_);
lean_dec(v___x_762_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_771_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v_fst_767_; lean_object* v___x_769_; 
v_fst_767_ = lean_ctor_get(v_a_763_, 0);
lean_inc(v_fst_767_);
lean_dec(v_a_763_);
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 0, v_fst_767_);
v___x_769_ = v___x_765_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v_fst_767_);
v___x_769_ = v_reuseFailAlloc_770_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
return v___x_769_;
}
}
}
else
{
lean_object* v_a_772_; lean_object* v___x_774_; uint8_t v_isShared_775_; uint8_t v_isSharedCheck_779_; 
v_a_772_ = lean_ctor_get(v___x_762_, 0);
v_isSharedCheck_779_ = !lean_is_exclusive(v___x_762_);
if (v_isSharedCheck_779_ == 0)
{
v___x_774_ = v___x_762_;
v_isShared_775_ = v_isSharedCheck_779_;
goto v_resetjp_773_;
}
else
{
lean_inc(v_a_772_);
lean_dec(v___x_762_);
v___x_774_ = lean_box(0);
v_isShared_775_ = v_isSharedCheck_779_;
goto v_resetjp_773_;
}
v_resetjp_773_:
{
lean_object* v___x_777_; 
if (v_isShared_775_ == 0)
{
v___x_777_ = v___x_774_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v_a_772_);
v___x_777_ = v_reuseFailAlloc_778_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
return v___x_777_;
}
}
}
}
v___jp_780_:
{
lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; uint8_t v___x_785_; 
v___x_782_ = lean_unsigned_to_nat(0u);
v___x_783_ = lean_array_get_size(v___y_781_);
v___x_784_ = l_Array_toSubarray___redArg(v___y_781_, v___x_782_, v___x_783_);
v___x_785_ = l_Lean_Expr_isApp(v_lhs_748_);
if (v___x_785_ == 0)
{
lean_object* v___x_786_; 
lean_dec_ref(v_lhs_748_);
v___x_786_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___closed__0));
v___y_757_ = v___x_784_;
v___y_758_ = v___x_786_;
goto v___jp_756_;
}
else
{
lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_787_ = l_Lean_Expr_getAppNumArgs(v_lhs_748_);
v___x_788_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_787_, v_lhs_748_);
lean_dec_ref(v_lhs_748_);
lean_dec(v___x_787_);
v___y_757_ = v___x_784_;
v___y_758_ = v___x_788_;
goto v___jp_756_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0(lean_object* v_varPos_827_, lean_object* v_as_828_, size_t v_sz_829_, size_t v_i_830_, lean_object* v_b_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
uint8_t v___x_837_; 
v___x_837_ = lean_usize_dec_lt(v_i_830_, v_sz_829_);
if (v___x_837_ == 0)
{
lean_object* v___x_838_; 
v___x_838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_838_, 0, v_b_831_);
return v___x_838_;
}
else
{
lean_object* v_snd_839_; lean_object* v_fst_840_; lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_882_; 
v_snd_839_ = lean_ctor_get(v_b_831_, 1);
v_fst_840_ = lean_ctor_get(v_b_831_, 0);
v_isSharedCheck_882_ = !lean_is_exclusive(v_b_831_);
if (v_isSharedCheck_882_ == 0)
{
v___x_842_ = v_b_831_;
v_isShared_843_ = v_isSharedCheck_882_;
goto v_resetjp_841_;
}
else
{
lean_inc(v_snd_839_);
lean_inc(v_fst_840_);
lean_dec(v_b_831_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_882_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v_array_844_; lean_object* v_start_845_; lean_object* v_stop_846_; uint8_t v___x_847_; 
v_array_844_ = lean_ctor_get(v_snd_839_, 0);
v_start_845_ = lean_ctor_get(v_snd_839_, 1);
v_stop_846_ = lean_ctor_get(v_snd_839_, 2);
v___x_847_ = lean_nat_dec_lt(v_start_845_, v_stop_846_);
if (v___x_847_ == 0)
{
lean_object* v___x_849_; 
if (v_isShared_843_ == 0)
{
v___x_849_ = v___x_842_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v_fst_840_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v_snd_839_);
v___x_849_ = v_reuseFailAlloc_851_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
lean_object* v___x_850_; 
v___x_850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_850_, 0, v___x_849_);
return v___x_850_;
}
}
else
{
lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_878_; 
lean_inc(v_stop_846_);
lean_inc(v_start_845_);
lean_inc_ref(v_array_844_);
v_isSharedCheck_878_ = !lean_is_exclusive(v_snd_839_);
if (v_isSharedCheck_878_ == 0)
{
lean_object* v_unused_879_; lean_object* v_unused_880_; lean_object* v_unused_881_; 
v_unused_879_ = lean_ctor_get(v_snd_839_, 2);
lean_dec(v_unused_879_);
v_unused_880_ = lean_ctor_get(v_snd_839_, 1);
lean_dec(v_unused_880_);
v_unused_881_ = lean_ctor_get(v_snd_839_, 0);
lean_dec(v_unused_881_);
v___x_853_ = v_snd_839_;
v_isShared_854_ = v_isSharedCheck_878_;
goto v_resetjp_852_;
}
else
{
lean_dec(v_snd_839_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_878_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
lean_object* v_a_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_860_; 
v_a_855_ = lean_array_uget_borrowed(v_as_828_, v_i_830_);
v___x_856_ = lean_array_fget(v_array_844_, v_start_845_);
v___x_857_ = lean_unsigned_to_nat(1u);
v___x_858_ = lean_nat_add(v_start_845_, v___x_857_);
lean_dec(v_start_845_);
if (v_isShared_854_ == 0)
{
lean_ctor_set(v___x_853_, 1, v___x_858_);
v___x_860_ = v___x_853_;
goto v_reusejp_859_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v_array_844_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v___x_858_);
lean_ctor_set(v_reuseFailAlloc_877_, 2, v_stop_846_);
v___x_860_ = v_reuseFailAlloc_877_;
goto v_reusejp_859_;
}
v_reusejp_859_:
{
lean_object* v___x_861_; 
lean_inc(v_a_855_);
v___x_861_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(v_varPos_827_, v_a_855_, v___x_856_, v_fst_840_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
if (lean_obj_tag(v___x_861_) == 0)
{
lean_object* v_a_862_; lean_object* v___x_864_; 
v_a_862_ = lean_ctor_get(v___x_861_, 0);
lean_inc(v_a_862_);
lean_dec_ref_known(v___x_861_, 1);
if (v_isShared_843_ == 0)
{
lean_ctor_set(v___x_842_, 1, v___x_860_);
lean_ctor_set(v___x_842_, 0, v_a_862_);
v___x_864_ = v___x_842_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v_a_862_);
lean_ctor_set(v_reuseFailAlloc_868_, 1, v___x_860_);
v___x_864_ = v_reuseFailAlloc_868_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
size_t v___x_865_; size_t v___x_866_; 
v___x_865_ = ((size_t)1ULL);
v___x_866_ = lean_usize_add(v_i_830_, v___x_865_);
v_i_830_ = v___x_866_;
v_b_831_ = v___x_864_;
goto _start;
}
}
else
{
lean_object* v_a_869_; lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_876_; 
lean_dec_ref(v___x_860_);
lean_del_object(v___x_842_);
v_a_869_ = lean_ctor_get(v___x_861_, 0);
v_isSharedCheck_876_ = !lean_is_exclusive(v___x_861_);
if (v_isSharedCheck_876_ == 0)
{
v___x_871_ = v___x_861_;
v_isShared_872_ = v_isSharedCheck_876_;
goto v_resetjp_870_;
}
else
{
lean_inc(v_a_869_);
lean_dec(v___x_861_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_876_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
lean_object* v___x_874_; 
if (v_isShared_872_ == 0)
{
v___x_874_ = v___x_871_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v_a_869_);
v___x_874_ = v_reuseFailAlloc_875_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
return v___x_874_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0___boxed(lean_object* v_varPos_883_, lean_object* v_as_884_, lean_object* v_sz_885_, lean_object* v_i_886_, lean_object* v_b_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_){
_start:
{
size_t v_sz_boxed_893_; size_t v_i_boxed_894_; lean_object* v_res_895_; 
v_sz_boxed_893_ = lean_unbox_usize(v_sz_885_);
lean_dec(v_sz_885_);
v_i_boxed_894_ = lean_unbox_usize(v_i_886_);
lean_dec(v_i_886_);
v_res_895_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit_spec__0(v_varPos_883_, v_as_884_, v_sz_boxed_893_, v_i_boxed_894_, v_b_887_, v___y_888_, v___y_889_, v___y_890_, v___y_891_);
lean_dec(v___y_891_);
lean_dec_ref(v___y_890_);
lean_dec(v___y_889_);
lean_dec_ref(v___y_888_);
lean_dec_ref(v_as_884_);
lean_dec_ref(v_varPos_883_);
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit___boxed(lean_object* v_varPos_896_, lean_object* v_lhs_897_, lean_object* v_rhs_898_, lean_object* v_tests_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_){
_start:
{
lean_object* v_res_905_; 
v_res_905_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(v_varPos_896_, v_lhs_897_, v_rhs_898_, v_tests_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_);
lean_dec(v_a_903_);
lean_dec_ref(v_a_902_);
lean_dec(v_a_901_);
lean_dec_ref(v_a_900_);
lean_dec_ref(v_varPos_896_);
return v_res_905_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go(lean_object* v_varPos_906_, lean_object* v_type_907_, lean_object* v_tests_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_){
_start:
{
if (lean_obj_tag(v_type_907_) == 7)
{
lean_object* v_binderType_914_; lean_object* v_body_915_; lean_object* v___x_916_; lean_object* v___x_917_; uint8_t v___x_918_; 
v_binderType_914_ = lean_ctor_get(v_type_907_, 1);
v_body_915_ = lean_ctor_get(v_type_907_, 2);
v___x_916_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_917_ = lean_unsigned_to_nat(3u);
v___x_918_ = l_Lean_Expr_isAppOfArity(v_binderType_914_, v___x_916_, v___x_917_);
if (v___x_918_ == 0)
{
v_type_907_ = v_body_915_;
goto _start;
}
else
{
lean_object* v___x_920_; uint8_t v___x_921_; 
v___x_920_ = lean_unsigned_to_nat(0u);
v___x_921_ = lean_expr_has_loose_bvar(v_body_915_, v___x_920_);
if (v___x_921_ == 0)
{
lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_922_ = l_Lean_Expr_appFn_x21(v_binderType_914_);
v___x_923_ = l_Lean_Expr_appArg_x21(v___x_922_);
lean_dec_ref(v___x_922_);
v___x_924_ = l_Lean_Expr_appArg_x21(v_binderType_914_);
v___x_925_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_visit(v_varPos_906_, v___x_923_, v___x_924_, v_tests_908_, v_a_909_, v_a_910_, v_a_911_, v_a_912_);
if (lean_obj_tag(v___x_925_) == 0)
{
lean_object* v_a_926_; 
v_a_926_ = lean_ctor_get(v___x_925_, 0);
lean_inc(v_a_926_);
lean_dec_ref_known(v___x_925_, 1);
v_type_907_ = v_body_915_;
v_tests_908_ = v_a_926_;
goto _start;
}
else
{
return v___x_925_;
}
}
else
{
v_type_907_ = v_body_915_;
goto _start;
}
}
}
else
{
lean_object* v___x_929_; 
v___x_929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_929_, 0, v_tests_908_);
return v___x_929_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go___boxed(lean_object* v_varPos_930_, lean_object* v_type_931_, lean_object* v_tests_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_){
_start:
{
lean_object* v_res_938_; 
v_res_938_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go(v_varPos_930_, v_type_931_, v_tests_932_, v_a_933_, v_a_934_, v_a_935_, v_a_936_);
lean_dec(v_a_936_);
lean_dec_ref(v_a_935_);
lean_dec(v_a_934_);
lean_dec_ref(v_a_933_);
lean_dec_ref(v_type_931_);
lean_dec_ref(v_varPos_930_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(lean_object* v_varPos_941_, lean_object* v_type_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_){
_start:
{
lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_948_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0));
v___x_949_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests_go(v_varPos_941_, v_type_942_, v___x_948_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
return v___x_949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___boxed(lean_object* v_varPos_950_, lean_object* v_type_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_){
_start:
{
lean_object* v_res_957_; 
v_res_957_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_950_, v_type_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_);
lean_dec(v_a_955_);
lean_dec_ref(v_a_954_);
lean_dec(v_a_953_);
lean_dec_ref(v_a_952_);
lean_dec_ref(v_type_951_);
lean_dec_ref(v_varPos_950_);
return v_res_957_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0_spec__1(lean_object* v_msg_958_){
_start:
{
lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_959_ = lean_unsigned_to_nat(0u);
v___x_960_ = lean_panic_fn_borrowed(v___x_959_, v_msg_958_);
return v___x_960_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_964_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__2));
v___x_965_ = lean_unsigned_to_nat(11u);
v___x_966_ = lean_unsigned_to_nat(163u);
v___x_967_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__1));
v___x_968_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__0));
v___x_969_ = l_mkPanicMessageWithDecl(v___x_968_, v___x_967_, v___x_966_, v___x_965_, v___x_964_);
return v___x_969_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0(lean_object* v_a_970_, lean_object* v_x_971_){
_start:
{
if (lean_obj_tag(v_x_971_) == 0)
{
lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_972_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___closed__3);
v___x_973_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0_spec__1(v___x_972_);
return v___x_973_;
}
else
{
lean_object* v_key_974_; lean_object* v_value_975_; lean_object* v_tail_976_; uint8_t v___x_977_; 
v_key_974_ = lean_ctor_get(v_x_971_, 0);
v_value_975_ = lean_ctor_get(v_x_971_, 1);
v_tail_976_ = lean_ctor_get(v_x_971_, 2);
v___x_977_ = l_Lean_instBEqFVarId_beq(v_key_974_, v_a_970_);
if (v___x_977_ == 0)
{
v_x_971_ = v_tail_976_;
goto _start;
}
else
{
lean_inc(v_value_975_);
return v_value_975_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0___boxed(lean_object* v_a_979_, lean_object* v_x_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0(v_a_979_, v_x_980_);
lean_dec(v_x_980_);
lean_dec(v_a_979_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(lean_object* v_m_982_, lean_object* v_a_983_){
_start:
{
lean_object* v_buckets_984_; lean_object* v___x_985_; uint64_t v___x_986_; uint64_t v___x_987_; uint64_t v___x_988_; uint64_t v_fold_989_; uint64_t v___x_990_; uint64_t v___x_991_; uint64_t v___x_992_; size_t v___x_993_; size_t v___x_994_; size_t v___x_995_; size_t v___x_996_; size_t v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v_buckets_984_ = lean_ctor_get(v_m_982_, 1);
v___x_985_ = lean_array_get_size(v_buckets_984_);
v___x_986_ = l_Lean_instHashableFVarId_hash(v_a_983_);
v___x_987_ = 32ULL;
v___x_988_ = lean_uint64_shift_right(v___x_986_, v___x_987_);
v_fold_989_ = lean_uint64_xor(v___x_986_, v___x_988_);
v___x_990_ = 16ULL;
v___x_991_ = lean_uint64_shift_right(v_fold_989_, v___x_990_);
v___x_992_ = lean_uint64_xor(v_fold_989_, v___x_991_);
v___x_993_ = lean_uint64_to_usize(v___x_992_);
v___x_994_ = lean_usize_of_nat(v___x_985_);
v___x_995_ = ((size_t)1ULL);
v___x_996_ = lean_usize_sub(v___x_994_, v___x_995_);
v___x_997_ = lean_usize_land(v___x_993_, v___x_996_);
v___x_998_ = lean_array_uget_borrowed(v_buckets_984_, v___x_997_);
v___x_999_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0_spec__0(v_a_983_, v___x_998_);
return v___x_999_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0___boxed(lean_object* v_m_1000_, lean_object* v_a_1001_){
_start:
{
lean_object* v_res_1002_; 
v_res_1002_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_m_1000_, v_a_1001_);
lean_dec(v_a_1001_);
lean_dec_ref(v_m_1000_);
return v_res_1002_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg(lean_object* v_index_1003_, lean_object* v_hi_1004_, lean_object* v_pivot_1005_, lean_object* v_as_1006_, lean_object* v_i_1007_, lean_object* v_k_1008_){
_start:
{
uint8_t v___x_1009_; 
v___x_1009_ = lean_nat_dec_lt(v_k_1008_, v_hi_1004_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
lean_dec(v_k_1008_);
v___x_1010_ = lean_array_fswap(v_as_1006_, v_i_1007_, v_hi_1004_);
v___x_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1011_, 0, v_i_1007_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
return v___x_1011_;
}
else
{
lean_object* v___x_1012_; lean_object* v_fst_1013_; lean_object* v_fst_1014_; lean_object* v_varPos_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; uint8_t v___x_1018_; 
v___x_1012_ = lean_array_fget_borrowed(v_as_1006_, v_k_1008_);
v_fst_1013_ = lean_ctor_get(v___x_1012_, 0);
v_fst_1014_ = lean_ctor_get(v_pivot_1005_, 0);
v_varPos_1015_ = lean_ctor_get(v_index_1003_, 0);
v___x_1016_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_1015_, v_fst_1013_);
v___x_1017_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_1015_, v_fst_1014_);
v___x_1018_ = lean_nat_dec_lt(v___x_1016_, v___x_1017_);
lean_dec(v___x_1017_);
lean_dec(v___x_1016_);
if (v___x_1018_ == 0)
{
lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1019_ = lean_unsigned_to_nat(1u);
v___x_1020_ = lean_nat_add(v_k_1008_, v___x_1019_);
lean_dec(v_k_1008_);
v_k_1008_ = v___x_1020_;
goto _start;
}
else
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1022_ = lean_array_fswap(v_as_1006_, v_i_1007_, v_k_1008_);
v___x_1023_ = lean_unsigned_to_nat(1u);
v___x_1024_ = lean_nat_add(v_i_1007_, v___x_1023_);
lean_dec(v_i_1007_);
v___x_1025_ = lean_nat_add(v_k_1008_, v___x_1023_);
lean_dec(v_k_1008_);
v_as_1006_ = v___x_1022_;
v_i_1007_ = v___x_1024_;
v_k_1008_ = v___x_1025_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg___boxed(lean_object* v_index_1027_, lean_object* v_hi_1028_, lean_object* v_pivot_1029_, lean_object* v_as_1030_, lean_object* v_i_1031_, lean_object* v_k_1032_){
_start:
{
lean_object* v_res_1033_; 
v_res_1033_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg(v_index_1027_, v_hi_1028_, v_pivot_1029_, v_as_1030_, v_i_1031_, v_k_1032_);
lean_dec_ref(v_pivot_1029_);
lean_dec(v_hi_1028_);
lean_dec_ref(v_index_1027_);
return v_res_1033_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0(lean_object* v_index_1034_, lean_object* v_x_1035_, lean_object* v_x_1036_){
_start:
{
lean_object* v_fst_1037_; lean_object* v_fst_1038_; lean_object* v_varPos_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v_fst_1037_ = lean_ctor_get(v_x_1035_, 0);
v_fst_1038_ = lean_ctor_get(v_x_1036_, 0);
v_varPos_1039_ = lean_ctor_get(v_index_1034_, 0);
v___x_1040_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_1039_, v_fst_1037_);
v___x_1041_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__0(v_varPos_1039_, v_fst_1038_);
v___x_1042_ = lean_nat_dec_lt(v___x_1040_, v___x_1041_);
lean_dec(v___x_1041_);
lean_dec(v___x_1040_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0___boxed(lean_object* v_index_1043_, lean_object* v_x_1044_, lean_object* v_x_1045_){
_start:
{
uint8_t v_res_1046_; lean_object* v_r_1047_; 
v_res_1046_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0(v_index_1043_, v_x_1044_, v_x_1045_);
lean_dec_ref(v_x_1045_);
lean_dec_ref(v_x_1044_);
lean_dec_ref(v_index_1043_);
v_r_1047_ = lean_box(v_res_1046_);
return v_r_1047_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(lean_object* v_index_1048_, lean_object* v_n_1049_, lean_object* v_as_1050_, lean_object* v_lo_1051_, lean_object* v_hi_1052_){
_start:
{
lean_object* v___y_1054_; uint8_t v___x_1064_; 
v___x_1064_ = lean_nat_dec_lt(v_lo_1051_, v_hi_1052_);
if (v___x_1064_ == 0)
{
lean_dec(v_lo_1051_);
return v_as_1050_;
}
else
{
lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v_mid_1067_; lean_object* v___y_1069_; lean_object* v___y_1075_; lean_object* v___x_1080_; lean_object* v___x_1081_; uint8_t v___x_1082_; 
v___x_1065_ = lean_nat_add(v_lo_1051_, v_hi_1052_);
v___x_1066_ = lean_unsigned_to_nat(1u);
v_mid_1067_ = lean_nat_shiftr(v___x_1065_, v___x_1066_);
lean_dec(v___x_1065_);
v___x_1080_ = lean_array_fget_borrowed(v_as_1050_, v_mid_1067_);
v___x_1081_ = lean_array_fget_borrowed(v_as_1050_, v_lo_1051_);
v___x_1082_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0(v_index_1048_, v___x_1080_, v___x_1081_);
if (v___x_1082_ == 0)
{
v___y_1075_ = v_as_1050_;
goto v___jp_1074_;
}
else
{
lean_object* v___x_1083_; 
v___x_1083_ = lean_array_fswap(v_as_1050_, v_lo_1051_, v_mid_1067_);
v___y_1075_ = v___x_1083_;
goto v___jp_1074_;
}
v___jp_1068_:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; uint8_t v___x_1072_; 
v___x_1070_ = lean_array_fget_borrowed(v___y_1069_, v_mid_1067_);
v___x_1071_ = lean_array_fget_borrowed(v___y_1069_, v_hi_1052_);
v___x_1072_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0(v_index_1048_, v___x_1070_, v___x_1071_);
if (v___x_1072_ == 0)
{
lean_dec(v_mid_1067_);
v___y_1054_ = v___y_1069_;
goto v___jp_1053_;
}
else
{
lean_object* v___x_1073_; 
v___x_1073_ = lean_array_fswap(v___y_1069_, v_mid_1067_, v_hi_1052_);
lean_dec(v_mid_1067_);
v___y_1054_ = v___x_1073_;
goto v___jp_1053_;
}
}
v___jp_1074_:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; uint8_t v___x_1078_; 
v___x_1076_ = lean_array_fget_borrowed(v___y_1075_, v_hi_1052_);
v___x_1077_ = lean_array_fget_borrowed(v___y_1075_, v_lo_1051_);
v___x_1078_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___lam__0(v_index_1048_, v___x_1076_, v___x_1077_);
if (v___x_1078_ == 0)
{
v___y_1069_ = v___y_1075_;
goto v___jp_1068_;
}
else
{
lean_object* v___x_1079_; 
v___x_1079_ = lean_array_fswap(v___y_1075_, v_lo_1051_, v_hi_1052_);
v___y_1069_ = v___x_1079_;
goto v___jp_1068_;
}
}
}
v___jp_1053_:
{
lean_object* v_pivot_1055_; lean_object* v___x_1056_; lean_object* v_fst_1057_; lean_object* v_snd_1058_; uint8_t v___x_1059_; 
v_pivot_1055_ = lean_array_fget(v___y_1054_, v_hi_1052_);
lean_inc_n(v_lo_1051_, 2);
v___x_1056_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg(v_index_1048_, v_hi_1052_, v_pivot_1055_, v___y_1054_, v_lo_1051_, v_lo_1051_);
lean_dec(v_pivot_1055_);
v_fst_1057_ = lean_ctor_get(v___x_1056_, 0);
lean_inc(v_fst_1057_);
v_snd_1058_ = lean_ctor_get(v___x_1056_, 1);
lean_inc(v_snd_1058_);
lean_dec_ref(v___x_1056_);
v___x_1059_ = lean_nat_dec_le(v_hi_1052_, v_fst_1057_);
if (v___x_1059_ == 0)
{
lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1060_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1048_, v_n_1049_, v_snd_1058_, v_lo_1051_, v_fst_1057_);
v___x_1061_ = lean_unsigned_to_nat(1u);
v___x_1062_ = lean_nat_add(v_fst_1057_, v___x_1061_);
lean_dec(v_fst_1057_);
v_as_1050_ = v___x_1060_;
v_lo_1051_ = v___x_1062_;
goto _start;
}
else
{
lean_dec(v_fst_1057_);
lean_dec(v_lo_1051_);
return v_snd_1058_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg___boxed(lean_object* v_index_1084_, lean_object* v_n_1085_, lean_object* v_as_1086_, lean_object* v_lo_1087_, lean_object* v_hi_1088_){
_start:
{
lean_object* v_res_1089_; 
v_res_1089_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1084_, v_n_1085_, v_as_1086_, v_lo_1087_, v_hi_1088_);
lean_dec(v_hi_1088_);
lean_dec(v_n_1085_);
lean_dec_ref(v_index_1084_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(lean_object* v_index_1090_, lean_object* v_tests_1091_){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; uint8_t v___x_1094_; 
v___x_1092_ = lean_array_get_size(v_tests_1091_);
v___x_1093_ = lean_unsigned_to_nat(0u);
v___x_1094_ = lean_nat_dec_eq(v___x_1092_, v___x_1093_);
if (v___x_1094_ == 0)
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___y_1098_; uint8_t v___x_1102_; 
v___x_1095_ = lean_unsigned_to_nat(1u);
v___x_1096_ = lean_nat_sub(v___x_1092_, v___x_1095_);
v___x_1102_ = lean_nat_dec_le(v___x_1093_, v___x_1096_);
if (v___x_1102_ == 0)
{
lean_inc(v___x_1096_);
v___y_1098_ = v___x_1096_;
goto v___jp_1097_;
}
else
{
v___y_1098_ = v___x_1093_;
goto v___jp_1097_;
}
v___jp_1097_:
{
uint8_t v___x_1099_; 
v___x_1099_ = lean_nat_dec_le(v___y_1098_, v___x_1096_);
if (v___x_1099_ == 0)
{
lean_object* v___x_1100_; 
lean_dec(v___x_1096_);
lean_inc(v___y_1098_);
v___x_1100_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1090_, v___x_1092_, v_tests_1091_, v___y_1098_, v___y_1098_);
lean_dec(v___y_1098_);
return v___x_1100_;
}
else
{
lean_object* v___x_1101_; 
v___x_1101_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1090_, v___x_1092_, v_tests_1091_, v___y_1098_, v___x_1096_);
lean_dec(v___x_1096_);
return v___x_1101_;
}
}
}
else
{
return v_tests_1091_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort___boxed(lean_object* v_index_1103_, lean_object* v_tests_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(v_index_1103_, v_tests_1104_);
lean_dec_ref(v_index_1103_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1(lean_object* v_index_1106_, lean_object* v_n_1107_, lean_object* v_as_1108_, lean_object* v_lo_1109_, lean_object* v_hi_1110_, lean_object* v_w_1111_, lean_object* v_hlo_1112_, lean_object* v_hhi_1113_){
_start:
{
lean_object* v___x_1114_; 
v___x_1114_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___redArg(v_index_1106_, v_n_1107_, v_as_1108_, v_lo_1109_, v_hi_1110_);
return v___x_1114_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1___boxed(lean_object* v_index_1115_, lean_object* v_n_1116_, lean_object* v_as_1117_, lean_object* v_lo_1118_, lean_object* v_hi_1119_, lean_object* v_w_1120_, lean_object* v_hlo_1121_, lean_object* v_hhi_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1(v_index_1115_, v_n_1116_, v_as_1117_, v_lo_1118_, v_hi_1119_, v_w_1120_, v_hlo_1121_, v_hhi_1122_);
lean_dec(v_hi_1119_);
lean_dec(v_n_1116_);
lean_dec_ref(v_index_1115_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2(lean_object* v_index_1124_, lean_object* v_n_1125_, lean_object* v_lo_1126_, lean_object* v_hi_1127_, lean_object* v_hhi_1128_, lean_object* v_pivot_1129_, lean_object* v_as_1130_, lean_object* v_i_1131_, lean_object* v_k_1132_, lean_object* v_ilo_1133_, lean_object* v_ik_1134_, lean_object* v_w_1135_){
_start:
{
lean_object* v___x_1136_; 
v___x_1136_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___redArg(v_index_1124_, v_hi_1127_, v_pivot_1129_, v_as_1130_, v_i_1131_, v_k_1132_);
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2___boxed(lean_object* v_index_1137_, lean_object* v_n_1138_, lean_object* v_lo_1139_, lean_object* v_hi_1140_, lean_object* v_hhi_1141_, lean_object* v_pivot_1142_, lean_object* v_as_1143_, lean_object* v_i_1144_, lean_object* v_k_1145_, lean_object* v_ilo_1146_, lean_object* v_ik_1147_, lean_object* v_w_1148_){
_start:
{
lean_object* v_res_1149_; 
v_res_1149_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort_spec__1_spec__2(v_index_1137_, v_n_1138_, v_lo_1139_, v_hi_1140_, v_hhi_1141_, v_pivot_1142_, v_as_1143_, v_i_1144_, v_k_1145_, v_ilo_1146_, v_ik_1147_, v_w_1148_);
lean_dec_ref(v_pivot_1142_);
lean_dec(v_hi_1140_);
lean_dec(v_lo_1139_);
lean_dec(v_n_1138_);
lean_dec_ref(v_index_1137_);
return v_res_1149_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(lean_object* v_a_1150_, lean_object* v_b_1151_, lean_object* v_x_1152_){
_start:
{
if (lean_obj_tag(v_x_1152_) == 0)
{
lean_dec(v_b_1151_);
lean_dec_ref(v_a_1150_);
return v_x_1152_;
}
else
{
lean_object* v_key_1153_; lean_object* v_value_1154_; lean_object* v_tail_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1171_; 
v_key_1153_ = lean_ctor_get(v_x_1152_, 0);
v_value_1154_ = lean_ctor_get(v_x_1152_, 1);
v_tail_1155_ = lean_ctor_get(v_x_1152_, 2);
v_isSharedCheck_1171_ = !lean_is_exclusive(v_x_1152_);
if (v_isSharedCheck_1171_ == 0)
{
v___x_1157_ = v_x_1152_;
v_isShared_1158_ = v_isSharedCheck_1171_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_tail_1155_);
lean_inc(v_value_1154_);
lean_inc(v_key_1153_);
lean_dec(v_x_1152_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1171_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v_fst_1164_; lean_object* v_snd_1165_; lean_object* v_fst_1166_; lean_object* v_snd_1167_; uint8_t v___x_1168_; 
v_fst_1164_ = lean_ctor_get(v_key_1153_, 0);
v_snd_1165_ = lean_ctor_get(v_key_1153_, 1);
v_fst_1166_ = lean_ctor_get(v_a_1150_, 0);
v_snd_1167_ = lean_ctor_get(v_a_1150_, 1);
v___x_1168_ = l_Lean_instBEqFVarId_beq(v_fst_1164_, v_fst_1166_);
if (v___x_1168_ == 0)
{
goto v___jp_1159_;
}
else
{
uint8_t v___x_1169_; 
v___x_1169_ = lean_expr_eqv(v_snd_1165_, v_snd_1167_);
if (v___x_1169_ == 0)
{
goto v___jp_1159_;
}
else
{
lean_object* v___x_1170_; 
lean_del_object(v___x_1157_);
lean_dec(v_value_1154_);
lean_dec(v_key_1153_);
v___x_1170_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1170_, 0, v_a_1150_);
lean_ctor_set(v___x_1170_, 1, v_b_1151_);
lean_ctor_set(v___x_1170_, 2, v_tail_1155_);
return v___x_1170_;
}
}
v___jp_1159_:
{
lean_object* v___x_1160_; lean_object* v___x_1162_; 
v___x_1160_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1150_, v_b_1151_, v_tail_1155_);
if (v_isShared_1158_ == 0)
{
lean_ctor_set(v___x_1157_, 2, v___x_1160_);
v___x_1162_ = v___x_1157_;
goto v_reusejp_1161_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v_key_1153_);
lean_ctor_set(v_reuseFailAlloc_1163_, 1, v_value_1154_);
lean_ctor_set(v_reuseFailAlloc_1163_, 2, v___x_1160_);
v___x_1162_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1161_;
}
v_reusejp_1161_:
{
return v___x_1162_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(lean_object* v_x_1172_, lean_object* v_x_1173_){
_start:
{
if (lean_obj_tag(v_x_1173_) == 0)
{
return v_x_1172_;
}
else
{
lean_object* v_key_1174_; lean_object* v_value_1175_; lean_object* v_tail_1176_; lean_object* v___x_1178_; uint8_t v_isShared_1179_; uint8_t v_isSharedCheck_1203_; 
v_key_1174_ = lean_ctor_get(v_x_1173_, 0);
v_value_1175_ = lean_ctor_get(v_x_1173_, 1);
v_tail_1176_ = lean_ctor_get(v_x_1173_, 2);
v_isSharedCheck_1203_ = !lean_is_exclusive(v_x_1173_);
if (v_isSharedCheck_1203_ == 0)
{
v___x_1178_ = v_x_1173_;
v_isShared_1179_ = v_isSharedCheck_1203_;
goto v_resetjp_1177_;
}
else
{
lean_inc(v_tail_1176_);
lean_inc(v_value_1175_);
lean_inc(v_key_1174_);
lean_dec(v_x_1173_);
v___x_1178_ = lean_box(0);
v_isShared_1179_ = v_isSharedCheck_1203_;
goto v_resetjp_1177_;
}
v_resetjp_1177_:
{
lean_object* v_fst_1180_; lean_object* v_snd_1181_; lean_object* v___x_1182_; uint64_t v___x_1183_; uint64_t v___x_1184_; uint64_t v___x_1185_; uint64_t v___x_1186_; uint64_t v___x_1187_; uint64_t v_fold_1188_; uint64_t v___x_1189_; uint64_t v___x_1190_; uint64_t v___x_1191_; size_t v___x_1192_; size_t v___x_1193_; size_t v___x_1194_; size_t v___x_1195_; size_t v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1199_; 
v_fst_1180_ = lean_ctor_get(v_key_1174_, 0);
v_snd_1181_ = lean_ctor_get(v_key_1174_, 1);
v___x_1182_ = lean_array_get_size(v_x_1172_);
v___x_1183_ = l_Lean_instHashableFVarId_hash(v_fst_1180_);
v___x_1184_ = l_Lean_Expr_hash(v_snd_1181_);
v___x_1185_ = lean_uint64_mix_hash(v___x_1183_, v___x_1184_);
v___x_1186_ = 32ULL;
v___x_1187_ = lean_uint64_shift_right(v___x_1185_, v___x_1186_);
v_fold_1188_ = lean_uint64_xor(v___x_1185_, v___x_1187_);
v___x_1189_ = 16ULL;
v___x_1190_ = lean_uint64_shift_right(v_fold_1188_, v___x_1189_);
v___x_1191_ = lean_uint64_xor(v_fold_1188_, v___x_1190_);
v___x_1192_ = lean_uint64_to_usize(v___x_1191_);
v___x_1193_ = lean_usize_of_nat(v___x_1182_);
v___x_1194_ = ((size_t)1ULL);
v___x_1195_ = lean_usize_sub(v___x_1193_, v___x_1194_);
v___x_1196_ = lean_usize_land(v___x_1192_, v___x_1195_);
v___x_1197_ = lean_array_uget_borrowed(v_x_1172_, v___x_1196_);
lean_inc(v___x_1197_);
if (v_isShared_1179_ == 0)
{
lean_ctor_set(v___x_1178_, 2, v___x_1197_);
v___x_1199_ = v___x_1178_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v_key_1174_);
lean_ctor_set(v_reuseFailAlloc_1202_, 1, v_value_1175_);
lean_ctor_set(v_reuseFailAlloc_1202_, 2, v___x_1197_);
v___x_1199_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
lean_object* v___x_1200_; 
v___x_1200_ = lean_array_uset(v_x_1172_, v___x_1196_, v___x_1199_);
v_x_1172_ = v___x_1200_;
v_x_1173_ = v_tail_1176_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(lean_object* v_i_1204_, lean_object* v_source_1205_, lean_object* v_target_1206_){
_start:
{
lean_object* v___x_1207_; uint8_t v___x_1208_; 
v___x_1207_ = lean_array_get_size(v_source_1205_);
v___x_1208_ = lean_nat_dec_lt(v_i_1204_, v___x_1207_);
if (v___x_1208_ == 0)
{
lean_dec_ref(v_source_1205_);
lean_dec(v_i_1204_);
return v_target_1206_;
}
else
{
lean_object* v_es_1209_; lean_object* v___x_1210_; lean_object* v_source_1211_; lean_object* v_target_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; 
v_es_1209_ = lean_array_fget(v_source_1205_, v_i_1204_);
v___x_1210_ = lean_box(0);
v_source_1211_ = lean_array_fset(v_source_1205_, v_i_1204_, v___x_1210_);
v_target_1212_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(v_target_1206_, v_es_1209_);
v___x_1213_ = lean_unsigned_to_nat(1u);
v___x_1214_ = lean_nat_add(v_i_1204_, v___x_1213_);
lean_dec(v_i_1204_);
v_i_1204_ = v___x_1214_;
v_source_1205_ = v_source_1211_;
v_target_1206_ = v_target_1212_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(lean_object* v_data_1216_){
_start:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v_nbuckets_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; 
v___x_1217_ = lean_array_get_size(v_data_1216_);
v___x_1218_ = lean_unsigned_to_nat(2u);
v_nbuckets_1219_ = lean_nat_mul(v___x_1217_, v___x_1218_);
v___x_1220_ = lean_unsigned_to_nat(0u);
v___x_1221_ = lean_box(0);
v___x_1222_ = lean_mk_array(v_nbuckets_1219_, v___x_1221_);
v___x_1223_ = lean_array_propagate_mark(v_data_1216_, v___x_1222_);
v___x_1224_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(v___x_1220_, v_data_1216_, v___x_1223_);
return v___x_1224_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(lean_object* v_a_1225_, lean_object* v_x_1226_){
_start:
{
if (lean_obj_tag(v_x_1226_) == 0)
{
uint8_t v___x_1227_; 
v___x_1227_ = 0;
return v___x_1227_;
}
else
{
lean_object* v_key_1228_; lean_object* v_tail_1229_; lean_object* v_fst_1230_; lean_object* v_snd_1231_; lean_object* v_fst_1232_; lean_object* v_snd_1233_; uint8_t v___x_1234_; 
v_key_1228_ = lean_ctor_get(v_x_1226_, 0);
v_tail_1229_ = lean_ctor_get(v_x_1226_, 2);
v_fst_1230_ = lean_ctor_get(v_key_1228_, 0);
v_snd_1231_ = lean_ctor_get(v_key_1228_, 1);
v_fst_1232_ = lean_ctor_get(v_a_1225_, 0);
v_snd_1233_ = lean_ctor_get(v_a_1225_, 1);
v___x_1234_ = l_Lean_instBEqFVarId_beq(v_fst_1230_, v_fst_1232_);
if (v___x_1234_ == 0)
{
v_x_1226_ = v_tail_1229_;
goto _start;
}
else
{
uint8_t v___x_1236_; 
v___x_1236_ = lean_expr_eqv(v_snd_1231_, v_snd_1233_);
if (v___x_1236_ == 0)
{
v_x_1226_ = v_tail_1229_;
goto _start;
}
else
{
return v___x_1236_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg___boxed(lean_object* v_a_1238_, lean_object* v_x_1239_){
_start:
{
uint8_t v_res_1240_; lean_object* v_r_1241_; 
v_res_1240_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1238_, v_x_1239_);
lean_dec(v_x_1239_);
lean_dec_ref(v_a_1238_);
v_r_1241_ = lean_box(v_res_1240_);
return v_r_1241_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(lean_object* v_m_1242_, lean_object* v_a_1243_, lean_object* v_b_1244_){
_start:
{
lean_object* v_size_1245_; lean_object* v_buckets_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1293_; 
v_size_1245_ = lean_ctor_get(v_m_1242_, 0);
v_buckets_1246_ = lean_ctor_get(v_m_1242_, 1);
v_isSharedCheck_1293_ = !lean_is_exclusive(v_m_1242_);
if (v_isSharedCheck_1293_ == 0)
{
v___x_1248_ = v_m_1242_;
v_isShared_1249_ = v_isSharedCheck_1293_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_buckets_1246_);
lean_inc(v_size_1245_);
lean_dec(v_m_1242_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1293_;
goto v_resetjp_1247_;
}
v_resetjp_1247_:
{
lean_object* v_fst_1250_; lean_object* v_snd_1251_; lean_object* v___x_1252_; uint64_t v___x_1253_; uint64_t v___x_1254_; uint64_t v___x_1255_; uint64_t v___x_1256_; uint64_t v___x_1257_; uint64_t v_fold_1258_; uint64_t v___x_1259_; uint64_t v___x_1260_; uint64_t v___x_1261_; size_t v___x_1262_; size_t v___x_1263_; size_t v___x_1264_; size_t v___x_1265_; size_t v___x_1266_; lean_object* v_bkt_1267_; uint8_t v___x_1268_; 
v_fst_1250_ = lean_ctor_get(v_a_1243_, 0);
v_snd_1251_ = lean_ctor_get(v_a_1243_, 1);
v___x_1252_ = lean_array_get_size(v_buckets_1246_);
v___x_1253_ = l_Lean_instHashableFVarId_hash(v_fst_1250_);
v___x_1254_ = l_Lean_Expr_hash(v_snd_1251_);
v___x_1255_ = lean_uint64_mix_hash(v___x_1253_, v___x_1254_);
v___x_1256_ = 32ULL;
v___x_1257_ = lean_uint64_shift_right(v___x_1255_, v___x_1256_);
v_fold_1258_ = lean_uint64_xor(v___x_1255_, v___x_1257_);
v___x_1259_ = 16ULL;
v___x_1260_ = lean_uint64_shift_right(v_fold_1258_, v___x_1259_);
v___x_1261_ = lean_uint64_xor(v_fold_1258_, v___x_1260_);
v___x_1262_ = lean_uint64_to_usize(v___x_1261_);
v___x_1263_ = lean_usize_of_nat(v___x_1252_);
v___x_1264_ = ((size_t)1ULL);
v___x_1265_ = lean_usize_sub(v___x_1263_, v___x_1264_);
v___x_1266_ = lean_usize_land(v___x_1262_, v___x_1265_);
v_bkt_1267_ = lean_array_uget_borrowed(v_buckets_1246_, v___x_1266_);
v___x_1268_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1243_, v_bkt_1267_);
if (v___x_1268_ == 0)
{
lean_object* v___x_1269_; lean_object* v_size_x27_1270_; lean_object* v___x_1271_; lean_object* v_buckets_x27_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; uint8_t v___x_1278_; 
v___x_1269_ = lean_unsigned_to_nat(1u);
v_size_x27_1270_ = lean_nat_add(v_size_1245_, v___x_1269_);
lean_dec(v_size_1245_);
lean_inc(v_bkt_1267_);
v___x_1271_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1271_, 0, v_a_1243_);
lean_ctor_set(v___x_1271_, 1, v_b_1244_);
lean_ctor_set(v___x_1271_, 2, v_bkt_1267_);
v_buckets_x27_1272_ = lean_array_uset(v_buckets_1246_, v___x_1266_, v___x_1271_);
v___x_1273_ = lean_unsigned_to_nat(4u);
v___x_1274_ = lean_nat_mul(v_size_x27_1270_, v___x_1273_);
v___x_1275_ = lean_unsigned_to_nat(3u);
v___x_1276_ = lean_nat_div(v___x_1274_, v___x_1275_);
lean_dec(v___x_1274_);
v___x_1277_ = lean_array_get_size(v_buckets_x27_1272_);
v___x_1278_ = lean_nat_dec_le(v___x_1276_, v___x_1277_);
lean_dec(v___x_1276_);
if (v___x_1278_ == 0)
{
lean_object* v_val_1279_; lean_object* v___x_1281_; 
v_val_1279_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(v_buckets_x27_1272_);
if (v_isShared_1249_ == 0)
{
lean_ctor_set(v___x_1248_, 1, v_val_1279_);
lean_ctor_set(v___x_1248_, 0, v_size_x27_1270_);
v___x_1281_ = v___x_1248_;
goto v_reusejp_1280_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v_size_x27_1270_);
lean_ctor_set(v_reuseFailAlloc_1282_, 1, v_val_1279_);
v___x_1281_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1280_;
}
v_reusejp_1280_:
{
return v___x_1281_;
}
}
else
{
lean_object* v___x_1284_; 
if (v_isShared_1249_ == 0)
{
lean_ctor_set(v___x_1248_, 1, v_buckets_x27_1272_);
lean_ctor_set(v___x_1248_, 0, v_size_x27_1270_);
v___x_1284_ = v___x_1248_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v_size_x27_1270_);
lean_ctor_set(v_reuseFailAlloc_1285_, 1, v_buckets_x27_1272_);
v___x_1284_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
return v___x_1284_;
}
}
}
else
{
lean_object* v___x_1286_; lean_object* v_buckets_x27_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1291_; 
lean_inc(v_bkt_1267_);
v___x_1286_ = lean_box(0);
v_buckets_x27_1287_ = lean_array_uset(v_buckets_1246_, v___x_1266_, v___x_1286_);
v___x_1288_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1243_, v_b_1244_, v_bkt_1267_);
v___x_1289_ = lean_array_uset(v_buckets_x27_1287_, v___x_1266_, v___x_1288_);
if (v_isShared_1249_ == 0)
{
lean_ctor_set(v___x_1248_, 1, v___x_1289_);
v___x_1291_ = v___x_1248_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v_size_1245_);
lean_ctor_set(v_reuseFailAlloc_1292_, 1, v___x_1289_);
v___x_1291_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
return v___x_1291_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(lean_object* v_a_1294_, lean_object* v_x_1295_){
_start:
{
if (lean_obj_tag(v_x_1295_) == 0)
{
lean_object* v___x_1296_; 
v___x_1296_ = lean_box(0);
return v___x_1296_;
}
else
{
lean_object* v_key_1297_; lean_object* v_value_1298_; lean_object* v_tail_1299_; lean_object* v_fst_1300_; lean_object* v_snd_1301_; lean_object* v_fst_1302_; lean_object* v_snd_1303_; uint8_t v___x_1304_; 
v_key_1297_ = lean_ctor_get(v_x_1295_, 0);
v_value_1298_ = lean_ctor_get(v_x_1295_, 1);
v_tail_1299_ = lean_ctor_get(v_x_1295_, 2);
v_fst_1300_ = lean_ctor_get(v_key_1297_, 0);
v_snd_1301_ = lean_ctor_get(v_key_1297_, 1);
v_fst_1302_ = lean_ctor_get(v_a_1294_, 0);
v_snd_1303_ = lean_ctor_get(v_a_1294_, 1);
v___x_1304_ = l_Lean_instBEqFVarId_beq(v_fst_1300_, v_fst_1302_);
if (v___x_1304_ == 0)
{
v_x_1295_ = v_tail_1299_;
goto _start;
}
else
{
uint8_t v___x_1306_; 
v___x_1306_ = lean_expr_eqv(v_snd_1301_, v_snd_1303_);
if (v___x_1306_ == 0)
{
v_x_1295_ = v_tail_1299_;
goto _start;
}
else
{
lean_object* v___x_1308_; 
lean_inc(v_value_1298_);
v___x_1308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1308_, 0, v_value_1298_);
return v___x_1308_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg___boxed(lean_object* v_a_1309_, lean_object* v_x_1310_){
_start:
{
lean_object* v_res_1311_; 
v_res_1311_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1309_, v_x_1310_);
lean_dec(v_x_1310_);
lean_dec_ref(v_a_1309_);
return v_res_1311_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(lean_object* v_m_1312_, lean_object* v_a_1313_){
_start:
{
lean_object* v_buckets_1314_; lean_object* v_fst_1315_; lean_object* v_snd_1316_; lean_object* v___x_1317_; uint64_t v___x_1318_; uint64_t v___x_1319_; uint64_t v___x_1320_; uint64_t v___x_1321_; uint64_t v___x_1322_; uint64_t v_fold_1323_; uint64_t v___x_1324_; uint64_t v___x_1325_; uint64_t v___x_1326_; size_t v___x_1327_; size_t v___x_1328_; size_t v___x_1329_; size_t v___x_1330_; size_t v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v_buckets_1314_ = lean_ctor_get(v_m_1312_, 1);
v_fst_1315_ = lean_ctor_get(v_a_1313_, 0);
v_snd_1316_ = lean_ctor_get(v_a_1313_, 1);
v___x_1317_ = lean_array_get_size(v_buckets_1314_);
v___x_1318_ = l_Lean_instHashableFVarId_hash(v_fst_1315_);
v___x_1319_ = l_Lean_Expr_hash(v_snd_1316_);
v___x_1320_ = lean_uint64_mix_hash(v___x_1318_, v___x_1319_);
v___x_1321_ = 32ULL;
v___x_1322_ = lean_uint64_shift_right(v___x_1320_, v___x_1321_);
v_fold_1323_ = lean_uint64_xor(v___x_1320_, v___x_1322_);
v___x_1324_ = 16ULL;
v___x_1325_ = lean_uint64_shift_right(v_fold_1323_, v___x_1324_);
v___x_1326_ = lean_uint64_xor(v_fold_1323_, v___x_1325_);
v___x_1327_ = lean_uint64_to_usize(v___x_1326_);
v___x_1328_ = lean_usize_of_nat(v___x_1317_);
v___x_1329_ = ((size_t)1ULL);
v___x_1330_ = lean_usize_sub(v___x_1328_, v___x_1329_);
v___x_1331_ = lean_usize_land(v___x_1327_, v___x_1330_);
v___x_1332_ = lean_array_uget_borrowed(v_buckets_1314_, v___x_1331_);
v___x_1333_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1313_, v___x_1332_);
return v___x_1333_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg___boxed(lean_object* v_m_1334_, lean_object* v_a_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_m_1334_, v_a_1335_);
lean_dec_ref(v_a_1335_);
lean_dec_ref(v_m_1334_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(lean_object* v_as_1337_, size_t v_sz_1338_, size_t v_i_1339_, lean_object* v_b_1340_){
_start:
{
lean_object* v_a_1342_; uint8_t v___x_1346_; 
v___x_1346_ = lean_usize_dec_lt(v_i_1339_, v_sz_1338_);
if (v___x_1346_ == 0)
{
return v_b_1340_;
}
else
{
lean_object* v_fst_1347_; lean_object* v_snd_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1384_; 
v_fst_1347_ = lean_ctor_get(v_b_1340_, 0);
v_snd_1348_ = lean_ctor_get(v_b_1340_, 1);
v_isSharedCheck_1384_ = !lean_is_exclusive(v_b_1340_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1350_ = v_b_1340_;
v_isShared_1351_ = v_isSharedCheck_1384_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_snd_1348_);
lean_inc(v_fst_1347_);
lean_dec(v_b_1340_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1384_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v_children_1354_; lean_object* v_a_1355_; lean_object* v___x_1356_; 
v___x_1352_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_1353_ = lean_array_get_borrowed(v___x_1352_, v_fst_1347_, v_snd_1348_);
v_children_1354_ = lean_ctor_get(v___x_1353_, 1);
v_a_1355_ = lean_array_uget_borrowed(v_as_1337_, v_i_1339_);
v___x_1356_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_children_1354_, v_a_1355_);
if (lean_obj_tag(v___x_1356_) == 1)
{
lean_object* v_val_1357_; lean_object* v___x_1359_; 
lean_dec(v_snd_1348_);
v_val_1357_ = lean_ctor_get(v___x_1356_, 0);
lean_inc(v_val_1357_);
lean_dec_ref_known(v___x_1356_, 1);
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 1, v_val_1357_);
v___x_1359_ = v___x_1350_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v_fst_1347_);
lean_ctor_set(v_reuseFailAlloc_1360_, 1, v_val_1357_);
v___x_1359_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
v_a_1342_ = v___x_1359_;
goto v___jp_1341_;
}
}
else
{
lean_object* v___x_1361_; lean_object* v___y_1363_; uint8_t v___x_1369_; 
lean_dec(v___x_1356_);
v___x_1361_ = lean_array_get_size(v_fst_1347_);
v___x_1369_ = lean_nat_dec_lt(v_snd_1348_, v___x_1361_);
if (v___x_1369_ == 0)
{
lean_dec(v_snd_1348_);
v___y_1363_ = v_fst_1347_;
goto v___jp_1362_;
}
else
{
lean_object* v_v_1370_; lean_object* v_hyps_1371_; lean_object* v_children_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1383_; 
v_v_1370_ = lean_array_fget(v_fst_1347_, v_snd_1348_);
v_hyps_1371_ = lean_ctor_get(v_v_1370_, 0);
v_children_1372_ = lean_ctor_get(v_v_1370_, 1);
v_isSharedCheck_1383_ = !lean_is_exclusive(v_v_1370_);
if (v_isSharedCheck_1383_ == 0)
{
v___x_1374_ = v_v_1370_;
v_isShared_1375_ = v_isSharedCheck_1383_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_children_1372_);
lean_inc(v_hyps_1371_);
lean_dec(v_v_1370_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1383_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
lean_object* v___x_1376_; lean_object* v_xs_x27_1377_; lean_object* v___x_1378_; lean_object* v___x_1380_; 
v___x_1376_ = lean_box(0);
v_xs_x27_1377_ = lean_array_fset(v_fst_1347_, v_snd_1348_, v___x_1376_);
lean_inc(v_a_1355_);
v___x_1378_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(v_children_1372_, v_a_1355_, v___x_1361_);
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 1, v___x_1378_);
v___x_1380_ = v___x_1374_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v_hyps_1371_);
lean_ctor_set(v_reuseFailAlloc_1382_, 1, v___x_1378_);
v___x_1380_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
lean_object* v___x_1381_; 
v___x_1381_ = lean_array_fset(v_xs_x27_1377_, v_snd_1348_, v___x_1380_);
lean_dec(v_snd_1348_);
v___y_1363_ = v___x_1381_;
goto v___jp_1362_;
}
}
}
v___jp_1362_:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1367_; 
v___x_1364_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3);
v___x_1365_ = lean_array_push(v___y_1363_, v___x_1364_);
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 1, v___x_1361_);
lean_ctor_set(v___x_1350_, 0, v___x_1365_);
v___x_1367_ = v___x_1350_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v___x_1365_);
lean_ctor_set(v_reuseFailAlloc_1368_, 1, v___x_1361_);
v___x_1367_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
v_a_1342_ = v___x_1367_;
goto v___jp_1341_;
}
}
}
}
}
v___jp_1341_:
{
size_t v___x_1343_; size_t v___x_1344_; 
v___x_1343_ = ((size_t)1ULL);
v___x_1344_ = lean_usize_add(v_i_1339_, v___x_1343_);
v_i_1339_ = v___x_1344_;
v_b_1340_ = v_a_1342_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2___boxed(lean_object* v_as_1385_, lean_object* v_sz_1386_, lean_object* v_i_1387_, lean_object* v_b_1388_){
_start:
{
size_t v_sz_boxed_1389_; size_t v_i_boxed_1390_; lean_object* v_res_1391_; 
v_sz_boxed_1389_ = lean_unbox_usize(v_sz_1386_);
lean_dec(v_sz_1386_);
v_i_boxed_1390_ = lean_unbox_usize(v_i_1387_);
lean_dec(v_i_1387_);
v_res_1391_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(v_as_1385_, v_sz_boxed_1389_, v_i_boxed_1390_, v_b_1388_);
lean_dec_ref(v_as_1385_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(lean_object* v_index_1392_, lean_object* v_fvarId_1393_, lean_object* v_tests_1394_){
_start:
{
lean_object* v_varPos_1395_; lean_object* v_nodes_1396_; lean_object* v_tests_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1430_; 
v_varPos_1395_ = lean_ctor_get(v_index_1392_, 0);
lean_inc_ref(v_varPos_1395_);
v_nodes_1396_ = lean_ctor_get(v_index_1392_, 1);
lean_inc_ref(v_nodes_1396_);
v_tests_1397_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(v_index_1392_, v_tests_1394_);
v_isSharedCheck_1430_ = !lean_is_exclusive(v_index_1392_);
if (v_isSharedCheck_1430_ == 0)
{
lean_object* v_unused_1431_; lean_object* v_unused_1432_; 
v_unused_1431_ = lean_ctor_get(v_index_1392_, 1);
lean_dec(v_unused_1431_);
v_unused_1432_ = lean_ctor_get(v_index_1392_, 0);
lean_dec(v_unused_1432_);
v___x_1399_ = v_index_1392_;
v_isShared_1400_ = v_isSharedCheck_1430_;
goto v_resetjp_1398_;
}
else
{
lean_dec(v_index_1392_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1430_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v_i_1401_; lean_object* v___x_1402_; size_t v_sz_1403_; size_t v___x_1404_; lean_object* v___x_1405_; lean_object* v_fst_1406_; lean_object* v_snd_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; 
v_i_1401_ = lean_unsigned_to_nat(0u);
v___x_1402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1402_, 0, v_nodes_1396_);
lean_ctor_set(v___x_1402_, 1, v_i_1401_);
v_sz_1403_ = lean_array_size(v_tests_1397_);
v___x_1404_ = ((size_t)0ULL);
v___x_1405_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__2(v_tests_1397_, v_sz_1403_, v___x_1404_, v___x_1402_);
lean_dec_ref(v_tests_1397_);
v_fst_1406_ = lean_ctor_get(v___x_1405_, 0);
lean_inc(v_fst_1406_);
v_snd_1407_ = lean_ctor_get(v___x_1405_, 1);
lean_inc(v_snd_1407_);
lean_dec_ref(v___x_1405_);
v___x_1408_ = lean_array_get_size(v_fst_1406_);
v___x_1409_ = lean_nat_dec_lt(v_snd_1407_, v___x_1408_);
if (v___x_1409_ == 0)
{
lean_object* v___x_1411_; 
lean_dec(v_snd_1407_);
lean_dec(v_fvarId_1393_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 1, v_fst_1406_);
v___x_1411_ = v___x_1399_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v_varPos_1395_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v_fst_1406_);
v___x_1411_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
return v___x_1411_;
}
}
else
{
lean_object* v_v_1413_; lean_object* v_hyps_1414_; lean_object* v_children_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1429_; 
v_v_1413_ = lean_array_fget(v_fst_1406_, v_snd_1407_);
v_hyps_1414_ = lean_ctor_get(v_v_1413_, 0);
v_children_1415_ = lean_ctor_get(v_v_1413_, 1);
v_isSharedCheck_1429_ = !lean_is_exclusive(v_v_1413_);
if (v_isSharedCheck_1429_ == 0)
{
v___x_1417_ = v_v_1413_;
v_isShared_1418_ = v_isSharedCheck_1429_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_children_1415_);
lean_inc(v_hyps_1414_);
lean_dec(v_v_1413_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1429_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v___x_1419_; lean_object* v_xs_x27_1420_; lean_object* v___x_1421_; lean_object* v___x_1423_; 
v___x_1419_ = lean_box(0);
v_xs_x27_1420_ = lean_array_fset(v_fst_1406_, v_snd_1407_, v___x_1419_);
v___x_1421_ = lean_array_push(v_hyps_1414_, v_fvarId_1393_);
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 0, v___x_1421_);
v___x_1423_ = v___x_1417_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v___x_1421_);
lean_ctor_set(v_reuseFailAlloc_1428_, 1, v_children_1415_);
v___x_1423_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
lean_object* v___x_1424_; lean_object* v___x_1426_; 
v___x_1424_ = lean_array_fset(v_xs_x27_1420_, v_snd_1407_, v___x_1423_);
lean_dec(v_snd_1407_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 1, v___x_1424_);
v___x_1426_ = v___x_1399_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v_varPos_1395_);
lean_ctor_set(v_reuseFailAlloc_1427_, 1, v___x_1424_);
v___x_1426_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1425_;
}
v_reusejp_1425_:
{
return v___x_1426_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0(lean_object* v_00_u03b2_1433_, lean_object* v_m_1434_, lean_object* v_a_1435_){
_start:
{
lean_object* v___x_1436_; 
v___x_1436_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_m_1434_, v_a_1435_);
return v___x_1436_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___boxed(lean_object* v_00_u03b2_1437_, lean_object* v_m_1438_, lean_object* v_a_1439_){
_start:
{
lean_object* v_res_1440_; 
v_res_1440_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0(v_00_u03b2_1437_, v_m_1438_, v_a_1439_);
lean_dec_ref(v_a_1439_);
lean_dec_ref(v_m_1438_);
return v_res_1440_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1(lean_object* v_00_u03b2_1441_, lean_object* v_m_1442_, lean_object* v_a_1443_, lean_object* v_b_1444_){
_start:
{
lean_object* v___x_1445_; 
v___x_1445_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1___redArg(v_m_1442_, v_a_1443_, v_b_1444_);
return v___x_1445_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0(lean_object* v_00_u03b2_1446_, lean_object* v_a_1447_, lean_object* v_x_1448_){
_start:
{
lean_object* v___x_1449_; 
v___x_1449_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___redArg(v_a_1447_, v_x_1448_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1450_, lean_object* v_a_1451_, lean_object* v_x_1452_){
_start:
{
lean_object* v_res_1453_; 
v_res_1453_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0_spec__0(v_00_u03b2_1450_, v_a_1451_, v_x_1452_);
lean_dec(v_x_1452_);
lean_dec_ref(v_a_1451_);
return v_res_1453_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2(lean_object* v_00_u03b2_1454_, lean_object* v_a_1455_, lean_object* v_x_1456_){
_start:
{
uint8_t v___x_1457_; 
v___x_1457_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___redArg(v_a_1455_, v_x_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1458_, lean_object* v_a_1459_, lean_object* v_x_1460_){
_start:
{
uint8_t v_res_1461_; lean_object* v_r_1462_; 
v_res_1461_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__2(v_00_u03b2_1458_, v_a_1459_, v_x_1460_);
lean_dec(v_x_1460_);
lean_dec_ref(v_a_1459_);
v_r_1462_ = lean_box(v_res_1461_);
return v_r_1462_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3(lean_object* v_00_u03b2_1463_, lean_object* v_data_1464_){
_start:
{
lean_object* v___x_1465_; 
v___x_1465_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3___redArg(v_data_1464_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4(lean_object* v_00_u03b2_1466_, lean_object* v_a_1467_, lean_object* v_b_1468_, lean_object* v_x_1469_){
_start:
{
lean_object* v___x_1470_; 
v___x_1470_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__4___redArg(v_a_1467_, v_b_1468_, v_x_1469_);
return v___x_1470_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_1471_, lean_object* v_i_1472_, lean_object* v_source_1473_, lean_object* v_target_1474_){
_start:
{
lean_object* v___x_1475_; 
v___x_1475_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4___redArg(v_i_1472_, v_source_1473_, v_target_1474_);
return v___x_1475_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_1476_, lean_object* v_x_1477_, lean_object* v_x_1478_){
_start:
{
lean_object* v___x_1479_; 
v___x_1479_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__1_spec__3_spec__4_spec__6___redArg(v_x_1477_, v_x_1478_);
return v___x_1479_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(lean_object* v_e_1480_, lean_object* v___y_1481_){
_start:
{
uint8_t v___x_1483_; 
v___x_1483_ = l_Lean_Expr_hasMVar(v_e_1480_);
if (v___x_1483_ == 0)
{
lean_object* v___x_1484_; 
v___x_1484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1484_, 0, v_e_1480_);
return v___x_1484_;
}
else
{
lean_object* v___x_1485_; lean_object* v_mctx_1486_; lean_object* v___x_1487_; lean_object* v_fst_1488_; lean_object* v_snd_1489_; lean_object* v___x_1490_; lean_object* v_cache_1491_; lean_object* v_zetaDeltaFVarIds_1492_; lean_object* v_postponed_1493_; lean_object* v_diag_1494_; lean_object* v___x_1496_; uint8_t v_isShared_1497_; uint8_t v_isSharedCheck_1503_; 
v___x_1485_ = lean_st_ref_get(v___y_1481_);
v_mctx_1486_ = lean_ctor_get(v___x_1485_, 0);
lean_inc_ref(v_mctx_1486_);
lean_dec(v___x_1485_);
v___x_1487_ = l_Lean_instantiateMVarsCore(v_mctx_1486_, v_e_1480_);
v_fst_1488_ = lean_ctor_get(v___x_1487_, 0);
lean_inc(v_fst_1488_);
v_snd_1489_ = lean_ctor_get(v___x_1487_, 1);
lean_inc(v_snd_1489_);
lean_dec_ref(v___x_1487_);
v___x_1490_ = lean_st_ref_take(v___y_1481_);
v_cache_1491_ = lean_ctor_get(v___x_1490_, 1);
v_zetaDeltaFVarIds_1492_ = lean_ctor_get(v___x_1490_, 2);
v_postponed_1493_ = lean_ctor_get(v___x_1490_, 3);
v_diag_1494_ = lean_ctor_get(v___x_1490_, 4);
v_isSharedCheck_1503_ = !lean_is_exclusive(v___x_1490_);
if (v_isSharedCheck_1503_ == 0)
{
lean_object* v_unused_1504_; 
v_unused_1504_ = lean_ctor_get(v___x_1490_, 0);
lean_dec(v_unused_1504_);
v___x_1496_ = v___x_1490_;
v_isShared_1497_ = v_isSharedCheck_1503_;
goto v_resetjp_1495_;
}
else
{
lean_inc(v_diag_1494_);
lean_inc(v_postponed_1493_);
lean_inc(v_zetaDeltaFVarIds_1492_);
lean_inc(v_cache_1491_);
lean_dec(v___x_1490_);
v___x_1496_ = lean_box(0);
v_isShared_1497_ = v_isSharedCheck_1503_;
goto v_resetjp_1495_;
}
v_resetjp_1495_:
{
lean_object* v___x_1499_; 
if (v_isShared_1497_ == 0)
{
lean_ctor_set(v___x_1496_, 0, v_snd_1489_);
v___x_1499_ = v___x_1496_;
goto v_reusejp_1498_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v_snd_1489_);
lean_ctor_set(v_reuseFailAlloc_1502_, 1, v_cache_1491_);
lean_ctor_set(v_reuseFailAlloc_1502_, 2, v_zetaDeltaFVarIds_1492_);
lean_ctor_set(v_reuseFailAlloc_1502_, 3, v_postponed_1493_);
lean_ctor_set(v_reuseFailAlloc_1502_, 4, v_diag_1494_);
v___x_1499_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1498_;
}
v_reusejp_1498_:
{
lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1500_ = lean_st_ref_put(v___y_1481_, v___x_1499_);
v___x_1501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1501_, 0, v_fst_1488_);
return v___x_1501_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg___boxed(lean_object* v_e_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
lean_object* v_res_1508_; 
v_res_1508_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v_e_1505_, v___y_1506_);
lean_dec(v___y_1506_);
return v_res_1508_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0(lean_object* v_e_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v___x_1515_; 
v___x_1515_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v_e_1509_, v___y_1511_);
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___boxed(lean_object* v_e_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_){
_start:
{
lean_object* v_res_1522_; 
v_res_1522_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0(v_e_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_);
lean_dec(v___y_1520_);
lean_dec_ref(v___y_1519_);
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
return v_res_1522_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(lean_object* v_as_1523_, size_t v_sz_1524_, size_t v_i_1525_, lean_object* v_b_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_){
_start:
{
uint8_t v___x_1532_; 
v___x_1532_ = lean_usize_dec_lt(v_i_1525_, v_sz_1524_);
if (v___x_1532_ == 0)
{
lean_object* v___x_1533_; 
v___x_1533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1533_, 0, v_b_1526_);
return v___x_1533_;
}
else
{
lean_object* v_snd_1534_; lean_object* v___x_1536_; uint8_t v_isShared_1537_; uint8_t v_isSharedCheck_1578_; 
v_snd_1534_ = lean_ctor_get(v_b_1526_, 1);
v_isSharedCheck_1578_ = !lean_is_exclusive(v_b_1526_);
if (v_isSharedCheck_1578_ == 0)
{
lean_object* v_unused_1579_; 
v_unused_1579_ = lean_ctor_get(v_b_1526_, 0);
lean_dec(v_unused_1579_);
v___x_1536_ = v_b_1526_;
v_isShared_1537_ = v_isSharedCheck_1578_;
goto v_resetjp_1535_;
}
else
{
lean_inc(v_snd_1534_);
lean_dec(v_b_1526_);
v___x_1536_ = lean_box(0);
v_isShared_1537_ = v_isSharedCheck_1578_;
goto v_resetjp_1535_;
}
v_resetjp_1535_:
{
lean_object* v___x_1538_; lean_object* v_a_1540_; lean_object* v_a_1547_; 
v___x_1538_ = lean_box(0);
v_a_1547_ = lean_array_uget_borrowed(v_as_1523_, v_i_1525_);
if (lean_obj_tag(v_a_1547_) == 0)
{
v_a_1540_ = v_snd_1534_;
goto v___jp_1539_;
}
else
{
lean_object* v_val_1548_; uint8_t v___x_1549_; 
v_val_1548_ = lean_ctor_get(v_a_1547_, 0);
v___x_1549_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1548_);
if (v___x_1549_ == 0)
{
lean_object* v___x_1550_; lean_object* v___x_1551_; 
v___x_1550_ = l_Lean_LocalDecl_type(v_val_1548_);
v___x_1551_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1550_, v___y_1528_);
if (lean_obj_tag(v___x_1551_) == 0)
{
lean_object* v_a_1552_; uint8_t v___x_1553_; 
v_a_1552_ = lean_ctor_get(v___x_1551_, 0);
lean_inc(v_a_1552_);
lean_dec_ref_known(v___x_1551_, 1);
v___x_1553_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1552_);
if (v___x_1553_ == 0)
{
lean_dec(v_a_1552_);
v_a_1540_ = v_snd_1534_;
goto v___jp_1539_;
}
else
{
lean_object* v_varPos_1554_; lean_object* v___x_1555_; 
v_varPos_1554_ = lean_ctor_get(v_snd_1534_, 0);
v___x_1555_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1554_, v_a_1552_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_);
lean_dec(v_a_1552_);
if (lean_obj_tag(v___x_1555_) == 0)
{
lean_object* v_a_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; uint8_t v___x_1559_; 
v_a_1556_ = lean_ctor_get(v___x_1555_, 0);
lean_inc(v_a_1556_);
lean_dec_ref_known(v___x_1555_, 1);
v___x_1557_ = lean_array_get_size(v_a_1556_);
v___x_1558_ = lean_unsigned_to_nat(0u);
v___x_1559_ = lean_nat_dec_eq(v___x_1557_, v___x_1558_);
if (v___x_1559_ == 0)
{
lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1560_ = l_Lean_LocalDecl_fvarId(v_val_1548_);
v___x_1561_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1534_, v___x_1560_, v_a_1556_);
v_a_1540_ = v___x_1561_;
goto v___jp_1539_;
}
else
{
lean_dec(v_a_1556_);
v_a_1540_ = v_snd_1534_;
goto v___jp_1539_;
}
}
else
{
lean_object* v_a_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1569_; 
lean_del_object(v___x_1536_);
lean_dec(v_snd_1534_);
v_a_1562_ = lean_ctor_get(v___x_1555_, 0);
v_isSharedCheck_1569_ = !lean_is_exclusive(v___x_1555_);
if (v_isSharedCheck_1569_ == 0)
{
v___x_1564_ = v___x_1555_;
v_isShared_1565_ = v_isSharedCheck_1569_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_a_1562_);
lean_dec(v___x_1555_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1569_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
lean_object* v___x_1567_; 
if (v_isShared_1565_ == 0)
{
v___x_1567_ = v___x_1564_;
goto v_reusejp_1566_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_a_1562_);
v___x_1567_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
return v___x_1567_;
}
}
}
}
}
else
{
lean_object* v_a_1570_; lean_object* v___x_1572_; uint8_t v_isShared_1573_; uint8_t v_isSharedCheck_1577_; 
lean_del_object(v___x_1536_);
lean_dec(v_snd_1534_);
v_a_1570_ = lean_ctor_get(v___x_1551_, 0);
v_isSharedCheck_1577_ = !lean_is_exclusive(v___x_1551_);
if (v_isSharedCheck_1577_ == 0)
{
v___x_1572_ = v___x_1551_;
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
else
{
lean_inc(v_a_1570_);
lean_dec(v___x_1551_);
v___x_1572_ = lean_box(0);
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
v_resetjp_1571_:
{
lean_object* v___x_1575_; 
if (v_isShared_1573_ == 0)
{
v___x_1575_ = v___x_1572_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v_a_1570_);
v___x_1575_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
return v___x_1575_;
}
}
}
}
else
{
v_a_1540_ = v_snd_1534_;
goto v___jp_1539_;
}
}
v___jp_1539_:
{
lean_object* v___x_1542_; 
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 1, v_a_1540_);
lean_ctor_set(v___x_1536_, 0, v___x_1538_);
v___x_1542_ = v___x_1536_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1546_; 
v_reuseFailAlloc_1546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1546_, 0, v___x_1538_);
lean_ctor_set(v_reuseFailAlloc_1546_, 1, v_a_1540_);
v___x_1542_ = v_reuseFailAlloc_1546_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
size_t v___x_1543_; size_t v___x_1544_; 
v___x_1543_ = ((size_t)1ULL);
v___x_1544_ = lean_usize_add(v_i_1525_, v___x_1543_);
v_i_1525_ = v___x_1544_;
v_b_1526_ = v___x_1542_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4___boxed(lean_object* v_as_1580_, lean_object* v_sz_1581_, lean_object* v_i_1582_, lean_object* v_b_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_){
_start:
{
size_t v_sz_boxed_1589_; size_t v_i_boxed_1590_; lean_object* v_res_1591_; 
v_sz_boxed_1589_ = lean_unbox_usize(v_sz_1581_);
lean_dec(v_sz_1581_);
v_i_boxed_1590_ = lean_unbox_usize(v_i_1582_);
lean_dec(v_i_1582_);
v_res_1591_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(v_as_1580_, v_sz_boxed_1589_, v_i_boxed_1590_, v_b_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_);
lean_dec(v___y_1587_);
lean_dec_ref(v___y_1586_);
lean_dec(v___y_1585_);
lean_dec_ref(v___y_1584_);
lean_dec_ref(v_as_1580_);
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(lean_object* v_as_1592_, size_t v_sz_1593_, size_t v_i_1594_, lean_object* v_b_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_){
_start:
{
uint8_t v___x_1601_; 
v___x_1601_ = lean_usize_dec_lt(v_i_1594_, v_sz_1593_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1602_; 
v___x_1602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1602_, 0, v_b_1595_);
return v___x_1602_;
}
else
{
lean_object* v_snd_1603_; lean_object* v___x_1605_; uint8_t v_isShared_1606_; uint8_t v_isSharedCheck_1647_; 
v_snd_1603_ = lean_ctor_get(v_b_1595_, 1);
v_isSharedCheck_1647_ = !lean_is_exclusive(v_b_1595_);
if (v_isSharedCheck_1647_ == 0)
{
lean_object* v_unused_1648_; 
v_unused_1648_ = lean_ctor_get(v_b_1595_, 0);
lean_dec(v_unused_1648_);
v___x_1605_ = v_b_1595_;
v_isShared_1606_ = v_isSharedCheck_1647_;
goto v_resetjp_1604_;
}
else
{
lean_inc(v_snd_1603_);
lean_dec(v_b_1595_);
v___x_1605_ = lean_box(0);
v_isShared_1606_ = v_isSharedCheck_1647_;
goto v_resetjp_1604_;
}
v_resetjp_1604_:
{
lean_object* v___x_1607_; lean_object* v_a_1609_; lean_object* v_a_1616_; 
v___x_1607_ = lean_box(0);
v_a_1616_ = lean_array_uget_borrowed(v_as_1592_, v_i_1594_);
if (lean_obj_tag(v_a_1616_) == 0)
{
v_a_1609_ = v_snd_1603_;
goto v___jp_1608_;
}
else
{
lean_object* v_val_1617_; uint8_t v___x_1618_; 
v_val_1617_ = lean_ctor_get(v_a_1616_, 0);
v___x_1618_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1617_);
if (v___x_1618_ == 0)
{
lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1619_ = l_Lean_LocalDecl_type(v_val_1617_);
v___x_1620_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1619_, v___y_1597_);
if (lean_obj_tag(v___x_1620_) == 0)
{
lean_object* v_a_1621_; uint8_t v___x_1622_; 
v_a_1621_ = lean_ctor_get(v___x_1620_, 0);
lean_inc(v_a_1621_);
lean_dec_ref_known(v___x_1620_, 1);
v___x_1622_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1621_);
if (v___x_1622_ == 0)
{
lean_dec(v_a_1621_);
v_a_1609_ = v_snd_1603_;
goto v___jp_1608_;
}
else
{
lean_object* v_varPos_1623_; lean_object* v___x_1624_; 
v_varPos_1623_ = lean_ctor_get(v_snd_1603_, 0);
v___x_1624_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1623_, v_a_1621_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_);
lean_dec(v_a_1621_);
if (lean_obj_tag(v___x_1624_) == 0)
{
lean_object* v_a_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; uint8_t v___x_1628_; 
v_a_1625_ = lean_ctor_get(v___x_1624_, 0);
lean_inc(v_a_1625_);
lean_dec_ref_known(v___x_1624_, 1);
v___x_1626_ = lean_array_get_size(v_a_1625_);
v___x_1627_ = lean_unsigned_to_nat(0u);
v___x_1628_ = lean_nat_dec_eq(v___x_1626_, v___x_1627_);
if (v___x_1628_ == 0)
{
lean_object* v___x_1629_; lean_object* v___x_1630_; 
v___x_1629_ = l_Lean_LocalDecl_fvarId(v_val_1617_);
v___x_1630_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1603_, v___x_1629_, v_a_1625_);
v_a_1609_ = v___x_1630_;
goto v___jp_1608_;
}
else
{
lean_dec(v_a_1625_);
v_a_1609_ = v_snd_1603_;
goto v___jp_1608_;
}
}
else
{
lean_object* v_a_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1638_; 
lean_del_object(v___x_1605_);
lean_dec(v_snd_1603_);
v_a_1631_ = lean_ctor_get(v___x_1624_, 0);
v_isSharedCheck_1638_ = !lean_is_exclusive(v___x_1624_);
if (v_isSharedCheck_1638_ == 0)
{
v___x_1633_ = v___x_1624_;
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_a_1631_);
lean_dec(v___x_1624_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1636_; 
if (v_isShared_1634_ == 0)
{
v___x_1636_ = v___x_1633_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v_a_1631_);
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
else
{
lean_object* v_a_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1646_; 
lean_del_object(v___x_1605_);
lean_dec(v_snd_1603_);
v_a_1639_ = lean_ctor_get(v___x_1620_, 0);
v_isSharedCheck_1646_ = !lean_is_exclusive(v___x_1620_);
if (v_isSharedCheck_1646_ == 0)
{
v___x_1641_ = v___x_1620_;
v_isShared_1642_ = v_isSharedCheck_1646_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_a_1639_);
lean_dec(v___x_1620_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1646_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v___x_1644_; 
if (v_isShared_1642_ == 0)
{
v___x_1644_ = v___x_1641_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1645_; 
v_reuseFailAlloc_1645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1645_, 0, v_a_1639_);
v___x_1644_ = v_reuseFailAlloc_1645_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
return v___x_1644_;
}
}
}
}
else
{
v_a_1609_ = v_snd_1603_;
goto v___jp_1608_;
}
}
v___jp_1608_:
{
lean_object* v___x_1611_; 
if (v_isShared_1606_ == 0)
{
lean_ctor_set(v___x_1605_, 1, v_a_1609_);
lean_ctor_set(v___x_1605_, 0, v___x_1607_);
v___x_1611_ = v___x_1605_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v___x_1607_);
lean_ctor_set(v_reuseFailAlloc_1615_, 1, v_a_1609_);
v___x_1611_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
size_t v___x_1612_; size_t v___x_1613_; lean_object* v___x_1614_; 
v___x_1612_ = ((size_t)1ULL);
v___x_1613_ = lean_usize_add(v_i_1594_, v___x_1612_);
v___x_1614_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3_spec__4(v_as_1592_, v_sz_1593_, v___x_1613_, v___x_1611_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_);
return v___x_1614_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3___boxed(lean_object* v_as_1649_, lean_object* v_sz_1650_, lean_object* v_i_1651_, lean_object* v_b_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_){
_start:
{
size_t v_sz_boxed_1658_; size_t v_i_boxed_1659_; lean_object* v_res_1660_; 
v_sz_boxed_1658_ = lean_unbox_usize(v_sz_1650_);
lean_dec(v_sz_1650_);
v_i_boxed_1659_ = lean_unbox_usize(v_i_1651_);
lean_dec(v_i_1651_);
v_res_1660_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(v_as_1649_, v_sz_boxed_1658_, v_i_boxed_1659_, v_b_1652_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_);
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec(v___y_1654_);
lean_dec_ref(v___y_1653_);
lean_dec_ref(v_as_1649_);
return v_res_1660_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(lean_object* v_init_1661_, lean_object* v_n_1662_, lean_object* v_b_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_){
_start:
{
if (lean_obj_tag(v_n_1662_) == 0)
{
lean_object* v_cs_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; size_t v_sz_1672_; size_t v___x_1673_; lean_object* v___x_1674_; 
v_cs_1669_ = lean_ctor_get(v_n_1662_, 0);
v___x_1670_ = lean_box(0);
v___x_1671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1670_);
lean_ctor_set(v___x_1671_, 1, v_b_1663_);
v_sz_1672_ = lean_array_size(v_cs_1669_);
v___x_1673_ = ((size_t)0ULL);
v___x_1674_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(v_init_1661_, v_cs_1669_, v_sz_1672_, v___x_1673_, v___x_1671_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_);
if (lean_obj_tag(v___x_1674_) == 0)
{
lean_object* v_a_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1689_; 
v_a_1675_ = lean_ctor_get(v___x_1674_, 0);
v_isSharedCheck_1689_ = !lean_is_exclusive(v___x_1674_);
if (v_isSharedCheck_1689_ == 0)
{
v___x_1677_ = v___x_1674_;
v_isShared_1678_ = v_isSharedCheck_1689_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_a_1675_);
lean_dec(v___x_1674_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1689_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v_fst_1679_; 
v_fst_1679_ = lean_ctor_get(v_a_1675_, 0);
if (lean_obj_tag(v_fst_1679_) == 0)
{
lean_object* v_snd_1680_; lean_object* v___x_1681_; lean_object* v___x_1683_; 
v_snd_1680_ = lean_ctor_get(v_a_1675_, 1);
lean_inc(v_snd_1680_);
lean_dec(v_a_1675_);
v___x_1681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1681_, 0, v_snd_1680_);
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 0, v___x_1681_);
v___x_1683_ = v___x_1677_;
goto v_reusejp_1682_;
}
else
{
lean_object* v_reuseFailAlloc_1684_; 
v_reuseFailAlloc_1684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1684_, 0, v___x_1681_);
v___x_1683_ = v_reuseFailAlloc_1684_;
goto v_reusejp_1682_;
}
v_reusejp_1682_:
{
return v___x_1683_;
}
}
else
{
lean_object* v_val_1685_; lean_object* v___x_1687_; 
lean_inc_ref(v_fst_1679_);
lean_dec(v_a_1675_);
v_val_1685_ = lean_ctor_get(v_fst_1679_, 0);
lean_inc(v_val_1685_);
lean_dec_ref_known(v_fst_1679_, 1);
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 0, v_val_1685_);
v___x_1687_ = v___x_1677_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1688_; 
v_reuseFailAlloc_1688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1688_, 0, v_val_1685_);
v___x_1687_ = v_reuseFailAlloc_1688_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
return v___x_1687_;
}
}
}
}
else
{
lean_object* v_a_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1697_; 
v_a_1690_ = lean_ctor_get(v___x_1674_, 0);
v_isSharedCheck_1697_ = !lean_is_exclusive(v___x_1674_);
if (v_isSharedCheck_1697_ == 0)
{
v___x_1692_ = v___x_1674_;
v_isShared_1693_ = v_isSharedCheck_1697_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_a_1690_);
lean_dec(v___x_1674_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1697_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
lean_object* v___x_1695_; 
if (v_isShared_1693_ == 0)
{
v___x_1695_ = v___x_1692_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_a_1690_);
v___x_1695_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
return v___x_1695_;
}
}
}
}
else
{
lean_object* v_vs_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; size_t v_sz_1701_; size_t v___x_1702_; lean_object* v___x_1703_; 
v_vs_1698_ = lean_ctor_get(v_n_1662_, 0);
v___x_1699_ = lean_box(0);
v___x_1700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1700_, 0, v___x_1699_);
lean_ctor_set(v___x_1700_, 1, v_b_1663_);
v_sz_1701_ = lean_array_size(v_vs_1698_);
v___x_1702_ = ((size_t)0ULL);
v___x_1703_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__3(v_vs_1698_, v_sz_1701_, v___x_1702_, v___x_1700_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_);
if (lean_obj_tag(v___x_1703_) == 0)
{
lean_object* v_a_1704_; lean_object* v___x_1706_; uint8_t v_isShared_1707_; uint8_t v_isSharedCheck_1718_; 
v_a_1704_ = lean_ctor_get(v___x_1703_, 0);
v_isSharedCheck_1718_ = !lean_is_exclusive(v___x_1703_);
if (v_isSharedCheck_1718_ == 0)
{
v___x_1706_ = v___x_1703_;
v_isShared_1707_ = v_isSharedCheck_1718_;
goto v_resetjp_1705_;
}
else
{
lean_inc(v_a_1704_);
lean_dec(v___x_1703_);
v___x_1706_ = lean_box(0);
v_isShared_1707_ = v_isSharedCheck_1718_;
goto v_resetjp_1705_;
}
v_resetjp_1705_:
{
lean_object* v_fst_1708_; 
v_fst_1708_ = lean_ctor_get(v_a_1704_, 0);
if (lean_obj_tag(v_fst_1708_) == 0)
{
lean_object* v_snd_1709_; lean_object* v___x_1710_; lean_object* v___x_1712_; 
v_snd_1709_ = lean_ctor_get(v_a_1704_, 1);
lean_inc(v_snd_1709_);
lean_dec(v_a_1704_);
v___x_1710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1710_, 0, v_snd_1709_);
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 0, v___x_1710_);
v___x_1712_ = v___x_1706_;
goto v_reusejp_1711_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v___x_1710_);
v___x_1712_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1711_;
}
v_reusejp_1711_:
{
return v___x_1712_;
}
}
else
{
lean_object* v_val_1714_; lean_object* v___x_1716_; 
lean_inc_ref(v_fst_1708_);
lean_dec(v_a_1704_);
v_val_1714_ = lean_ctor_get(v_fst_1708_, 0);
lean_inc(v_val_1714_);
lean_dec_ref_known(v_fst_1708_, 1);
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 0, v_val_1714_);
v___x_1716_ = v___x_1706_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v_val_1714_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
return v___x_1716_;
}
}
}
}
else
{
lean_object* v_a_1719_; lean_object* v___x_1721_; uint8_t v_isShared_1722_; uint8_t v_isSharedCheck_1726_; 
v_a_1719_ = lean_ctor_get(v___x_1703_, 0);
v_isSharedCheck_1726_ = !lean_is_exclusive(v___x_1703_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1721_ = v___x_1703_;
v_isShared_1722_ = v_isSharedCheck_1726_;
goto v_resetjp_1720_;
}
else
{
lean_inc(v_a_1719_);
lean_dec(v___x_1703_);
v___x_1721_ = lean_box(0);
v_isShared_1722_ = v_isSharedCheck_1726_;
goto v_resetjp_1720_;
}
v_resetjp_1720_:
{
lean_object* v___x_1724_; 
if (v_isShared_1722_ == 0)
{
v___x_1724_ = v___x_1721_;
goto v_reusejp_1723_;
}
else
{
lean_object* v_reuseFailAlloc_1725_; 
v_reuseFailAlloc_1725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1725_, 0, v_a_1719_);
v___x_1724_ = v_reuseFailAlloc_1725_;
goto v_reusejp_1723_;
}
v_reusejp_1723_:
{
return v___x_1724_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(lean_object* v_init_1727_, lean_object* v_as_1728_, size_t v_sz_1729_, size_t v_i_1730_, lean_object* v_b_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_){
_start:
{
uint8_t v___x_1737_; 
v___x_1737_ = lean_usize_dec_lt(v_i_1730_, v_sz_1729_);
if (v___x_1737_ == 0)
{
lean_object* v___x_1738_; 
v___x_1738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1738_, 0, v_b_1731_);
return v___x_1738_;
}
else
{
lean_object* v_snd_1739_; lean_object* v___x_1741_; uint8_t v_isShared_1742_; uint8_t v_isSharedCheck_1773_; 
v_snd_1739_ = lean_ctor_get(v_b_1731_, 1);
v_isSharedCheck_1773_ = !lean_is_exclusive(v_b_1731_);
if (v_isSharedCheck_1773_ == 0)
{
lean_object* v_unused_1774_; 
v_unused_1774_ = lean_ctor_get(v_b_1731_, 0);
lean_dec(v_unused_1774_);
v___x_1741_ = v_b_1731_;
v_isShared_1742_ = v_isSharedCheck_1773_;
goto v_resetjp_1740_;
}
else
{
lean_inc(v_snd_1739_);
lean_dec(v_b_1731_);
v___x_1741_ = lean_box(0);
v_isShared_1742_ = v_isSharedCheck_1773_;
goto v_resetjp_1740_;
}
v_resetjp_1740_:
{
lean_object* v___x_1743_; lean_object* v_a_1744_; lean_object* v___x_1745_; 
v___x_1743_ = lean_box(0);
v_a_1744_ = lean_array_uget_borrowed(v_as_1728_, v_i_1730_);
lean_inc(v_snd_1739_);
v___x_1745_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1727_, v_a_1744_, v_snd_1739_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
if (lean_obj_tag(v___x_1745_) == 0)
{
lean_object* v_a_1746_; lean_object* v___x_1748_; uint8_t v_isShared_1749_; uint8_t v_isSharedCheck_1764_; 
v_a_1746_ = lean_ctor_get(v___x_1745_, 0);
v_isSharedCheck_1764_ = !lean_is_exclusive(v___x_1745_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1748_ = v___x_1745_;
v_isShared_1749_ = v_isSharedCheck_1764_;
goto v_resetjp_1747_;
}
else
{
lean_inc(v_a_1746_);
lean_dec(v___x_1745_);
v___x_1748_ = lean_box(0);
v_isShared_1749_ = v_isSharedCheck_1764_;
goto v_resetjp_1747_;
}
v_resetjp_1747_:
{
if (lean_obj_tag(v_a_1746_) == 0)
{
lean_object* v___x_1750_; lean_object* v___x_1752_; 
v___x_1750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1750_, 0, v_a_1746_);
if (v_isShared_1742_ == 0)
{
lean_ctor_set(v___x_1741_, 0, v___x_1750_);
v___x_1752_ = v___x_1741_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1750_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v_snd_1739_);
v___x_1752_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
lean_object* v___x_1754_; 
if (v_isShared_1749_ == 0)
{
lean_ctor_set(v___x_1748_, 0, v___x_1752_);
v___x_1754_ = v___x_1748_;
goto v_reusejp_1753_;
}
else
{
lean_object* v_reuseFailAlloc_1755_; 
v_reuseFailAlloc_1755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1755_, 0, v___x_1752_);
v___x_1754_ = v_reuseFailAlloc_1755_;
goto v_reusejp_1753_;
}
v_reusejp_1753_:
{
return v___x_1754_;
}
}
}
else
{
lean_object* v_a_1757_; lean_object* v___x_1759_; 
lean_del_object(v___x_1748_);
lean_dec(v_snd_1739_);
v_a_1757_ = lean_ctor_get(v_a_1746_, 0);
lean_inc(v_a_1757_);
lean_dec_ref_known(v_a_1746_, 1);
if (v_isShared_1742_ == 0)
{
lean_ctor_set(v___x_1741_, 1, v_a_1757_);
lean_ctor_set(v___x_1741_, 0, v___x_1743_);
v___x_1759_ = v___x_1741_;
goto v_reusejp_1758_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v___x_1743_);
lean_ctor_set(v_reuseFailAlloc_1763_, 1, v_a_1757_);
v___x_1759_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1758_;
}
v_reusejp_1758_:
{
size_t v___x_1760_; size_t v___x_1761_; 
v___x_1760_ = ((size_t)1ULL);
v___x_1761_ = lean_usize_add(v_i_1730_, v___x_1760_);
v_i_1730_ = v___x_1761_;
v_b_1731_ = v___x_1759_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1765_; lean_object* v___x_1767_; uint8_t v_isShared_1768_; uint8_t v_isSharedCheck_1772_; 
lean_del_object(v___x_1741_);
lean_dec(v_snd_1739_);
v_a_1765_ = lean_ctor_get(v___x_1745_, 0);
v_isSharedCheck_1772_ = !lean_is_exclusive(v___x_1745_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1767_ = v___x_1745_;
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
else
{
lean_inc(v_a_1765_);
lean_dec(v___x_1745_);
v___x_1767_ = lean_box(0);
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
v_resetjp_1766_:
{
lean_object* v___x_1770_; 
if (v_isShared_1768_ == 0)
{
v___x_1770_ = v___x_1767_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_a_1765_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
return v___x_1770_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2___boxed(lean_object* v_init_1775_, lean_object* v_as_1776_, lean_object* v_sz_1777_, lean_object* v_i_1778_, lean_object* v_b_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_){
_start:
{
size_t v_sz_boxed_1785_; size_t v_i_boxed_1786_; lean_object* v_res_1787_; 
v_sz_boxed_1785_ = lean_unbox_usize(v_sz_1777_);
lean_dec(v_sz_1777_);
v_i_boxed_1786_ = lean_unbox_usize(v_i_1778_);
lean_dec(v_i_1778_);
v_res_1787_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1_spec__2(v_init_1775_, v_as_1776_, v_sz_boxed_1785_, v_i_boxed_1786_, v_b_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_);
lean_dec(v___y_1783_);
lean_dec_ref(v___y_1782_);
lean_dec(v___y_1781_);
lean_dec_ref(v___y_1780_);
lean_dec_ref(v_as_1776_);
lean_dec_ref(v_init_1775_);
return v_res_1787_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1___boxed(lean_object* v_init_1788_, lean_object* v_n_1789_, lean_object* v_b_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_){
_start:
{
lean_object* v_res_1796_; 
v_res_1796_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1788_, v_n_1789_, v_b_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_);
lean_dec(v___y_1794_);
lean_dec_ref(v___y_1793_);
lean_dec(v___y_1792_);
lean_dec_ref(v___y_1791_);
lean_dec_ref(v_n_1789_);
lean_dec_ref(v_init_1788_);
return v_res_1796_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(lean_object* v_as_1797_, size_t v_sz_1798_, size_t v_i_1799_, lean_object* v_b_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_){
_start:
{
uint8_t v___x_1806_; 
v___x_1806_ = lean_usize_dec_lt(v_i_1799_, v_sz_1798_);
if (v___x_1806_ == 0)
{
lean_object* v___x_1807_; 
v___x_1807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1807_, 0, v_b_1800_);
return v___x_1807_;
}
else
{
lean_object* v_snd_1808_; lean_object* v___x_1810_; uint8_t v_isShared_1811_; uint8_t v_isSharedCheck_1852_; 
v_snd_1808_ = lean_ctor_get(v_b_1800_, 1);
v_isSharedCheck_1852_ = !lean_is_exclusive(v_b_1800_);
if (v_isSharedCheck_1852_ == 0)
{
lean_object* v_unused_1853_; 
v_unused_1853_ = lean_ctor_get(v_b_1800_, 0);
lean_dec(v_unused_1853_);
v___x_1810_ = v_b_1800_;
v_isShared_1811_ = v_isSharedCheck_1852_;
goto v_resetjp_1809_;
}
else
{
lean_inc(v_snd_1808_);
lean_dec(v_b_1800_);
v___x_1810_ = lean_box(0);
v_isShared_1811_ = v_isSharedCheck_1852_;
goto v_resetjp_1809_;
}
v_resetjp_1809_:
{
lean_object* v___x_1812_; lean_object* v_a_1814_; lean_object* v_a_1821_; 
v___x_1812_ = lean_box(0);
v_a_1821_ = lean_array_uget_borrowed(v_as_1797_, v_i_1799_);
if (lean_obj_tag(v_a_1821_) == 0)
{
v_a_1814_ = v_snd_1808_;
goto v___jp_1813_;
}
else
{
lean_object* v_val_1822_; uint8_t v___x_1823_; 
v_val_1822_ = lean_ctor_get(v_a_1821_, 0);
v___x_1823_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1822_);
if (v___x_1823_ == 0)
{
lean_object* v___x_1824_; lean_object* v___x_1825_; 
v___x_1824_ = l_Lean_LocalDecl_type(v_val_1822_);
v___x_1825_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1824_, v___y_1802_);
if (lean_obj_tag(v___x_1825_) == 0)
{
lean_object* v_a_1826_; uint8_t v___x_1827_; 
v_a_1826_ = lean_ctor_get(v___x_1825_, 0);
lean_inc(v_a_1826_);
lean_dec_ref_known(v___x_1825_, 1);
v___x_1827_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1826_);
if (v___x_1827_ == 0)
{
lean_dec(v_a_1826_);
v_a_1814_ = v_snd_1808_;
goto v___jp_1813_;
}
else
{
lean_object* v_varPos_1828_; lean_object* v___x_1829_; 
v_varPos_1828_ = lean_ctor_get(v_snd_1808_, 0);
v___x_1829_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1828_, v_a_1826_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
lean_dec(v_a_1826_);
if (lean_obj_tag(v___x_1829_) == 0)
{
lean_object* v_a_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; uint8_t v___x_1833_; 
v_a_1830_ = lean_ctor_get(v___x_1829_, 0);
lean_inc(v_a_1830_);
lean_dec_ref_known(v___x_1829_, 1);
v___x_1831_ = lean_array_get_size(v_a_1830_);
v___x_1832_ = lean_unsigned_to_nat(0u);
v___x_1833_ = lean_nat_dec_eq(v___x_1831_, v___x_1832_);
if (v___x_1833_ == 0)
{
lean_object* v___x_1834_; lean_object* v___x_1835_; 
v___x_1834_ = l_Lean_LocalDecl_fvarId(v_val_1822_);
v___x_1835_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1808_, v___x_1834_, v_a_1830_);
v_a_1814_ = v___x_1835_;
goto v___jp_1813_;
}
else
{
lean_dec(v_a_1830_);
v_a_1814_ = v_snd_1808_;
goto v___jp_1813_;
}
}
else
{
lean_object* v_a_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1843_; 
lean_del_object(v___x_1810_);
lean_dec(v_snd_1808_);
v_a_1836_ = lean_ctor_get(v___x_1829_, 0);
v_isSharedCheck_1843_ = !lean_is_exclusive(v___x_1829_);
if (v_isSharedCheck_1843_ == 0)
{
v___x_1838_ = v___x_1829_;
v_isShared_1839_ = v_isSharedCheck_1843_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_a_1836_);
lean_dec(v___x_1829_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1843_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1841_; 
if (v_isShared_1839_ == 0)
{
v___x_1841_ = v___x_1838_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v_a_1836_);
v___x_1841_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
return v___x_1841_;
}
}
}
}
}
else
{
lean_object* v_a_1844_; lean_object* v___x_1846_; uint8_t v_isShared_1847_; uint8_t v_isSharedCheck_1851_; 
lean_del_object(v___x_1810_);
lean_dec(v_snd_1808_);
v_a_1844_ = lean_ctor_get(v___x_1825_, 0);
v_isSharedCheck_1851_ = !lean_is_exclusive(v___x_1825_);
if (v_isSharedCheck_1851_ == 0)
{
v___x_1846_ = v___x_1825_;
v_isShared_1847_ = v_isSharedCheck_1851_;
goto v_resetjp_1845_;
}
else
{
lean_inc(v_a_1844_);
lean_dec(v___x_1825_);
v___x_1846_ = lean_box(0);
v_isShared_1847_ = v_isSharedCheck_1851_;
goto v_resetjp_1845_;
}
v_resetjp_1845_:
{
lean_object* v___x_1849_; 
if (v_isShared_1847_ == 0)
{
v___x_1849_ = v___x_1846_;
goto v_reusejp_1848_;
}
else
{
lean_object* v_reuseFailAlloc_1850_; 
v_reuseFailAlloc_1850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1850_, 0, v_a_1844_);
v___x_1849_ = v_reuseFailAlloc_1850_;
goto v_reusejp_1848_;
}
v_reusejp_1848_:
{
return v___x_1849_;
}
}
}
}
else
{
v_a_1814_ = v_snd_1808_;
goto v___jp_1813_;
}
}
v___jp_1813_:
{
lean_object* v___x_1816_; 
if (v_isShared_1811_ == 0)
{
lean_ctor_set(v___x_1810_, 1, v_a_1814_);
lean_ctor_set(v___x_1810_, 0, v___x_1812_);
v___x_1816_ = v___x_1810_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1820_; 
v_reuseFailAlloc_1820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1820_, 0, v___x_1812_);
lean_ctor_set(v_reuseFailAlloc_1820_, 1, v_a_1814_);
v___x_1816_ = v_reuseFailAlloc_1820_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
size_t v___x_1817_; size_t v___x_1818_; 
v___x_1817_ = ((size_t)1ULL);
v___x_1818_ = lean_usize_add(v_i_1799_, v___x_1817_);
v_i_1799_ = v___x_1818_;
v_b_1800_ = v___x_1816_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5___boxed(lean_object* v_as_1854_, lean_object* v_sz_1855_, lean_object* v_i_1856_, lean_object* v_b_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_){
_start:
{
size_t v_sz_boxed_1863_; size_t v_i_boxed_1864_; lean_object* v_res_1865_; 
v_sz_boxed_1863_ = lean_unbox_usize(v_sz_1855_);
lean_dec(v_sz_1855_);
v_i_boxed_1864_ = lean_unbox_usize(v_i_1856_);
lean_dec(v_i_1856_);
v_res_1865_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(v_as_1854_, v_sz_boxed_1863_, v_i_boxed_1864_, v_b_1857_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_);
lean_dec(v___y_1861_);
lean_dec_ref(v___y_1860_);
lean_dec(v___y_1859_);
lean_dec_ref(v___y_1858_);
lean_dec_ref(v_as_1854_);
return v_res_1865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(lean_object* v_as_1866_, size_t v_sz_1867_, size_t v_i_1868_, lean_object* v_b_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_){
_start:
{
uint8_t v___x_1875_; 
v___x_1875_ = lean_usize_dec_lt(v_i_1868_, v_sz_1867_);
if (v___x_1875_ == 0)
{
lean_object* v___x_1876_; 
v___x_1876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1876_, 0, v_b_1869_);
return v___x_1876_;
}
else
{
lean_object* v_snd_1877_; lean_object* v___x_1879_; uint8_t v_isShared_1880_; uint8_t v_isSharedCheck_1921_; 
v_snd_1877_ = lean_ctor_get(v_b_1869_, 1);
v_isSharedCheck_1921_ = !lean_is_exclusive(v_b_1869_);
if (v_isSharedCheck_1921_ == 0)
{
lean_object* v_unused_1922_; 
v_unused_1922_ = lean_ctor_get(v_b_1869_, 0);
lean_dec(v_unused_1922_);
v___x_1879_ = v_b_1869_;
v_isShared_1880_ = v_isSharedCheck_1921_;
goto v_resetjp_1878_;
}
else
{
lean_inc(v_snd_1877_);
lean_dec(v_b_1869_);
v___x_1879_ = lean_box(0);
v_isShared_1880_ = v_isSharedCheck_1921_;
goto v_resetjp_1878_;
}
v_resetjp_1878_:
{
lean_object* v___x_1881_; lean_object* v_a_1883_; lean_object* v_a_1890_; 
v___x_1881_ = lean_box(0);
v_a_1890_ = lean_array_uget_borrowed(v_as_1866_, v_i_1868_);
if (lean_obj_tag(v_a_1890_) == 0)
{
v_a_1883_ = v_snd_1877_;
goto v___jp_1882_;
}
else
{
lean_object* v_val_1891_; uint8_t v___x_1892_; 
v_val_1891_ = lean_ctor_get(v_a_1890_, 0);
v___x_1892_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1891_);
if (v___x_1892_ == 0)
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
v___x_1893_ = l_Lean_LocalDecl_type(v_val_1891_);
v___x_1894_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v___x_1893_, v___y_1871_);
if (lean_obj_tag(v___x_1894_) == 0)
{
lean_object* v_a_1895_; uint8_t v___x_1896_; 
v_a_1895_ = lean_ctor_get(v___x_1894_, 0);
lean_inc(v_a_1895_);
lean_dec_ref_known(v___x_1894_, 1);
v___x_1896_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_a_1895_);
if (v___x_1896_ == 0)
{
lean_dec(v_a_1895_);
v_a_1883_ = v_snd_1877_;
goto v___jp_1882_;
}
else
{
lean_object* v_varPos_1897_; lean_object* v___x_1898_; 
v_varPos_1897_ = lean_ctor_get(v_snd_1877_, 0);
v___x_1898_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests(v_varPos_1897_, v_a_1895_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_);
lean_dec(v_a_1895_);
if (lean_obj_tag(v___x_1898_) == 0)
{
lean_object* v_a_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; uint8_t v___x_1902_; 
v_a_1899_ = lean_ctor_get(v___x_1898_, 0);
lean_inc(v_a_1899_);
lean_dec_ref_known(v___x_1898_, 1);
v___x_1900_ = lean_array_get_size(v_a_1899_);
v___x_1901_ = lean_unsigned_to_nat(0u);
v___x_1902_ = lean_nat_dec_eq(v___x_1900_, v___x_1901_);
if (v___x_1902_ == 0)
{
lean_object* v___x_1903_; lean_object* v___x_1904_; 
v___x_1903_ = l_Lean_LocalDecl_fvarId(v_val_1891_);
v___x_1904_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert(v_snd_1877_, v___x_1903_, v_a_1899_);
v_a_1883_ = v___x_1904_;
goto v___jp_1882_;
}
else
{
lean_dec(v_a_1899_);
v_a_1883_ = v_snd_1877_;
goto v___jp_1882_;
}
}
else
{
lean_object* v_a_1905_; lean_object* v___x_1907_; uint8_t v_isShared_1908_; uint8_t v_isSharedCheck_1912_; 
lean_del_object(v___x_1879_);
lean_dec(v_snd_1877_);
v_a_1905_ = lean_ctor_get(v___x_1898_, 0);
v_isSharedCheck_1912_ = !lean_is_exclusive(v___x_1898_);
if (v_isSharedCheck_1912_ == 0)
{
v___x_1907_ = v___x_1898_;
v_isShared_1908_ = v_isSharedCheck_1912_;
goto v_resetjp_1906_;
}
else
{
lean_inc(v_a_1905_);
lean_dec(v___x_1898_);
v___x_1907_ = lean_box(0);
v_isShared_1908_ = v_isSharedCheck_1912_;
goto v_resetjp_1906_;
}
v_resetjp_1906_:
{
lean_object* v___x_1910_; 
if (v_isShared_1908_ == 0)
{
v___x_1910_ = v___x_1907_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v_a_1905_);
v___x_1910_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
return v___x_1910_;
}
}
}
}
}
else
{
lean_object* v_a_1913_; lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1920_; 
lean_del_object(v___x_1879_);
lean_dec(v_snd_1877_);
v_a_1913_ = lean_ctor_get(v___x_1894_, 0);
v_isSharedCheck_1920_ = !lean_is_exclusive(v___x_1894_);
if (v_isSharedCheck_1920_ == 0)
{
v___x_1915_ = v___x_1894_;
v_isShared_1916_ = v_isSharedCheck_1920_;
goto v_resetjp_1914_;
}
else
{
lean_inc(v_a_1913_);
lean_dec(v___x_1894_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1920_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
lean_object* v___x_1918_; 
if (v_isShared_1916_ == 0)
{
v___x_1918_ = v___x_1915_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v_a_1913_);
v___x_1918_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
return v___x_1918_;
}
}
}
}
else
{
v_a_1883_ = v_snd_1877_;
goto v___jp_1882_;
}
}
v___jp_1882_:
{
lean_object* v___x_1885_; 
if (v_isShared_1880_ == 0)
{
lean_ctor_set(v___x_1879_, 1, v_a_1883_);
lean_ctor_set(v___x_1879_, 0, v___x_1881_);
v___x_1885_ = v___x_1879_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1889_; 
v_reuseFailAlloc_1889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1889_, 0, v___x_1881_);
lean_ctor_set(v_reuseFailAlloc_1889_, 1, v_a_1883_);
v___x_1885_ = v_reuseFailAlloc_1889_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
size_t v___x_1886_; size_t v___x_1887_; lean_object* v___x_1888_; 
v___x_1886_ = ((size_t)1ULL);
v___x_1887_ = lean_usize_add(v_i_1868_, v___x_1886_);
v___x_1888_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2_spec__5(v_as_1866_, v_sz_1867_, v___x_1887_, v___x_1885_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_);
return v___x_1888_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2___boxed(lean_object* v_as_1923_, lean_object* v_sz_1924_, lean_object* v_i_1925_, lean_object* v_b_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_){
_start:
{
size_t v_sz_boxed_1932_; size_t v_i_boxed_1933_; lean_object* v_res_1934_; 
v_sz_boxed_1932_ = lean_unbox_usize(v_sz_1924_);
lean_dec(v_sz_1924_);
v_i_boxed_1933_ = lean_unbox_usize(v_i_1925_);
lean_dec(v_i_1925_);
v_res_1934_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(v_as_1923_, v_sz_boxed_1932_, v_i_boxed_1933_, v_b_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
lean_dec(v___y_1930_);
lean_dec_ref(v___y_1929_);
lean_dec(v___y_1928_);
lean_dec_ref(v___y_1927_);
lean_dec_ref(v_as_1923_);
return v_res_1934_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(lean_object* v_t_1935_, lean_object* v_init_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_){
_start:
{
lean_object* v_root_1942_; lean_object* v_tail_1943_; lean_object* v___x_1944_; 
v_root_1942_ = lean_ctor_get(v_t_1935_, 0);
v_tail_1943_ = lean_ctor_get(v_t_1935_, 1);
lean_inc_ref(v_init_1936_);
v___x_1944_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__1(v_init_1936_, v_root_1942_, v_init_1936_, v___y_1937_, v___y_1938_, v___y_1939_, v___y_1940_);
lean_dec_ref(v_init_1936_);
if (lean_obj_tag(v___x_1944_) == 0)
{
lean_object* v_a_1945_; lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1981_; 
v_a_1945_ = lean_ctor_get(v___x_1944_, 0);
v_isSharedCheck_1981_ = !lean_is_exclusive(v___x_1944_);
if (v_isSharedCheck_1981_ == 0)
{
v___x_1947_ = v___x_1944_;
v_isShared_1948_ = v_isSharedCheck_1981_;
goto v_resetjp_1946_;
}
else
{
lean_inc(v_a_1945_);
lean_dec(v___x_1944_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1981_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
if (lean_obj_tag(v_a_1945_) == 0)
{
lean_object* v_a_1949_; lean_object* v___x_1951_; 
v_a_1949_ = lean_ctor_get(v_a_1945_, 0);
lean_inc(v_a_1949_);
lean_dec_ref_known(v_a_1945_, 1);
if (v_isShared_1948_ == 0)
{
lean_ctor_set(v___x_1947_, 0, v_a_1949_);
v___x_1951_ = v___x_1947_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v_a_1949_);
v___x_1951_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
return v___x_1951_;
}
}
else
{
lean_object* v_a_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; size_t v_sz_1956_; size_t v___x_1957_; lean_object* v___x_1958_; 
lean_del_object(v___x_1947_);
v_a_1953_ = lean_ctor_get(v_a_1945_, 0);
lean_inc(v_a_1953_);
lean_dec_ref_known(v_a_1945_, 1);
v___x_1954_ = lean_box(0);
v___x_1955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1955_, 0, v___x_1954_);
lean_ctor_set(v___x_1955_, 1, v_a_1953_);
v_sz_1956_ = lean_array_size(v_tail_1943_);
v___x_1957_ = ((size_t)0ULL);
v___x_1958_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1_spec__2(v_tail_1943_, v_sz_1956_, v___x_1957_, v___x_1955_, v___y_1937_, v___y_1938_, v___y_1939_, v___y_1940_);
if (lean_obj_tag(v___x_1958_) == 0)
{
lean_object* v_a_1959_; lean_object* v___x_1961_; uint8_t v_isShared_1962_; uint8_t v_isSharedCheck_1972_; 
v_a_1959_ = lean_ctor_get(v___x_1958_, 0);
v_isSharedCheck_1972_ = !lean_is_exclusive(v___x_1958_);
if (v_isSharedCheck_1972_ == 0)
{
v___x_1961_ = v___x_1958_;
v_isShared_1962_ = v_isSharedCheck_1972_;
goto v_resetjp_1960_;
}
else
{
lean_inc(v_a_1959_);
lean_dec(v___x_1958_);
v___x_1961_ = lean_box(0);
v_isShared_1962_ = v_isSharedCheck_1972_;
goto v_resetjp_1960_;
}
v_resetjp_1960_:
{
lean_object* v_fst_1963_; 
v_fst_1963_ = lean_ctor_get(v_a_1959_, 0);
if (lean_obj_tag(v_fst_1963_) == 0)
{
lean_object* v_snd_1964_; lean_object* v___x_1966_; 
v_snd_1964_ = lean_ctor_get(v_a_1959_, 1);
lean_inc(v_snd_1964_);
lean_dec(v_a_1959_);
if (v_isShared_1962_ == 0)
{
lean_ctor_set(v___x_1961_, 0, v_snd_1964_);
v___x_1966_ = v___x_1961_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v_snd_1964_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
return v___x_1966_;
}
}
else
{
lean_object* v_val_1968_; lean_object* v___x_1970_; 
lean_inc_ref(v_fst_1963_);
lean_dec(v_a_1959_);
v_val_1968_ = lean_ctor_get(v_fst_1963_, 0);
lean_inc(v_val_1968_);
lean_dec_ref_known(v_fst_1963_, 1);
if (v_isShared_1962_ == 0)
{
lean_ctor_set(v___x_1961_, 0, v_val_1968_);
v___x_1970_ = v___x_1961_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1971_; 
v_reuseFailAlloc_1971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1971_, 0, v_val_1968_);
v___x_1970_ = v_reuseFailAlloc_1971_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
return v___x_1970_;
}
}
}
}
else
{
lean_object* v_a_1973_; lean_object* v___x_1975_; uint8_t v_isShared_1976_; uint8_t v_isSharedCheck_1980_; 
v_a_1973_ = lean_ctor_get(v___x_1958_, 0);
v_isSharedCheck_1980_ = !lean_is_exclusive(v___x_1958_);
if (v_isSharedCheck_1980_ == 0)
{
v___x_1975_ = v___x_1958_;
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
else
{
lean_inc(v_a_1973_);
lean_dec(v___x_1958_);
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
}
}
else
{
lean_object* v_a_1982_; lean_object* v___x_1984_; uint8_t v_isShared_1985_; uint8_t v_isSharedCheck_1989_; 
v_a_1982_ = lean_ctor_get(v___x_1944_, 0);
v_isSharedCheck_1989_ = !lean_is_exclusive(v___x_1944_);
if (v_isSharedCheck_1989_ == 0)
{
v___x_1984_ = v___x_1944_;
v_isShared_1985_ = v_isSharedCheck_1989_;
goto v_resetjp_1983_;
}
else
{
lean_inc(v_a_1982_);
lean_dec(v___x_1944_);
v___x_1984_ = lean_box(0);
v_isShared_1985_ = v_isSharedCheck_1989_;
goto v_resetjp_1983_;
}
v_resetjp_1983_:
{
lean_object* v___x_1987_; 
if (v_isShared_1985_ == 0)
{
v___x_1987_ = v___x_1984_;
goto v_reusejp_1986_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v_a_1982_);
v___x_1987_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1986_;
}
v_reusejp_1986_:
{
return v___x_1987_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1___boxed(lean_object* v_t_1990_, lean_object* v_init_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_){
_start:
{
lean_object* v_res_1997_; 
v_res_1997_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(v_t_1990_, v_init_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_);
lean_dec(v___y_1995_);
lean_dec_ref(v___y_1994_);
lean_dec(v___y_1993_);
lean_dec_ref(v___y_1992_);
lean_dec_ref(v_t_1990_);
return v_res_1997_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0(void){
_start:
{
lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_1998_ = lean_obj_once(&l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3, &l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3_once, _init_l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__3);
v___x_1999_ = lean_unsigned_to_nat(1u);
v___x_2000_ = lean_mk_empty_array_with_capacity(v___x_1999_);
v___x_2001_ = lean_array_push(v___x_2000_, v___x_1998_);
return v___x_2001_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(lean_object* v_tree_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_){
_start:
{
lean_object* v___x_2008_; 
v___x_2008_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars(v_tree_2002_, v_a_2003_, v_a_2004_, v_a_2005_, v_a_2006_);
if (lean_obj_tag(v___x_2008_) == 0)
{
lean_object* v_lctx_2009_; lean_object* v_a_2010_; lean_object* v_decls_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; 
v_lctx_2009_ = lean_ctor_get(v_a_2003_, 2);
v_a_2010_ = lean_ctor_get(v___x_2008_, 0);
lean_inc(v_a_2010_);
lean_dec_ref_known(v___x_2008_, 1);
v_decls_2011_ = lean_ctor_get(v_lctx_2009_, 1);
v___x_2012_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___closed__0);
v___x_2013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2013_, 0, v_a_2010_);
lean_ctor_set(v___x_2013_, 1, v___x_2012_);
v___x_2014_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__1(v_decls_2011_, v___x_2013_, v_a_2003_, v_a_2004_, v_a_2005_, v_a_2006_);
return v___x_2014_;
}
else
{
lean_object* v_a_2015_; lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2022_; 
v_a_2015_ = lean_ctor_get(v___x_2008_, 0);
v_isSharedCheck_2022_ = !lean_is_exclusive(v___x_2008_);
if (v_isSharedCheck_2022_ == 0)
{
v___x_2017_ = v___x_2008_;
v_isShared_2018_ = v_isSharedCheck_2022_;
goto v_resetjp_2016_;
}
else
{
lean_inc(v_a_2015_);
lean_dec(v___x_2008_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2022_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v___x_2020_; 
if (v_isShared_2018_ == 0)
{
v___x_2020_ = v___x_2017_;
goto v_reusejp_2019_;
}
else
{
lean_object* v_reuseFailAlloc_2021_; 
v_reuseFailAlloc_2021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2021_, 0, v_a_2015_);
v___x_2020_ = v_reuseFailAlloc_2021_;
goto v_reusejp_2019_;
}
v_reusejp_2019_:
{
return v___x_2020_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex___boxed(lean_object* v_tree_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_){
_start:
{
lean_object* v_res_2029_; 
v_res_2029_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(v_tree_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_);
lean_dec(v_a_2027_);
lean_dec_ref(v_a_2026_);
lean_dec(v_a_2025_);
lean_dec_ref(v_a_2024_);
return v_res_2029_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(lean_object* v_index_2030_, lean_object* v_as_2031_, size_t v_sz_2032_, size_t v_i_2033_, lean_object* v_b_2034_){
_start:
{
lean_object* v_a_2036_; uint8_t v___x_2040_; 
v___x_2040_ = lean_usize_dec_lt(v_i_2033_, v_sz_2032_);
if (v___x_2040_ == 0)
{
return v_b_2034_;
}
else
{
lean_object* v_a_2041_; lean_object* v_snd_2042_; uint8_t v___x_2043_; 
v_a_2041_ = lean_array_uget_borrowed(v_as_2031_, v_i_2033_);
v_snd_2042_ = lean_ctor_get(v_a_2041_, 1);
v___x_2043_ = lean_unbox(v_snd_2042_);
if (v___x_2043_ == 0)
{
v_a_2036_ = v_b_2034_;
goto v___jp_2035_;
}
else
{
lean_object* v_fst_2044_; lean_object* v_nodes_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v_hyps_2048_; lean_object* v___x_2049_; 
v_fst_2044_ = lean_ctor_get(v_a_2041_, 0);
v_nodes_2045_ = lean_ctor_get(v_index_2030_, 1);
v___x_2046_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_2047_ = lean_array_get_borrowed(v___x_2046_, v_nodes_2045_, v_fst_2044_);
v_hyps_2048_ = lean_ctor_get(v___x_2047_, 0);
v___x_2049_ = l_Array_append___redArg(v_b_2034_, v_hyps_2048_);
v_a_2036_ = v___x_2049_;
goto v___jp_2035_;
}
}
v___jp_2035_:
{
size_t v___x_2037_; size_t v___x_2038_; 
v___x_2037_ = ((size_t)1ULL);
v___x_2038_ = lean_usize_add(v_i_2033_, v___x_2037_);
v_i_2033_ = v___x_2038_;
v_b_2034_ = v_a_2036_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3___boxed(lean_object* v_index_2050_, lean_object* v_as_2051_, lean_object* v_sz_2052_, lean_object* v_i_2053_, lean_object* v_b_2054_){
_start:
{
size_t v_sz_boxed_2055_; size_t v_i_boxed_2056_; lean_object* v_res_2057_; 
v_sz_boxed_2055_ = lean_unbox_usize(v_sz_2052_);
lean_dec(v_sz_2052_);
v_i_boxed_2056_ = lean_unbox_usize(v_i_2053_);
lean_dec(v_i_2053_);
v_res_2057_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(v_index_2050_, v_as_2051_, v_sz_boxed_2055_, v_i_boxed_2056_, v_b_2054_);
lean_dec_ref(v_as_2051_);
lean_dec_ref(v_index_2050_);
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(lean_object* v_index_2058_, lean_object* v_a_2059_, uint8_t v___y_2060_, lean_object* v_as_2061_, size_t v_sz_2062_, size_t v_i_2063_, lean_object* v_b_2064_){
_start:
{
lean_object* v_a_2066_; uint8_t v___x_2070_; 
v___x_2070_ = lean_usize_dec_lt(v_i_2063_, v_sz_2062_);
if (v___x_2070_ == 0)
{
return v_b_2064_;
}
else
{
lean_object* v_a_2071_; lean_object* v_fst_2072_; lean_object* v_snd_2073_; lean_object* v___x_2075_; uint8_t v_isShared_2076_; uint8_t v_isSharedCheck_2092_; 
v_a_2071_ = lean_array_uget(v_as_2061_, v_i_2063_);
v_fst_2072_ = lean_ctor_get(v_a_2071_, 0);
v_snd_2073_ = lean_ctor_get(v_a_2071_, 1);
v_isSharedCheck_2092_ = !lean_is_exclusive(v_a_2071_);
if (v_isSharedCheck_2092_ == 0)
{
v___x_2075_ = v_a_2071_;
v_isShared_2076_ = v_isSharedCheck_2092_;
goto v_resetjp_2074_;
}
else
{
lean_inc(v_snd_2073_);
lean_inc(v_fst_2072_);
lean_dec(v_a_2071_);
v___x_2075_ = lean_box(0);
v_isShared_2076_ = v_isSharedCheck_2092_;
goto v_resetjp_2074_;
}
v_resetjp_2074_:
{
lean_object* v_nodes_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v_children_2080_; lean_object* v___x_2081_; 
v_nodes_2077_ = lean_ctor_get(v_index_2058_, 1);
v___x_2078_ = l_Lean_Meta_Match_DiteTree_instInhabitedNode_default;
v___x_2079_ = lean_array_get_borrowed(v___x_2078_, v_nodes_2077_, v_fst_2072_);
lean_dec(v_fst_2072_);
v_children_2080_ = lean_ctor_get(v___x_2079_, 1);
v___x_2081_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_insert_spec__0___redArg(v_children_2080_, v_a_2059_);
if (lean_obj_tag(v___x_2081_) == 1)
{
lean_object* v_val_2082_; uint8_t v___y_2084_; uint8_t v___x_2090_; 
v_val_2082_ = lean_ctor_get(v___x_2081_, 0);
lean_inc(v_val_2082_);
lean_dec_ref_known(v___x_2081_, 1);
v___x_2090_ = lean_unbox(v_snd_2073_);
if (v___x_2090_ == 0)
{
lean_dec(v_snd_2073_);
v___y_2084_ = v___y_2060_;
goto v___jp_2083_;
}
else
{
uint8_t v___x_2091_; 
v___x_2091_ = lean_unbox(v_snd_2073_);
lean_dec(v_snd_2073_);
v___y_2084_ = v___x_2091_;
goto v___jp_2083_;
}
v___jp_2083_:
{
lean_object* v___x_2085_; lean_object* v___x_2087_; 
v___x_2085_ = lean_box(v___y_2084_);
if (v_isShared_2076_ == 0)
{
lean_ctor_set(v___x_2075_, 1, v___x_2085_);
lean_ctor_set(v___x_2075_, 0, v_val_2082_);
v___x_2087_ = v___x_2075_;
goto v_reusejp_2086_;
}
else
{
lean_object* v_reuseFailAlloc_2089_; 
v_reuseFailAlloc_2089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2089_, 0, v_val_2082_);
lean_ctor_set(v_reuseFailAlloc_2089_, 1, v___x_2085_);
v___x_2087_ = v_reuseFailAlloc_2089_;
goto v_reusejp_2086_;
}
v_reusejp_2086_:
{
lean_object* v___x_2088_; 
v___x_2088_ = lean_array_push(v_b_2064_, v___x_2087_);
v_a_2066_ = v___x_2088_;
goto v___jp_2065_;
}
}
}
else
{
lean_dec(v___x_2081_);
lean_del_object(v___x_2075_);
lean_dec(v_snd_2073_);
v_a_2066_ = v_b_2064_;
goto v___jp_2065_;
}
}
}
v___jp_2065_:
{
size_t v___x_2067_; size_t v___x_2068_; 
v___x_2067_ = ((size_t)1ULL);
v___x_2068_ = lean_usize_add(v_i_2063_, v___x_2067_);
v_i_2063_ = v___x_2068_;
v_b_2064_ = v_a_2066_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0___boxed(lean_object* v_index_2093_, lean_object* v_a_2094_, lean_object* v___y_2095_, lean_object* v_as_2096_, lean_object* v_sz_2097_, lean_object* v_i_2098_, lean_object* v_b_2099_){
_start:
{
uint8_t v___y_1822__boxed_2100_; size_t v_sz_boxed_2101_; size_t v_i_boxed_2102_; lean_object* v_res_2103_; 
v___y_1822__boxed_2100_ = lean_unbox(v___y_2095_);
v_sz_boxed_2101_ = lean_unbox_usize(v_sz_2097_);
lean_dec(v_sz_2097_);
v_i_boxed_2102_ = lean_unbox_usize(v_i_2098_);
lean_dec(v_i_2098_);
v_res_2103_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(v_index_2093_, v_a_2094_, v___y_1822__boxed_2100_, v_as_2096_, v_sz_boxed_2101_, v_i_boxed_2102_, v_b_2099_);
lean_dec_ref(v_as_2096_);
lean_dec_ref(v_a_2094_);
lean_dec_ref(v_index_2093_);
return v_res_2103_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(lean_object* v_index_2104_, lean_object* v_test_2105_, lean_object* v_as_2106_, size_t v_sz_2107_, size_t v_i_2108_, lean_object* v_b_2109_){
_start:
{
uint8_t v___x_2110_; 
v___x_2110_ = lean_usize_dec_lt(v_i_2108_, v_sz_2107_);
if (v___x_2110_ == 0)
{
return v_b_2109_;
}
else
{
lean_object* v_a_2111_; uint8_t v___y_2113_; lean_object* v_fst_2120_; lean_object* v_snd_2121_; lean_object* v_fst_2122_; lean_object* v_snd_2123_; uint8_t v___x_2124_; 
v_a_2111_ = lean_array_uget_borrowed(v_as_2106_, v_i_2108_);
v_fst_2120_ = lean_ctor_get(v_a_2111_, 0);
v_snd_2121_ = lean_ctor_get(v_a_2111_, 1);
v_fst_2122_ = lean_ctor_get(v_test_2105_, 0);
v_snd_2123_ = lean_ctor_get(v_test_2105_, 1);
v___x_2124_ = l_Lean_instBEqFVarId_beq(v_fst_2120_, v_fst_2122_);
if (v___x_2124_ == 0)
{
v___y_2113_ = v___x_2124_;
goto v___jp_2112_;
}
else
{
uint8_t v___x_2125_; 
v___x_2125_ = lean_expr_eqv(v_snd_2121_, v_snd_2123_);
v___y_2113_ = v___x_2125_;
goto v___jp_2112_;
}
v___jp_2112_:
{
size_t v_sz_2114_; size_t v___x_2115_; lean_object* v___x_2116_; size_t v___x_2117_; size_t v___x_2118_; 
v_sz_2114_ = lean_array_size(v_b_2109_);
v___x_2115_ = ((size_t)0ULL);
lean_inc_ref(v_b_2109_);
v___x_2116_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__0(v_index_2104_, v_a_2111_, v___y_2113_, v_b_2109_, v_sz_2114_, v___x_2115_, v_b_2109_);
lean_dec_ref(v_b_2109_);
v___x_2117_ = ((size_t)1ULL);
v___x_2118_ = lean_usize_add(v_i_2108_, v___x_2117_);
v_i_2108_ = v___x_2118_;
v_b_2109_ = v___x_2116_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2___boxed(lean_object* v_index_2126_, lean_object* v_test_2127_, lean_object* v_as_2128_, lean_object* v_sz_2129_, lean_object* v_i_2130_, lean_object* v_b_2131_){
_start:
{
size_t v_sz_boxed_2132_; size_t v_i_boxed_2133_; lean_object* v_res_2134_; 
v_sz_boxed_2132_ = lean_unbox_usize(v_sz_2129_);
lean_dec(v_sz_2129_);
v_i_boxed_2133_ = lean_unbox_usize(v_i_2130_);
lean_dec(v_i_2130_);
v_res_2134_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(v_index_2126_, v_test_2127_, v_as_2128_, v_sz_boxed_2132_, v_i_boxed_2133_, v_b_2131_);
lean_dec_ref(v_as_2128_);
lean_dec_ref(v_test_2127_);
lean_dec_ref(v_index_2126_);
return v_res_2134_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(lean_object* v_index_2135_, lean_object* v_as_2136_, size_t v_i_2137_, size_t v_stop_2138_, lean_object* v_b_2139_){
_start:
{
lean_object* v___y_2141_; uint8_t v___x_2145_; 
v___x_2145_ = lean_usize_dec_eq(v_i_2137_, v_stop_2138_);
if (v___x_2145_ == 0)
{
lean_object* v___x_2146_; lean_object* v_test_2147_; lean_object* v_varPos_2148_; lean_object* v_fst_2149_; uint8_t v___x_2150_; 
v___x_2146_ = lean_array_uget_borrowed(v_as_2136_, v_i_2137_);
v_test_2147_ = lean_ctor_get(v___x_2146_, 0);
v_varPos_2148_ = lean_ctor_get(v_index_2135_, 0);
v_fst_2149_ = lean_ctor_get(v_test_2147_, 0);
v___x_2150_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit_spec__0___redArg(v_varPos_2148_, v_fst_2149_);
if (v___x_2150_ == 0)
{
v___y_2141_ = v_b_2139_;
goto v___jp_2140_;
}
else
{
lean_object* v___x_2151_; 
lean_inc_ref(v_test_2147_);
v___x_2151_ = lean_array_push(v_b_2139_, v_test_2147_);
v___y_2141_ = v___x_2151_;
goto v___jp_2140_;
}
}
else
{
return v_b_2139_;
}
v___jp_2140_:
{
size_t v___x_2142_; size_t v___x_2143_; 
v___x_2142_ = ((size_t)1ULL);
v___x_2143_ = lean_usize_add(v_i_2137_, v___x_2142_);
v_i_2137_ = v___x_2143_;
v_b_2139_ = v___y_2141_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1___boxed(lean_object* v_index_2152_, lean_object* v_as_2153_, lean_object* v_i_2154_, lean_object* v_stop_2155_, lean_object* v_b_2156_){
_start:
{
size_t v_i_boxed_2157_; size_t v_stop_boxed_2158_; lean_object* v_res_2159_; 
v_i_boxed_2157_ = lean_unbox_usize(v_i_2154_);
lean_dec(v_i_2154_);
v_stop_boxed_2158_ = lean_unbox_usize(v_stop_2155_);
lean_dec(v_stop_2155_);
v_res_2159_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_2152_, v_as_2153_, v_i_boxed_2157_, v_stop_boxed_2158_, v_b_2156_);
lean_dec_ref(v_as_2153_);
lean_dec_ref(v_index_2152_);
return v_res_2159_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(lean_object* v_index_2160_, lean_object* v_as_2161_, lean_object* v_start_2162_, lean_object* v_stop_2163_){
_start:
{
lean_object* v___x_2164_; uint8_t v___x_2165_; 
v___x_2164_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectTests___closed__0));
v___x_2165_ = lean_nat_dec_lt(v_start_2162_, v_stop_2163_);
if (v___x_2165_ == 0)
{
return v___x_2164_;
}
else
{
lean_object* v___x_2166_; uint8_t v___x_2167_; 
v___x_2166_ = lean_array_get_size(v_as_2161_);
v___x_2167_ = lean_nat_dec_le(v_stop_2163_, v___x_2166_);
if (v___x_2167_ == 0)
{
uint8_t v___x_2168_; 
v___x_2168_ = lean_nat_dec_lt(v_start_2162_, v___x_2166_);
if (v___x_2168_ == 0)
{
return v___x_2164_;
}
else
{
size_t v___x_2169_; size_t v___x_2170_; lean_object* v___x_2171_; 
v___x_2169_ = lean_usize_of_nat(v_start_2162_);
v___x_2170_ = lean_usize_of_nat(v___x_2166_);
v___x_2171_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_2160_, v_as_2161_, v___x_2169_, v___x_2170_, v___x_2164_);
return v___x_2171_;
}
}
else
{
size_t v___x_2172_; size_t v___x_2173_; lean_object* v___x_2174_; 
v___x_2172_ = lean_usize_of_nat(v_start_2162_);
v___x_2173_ = lean_usize_of_nat(v_stop_2163_);
v___x_2174_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1_spec__1(v_index_2160_, v_as_2161_, v___x_2172_, v___x_2173_, v___x_2164_);
return v___x_2174_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1___boxed(lean_object* v_index_2175_, lean_object* v_as_2176_, lean_object* v_start_2177_, lean_object* v_stop_2178_){
_start:
{
lean_object* v_res_2179_; 
v_res_2179_ = l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(v_index_2175_, v_as_2176_, v_start_2177_, v_stop_2178_);
lean_dec(v_stop_2178_);
lean_dec(v_start_2177_);
lean_dec_ref(v_as_2176_);
lean_dec_ref(v_index_2175_);
return v_res_2179_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(lean_object* v_index_2188_, lean_object* v_kept_2189_, lean_object* v_test_2190_){
_start:
{
lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v_tests_2193_; lean_object* v_active_2194_; lean_object* v___x_2195_; size_t v_sz_2196_; size_t v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; size_t v_sz_2200_; lean_object* v___x_2201_; 
v___x_2191_ = lean_unsigned_to_nat(0u);
v___x_2192_ = lean_array_get_size(v_kept_2189_);
v_tests_2193_ = l_Array_filterMapM___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__1(v_index_2188_, v_kept_2189_, v___x_2191_, v___x_2192_);
v_active_2194_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___closed__1));
v___x_2195_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_sort(v_index_2188_, v_tests_2193_);
v_sz_2196_ = lean_array_size(v___x_2195_);
v___x_2197_ = ((size_t)0ULL);
v___x_2198_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__2(v_index_2188_, v_test_2190_, v___x_2195_, v_sz_2196_, v___x_2197_, v_active_2194_);
lean_dec_ref(v___x_2195_);
v___x_2199_ = ((lean_object*)(l_Lean_Meta_Match_DiteTree_instInhabitedNode_default___closed__0));
v_sz_2200_ = lean_array_size(v___x_2198_);
v___x_2201_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve_spec__3(v_index_2188_, v___x_2198_, v_sz_2200_, v___x_2197_, v___x_2199_);
lean_dec_ref(v___x_2198_);
return v___x_2201_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve___boxed(lean_object* v_index_2202_, lean_object* v_kept_2203_, lean_object* v_test_2204_){
_start:
{
lean_object* v_res_2205_; 
v_res_2205_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(v_index_2202_, v_kept_2203_, v_test_2204_);
lean_dec_ref(v_test_2204_);
lean_dec_ref(v_kept_2203_);
lean_dec_ref(v_index_2202_);
return v_res_2205_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(lean_object* v_mvarId_2206_, lean_object* v_x_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_){
_start:
{
lean_object* v___x_2213_; 
v___x_2213_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2206_, v_x_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
if (lean_obj_tag(v___x_2213_) == 0)
{
lean_object* v_a_2214_; lean_object* v___x_2216_; uint8_t v_isShared_2217_; uint8_t v_isSharedCheck_2221_; 
v_a_2214_ = lean_ctor_get(v___x_2213_, 0);
v_isSharedCheck_2221_ = !lean_is_exclusive(v___x_2213_);
if (v_isSharedCheck_2221_ == 0)
{
v___x_2216_ = v___x_2213_;
v_isShared_2217_ = v_isSharedCheck_2221_;
goto v_resetjp_2215_;
}
else
{
lean_inc(v_a_2214_);
lean_dec(v___x_2213_);
v___x_2216_ = lean_box(0);
v_isShared_2217_ = v_isSharedCheck_2221_;
goto v_resetjp_2215_;
}
v_resetjp_2215_:
{
lean_object* v___x_2219_; 
if (v_isShared_2217_ == 0)
{
v___x_2219_ = v___x_2216_;
goto v_reusejp_2218_;
}
else
{
lean_object* v_reuseFailAlloc_2220_; 
v_reuseFailAlloc_2220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2220_, 0, v_a_2214_);
v___x_2219_ = v_reuseFailAlloc_2220_;
goto v_reusejp_2218_;
}
v_reusejp_2218_:
{
return v___x_2219_;
}
}
}
else
{
lean_object* v_a_2222_; lean_object* v___x_2224_; uint8_t v_isShared_2225_; uint8_t v_isSharedCheck_2229_; 
v_a_2222_ = lean_ctor_get(v___x_2213_, 0);
v_isSharedCheck_2229_ = !lean_is_exclusive(v___x_2213_);
if (v_isSharedCheck_2229_ == 0)
{
v___x_2224_ = v___x_2213_;
v_isShared_2225_ = v_isSharedCheck_2229_;
goto v_resetjp_2223_;
}
else
{
lean_inc(v_a_2222_);
lean_dec(v___x_2213_);
v___x_2224_ = lean_box(0);
v_isShared_2225_ = v_isSharedCheck_2229_;
goto v_resetjp_2223_;
}
v_resetjp_2223_:
{
lean_object* v___x_2227_; 
if (v_isShared_2225_ == 0)
{
v___x_2227_ = v___x_2224_;
goto v_reusejp_2226_;
}
else
{
lean_object* v_reuseFailAlloc_2228_; 
v_reuseFailAlloc_2228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2228_, 0, v_a_2222_);
v___x_2227_ = v_reuseFailAlloc_2228_;
goto v_reusejp_2226_;
}
v_reusejp_2226_:
{
return v___x_2227_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg___boxed(lean_object* v_mvarId_2230_, lean_object* v_x_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_){
_start:
{
lean_object* v_res_2237_; 
v_res_2237_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2230_, v_x_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_);
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec(v___y_2233_);
lean_dec_ref(v___y_2232_);
return v_res_2237_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2(lean_object* v_00_u03b1_2238_, lean_object* v_mvarId_2239_, lean_object* v_x_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_){
_start:
{
lean_object* v___x_2246_; 
v___x_2246_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2239_, v_x_2240_, v___y_2241_, v___y_2242_, v___y_2243_, v___y_2244_);
return v___x_2246_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___boxed(lean_object* v_00_u03b1_2247_, lean_object* v_mvarId_2248_, lean_object* v_x_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
lean_object* v_res_2255_; 
v_res_2255_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2(v_00_u03b1_2247_, v_mvarId_2248_, v_x_2249_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_);
lean_dec(v___y_2253_);
lean_dec_ref(v___y_2252_);
lean_dec(v___y_2251_);
lean_dec_ref(v___y_2250_);
return v_res_2255_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_2256_, lean_object* v_x_2257_, lean_object* v_x_2258_, lean_object* v_x_2259_){
_start:
{
lean_object* v_ks_2260_; lean_object* v_vs_2261_; lean_object* v___x_2263_; uint8_t v_isShared_2264_; uint8_t v_isSharedCheck_2285_; 
v_ks_2260_ = lean_ctor_get(v_x_2256_, 0);
v_vs_2261_ = lean_ctor_get(v_x_2256_, 1);
v_isSharedCheck_2285_ = !lean_is_exclusive(v_x_2256_);
if (v_isSharedCheck_2285_ == 0)
{
v___x_2263_ = v_x_2256_;
v_isShared_2264_ = v_isSharedCheck_2285_;
goto v_resetjp_2262_;
}
else
{
lean_inc(v_vs_2261_);
lean_inc(v_ks_2260_);
lean_dec(v_x_2256_);
v___x_2263_ = lean_box(0);
v_isShared_2264_ = v_isSharedCheck_2285_;
goto v_resetjp_2262_;
}
v_resetjp_2262_:
{
lean_object* v___x_2265_; uint8_t v___x_2266_; 
v___x_2265_ = lean_array_get_size(v_ks_2260_);
v___x_2266_ = lean_nat_dec_lt(v_x_2257_, v___x_2265_);
if (v___x_2266_ == 0)
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2270_; 
lean_dec(v_x_2257_);
v___x_2267_ = lean_array_push(v_ks_2260_, v_x_2258_);
v___x_2268_ = lean_array_push(v_vs_2261_, v_x_2259_);
if (v_isShared_2264_ == 0)
{
lean_ctor_set(v___x_2263_, 1, v___x_2268_);
lean_ctor_set(v___x_2263_, 0, v___x_2267_);
v___x_2270_ = v___x_2263_;
goto v_reusejp_2269_;
}
else
{
lean_object* v_reuseFailAlloc_2271_; 
v_reuseFailAlloc_2271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2271_, 0, v___x_2267_);
lean_ctor_set(v_reuseFailAlloc_2271_, 1, v___x_2268_);
v___x_2270_ = v_reuseFailAlloc_2271_;
goto v_reusejp_2269_;
}
v_reusejp_2269_:
{
return v___x_2270_;
}
}
else
{
lean_object* v_k_x27_2272_; uint8_t v___x_2273_; 
v_k_x27_2272_ = lean_array_fget_borrowed(v_ks_2260_, v_x_2257_);
v___x_2273_ = l_Lean_instBEqMVarId_beq(v_x_2258_, v_k_x27_2272_);
if (v___x_2273_ == 0)
{
lean_object* v___x_2275_; 
if (v_isShared_2264_ == 0)
{
v___x_2275_ = v___x_2263_;
goto v_reusejp_2274_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v_ks_2260_);
lean_ctor_set(v_reuseFailAlloc_2279_, 1, v_vs_2261_);
v___x_2275_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2274_;
}
v_reusejp_2274_:
{
lean_object* v___x_2276_; lean_object* v___x_2277_; 
v___x_2276_ = lean_unsigned_to_nat(1u);
v___x_2277_ = lean_nat_add(v_x_2257_, v___x_2276_);
lean_dec(v_x_2257_);
v_x_2256_ = v___x_2275_;
v_x_2257_ = v___x_2277_;
goto _start;
}
}
else
{
lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2283_; 
v___x_2280_ = lean_array_fset(v_ks_2260_, v_x_2257_, v_x_2258_);
v___x_2281_ = lean_array_fset(v_vs_2261_, v_x_2257_, v_x_2259_);
lean_dec(v_x_2257_);
if (v_isShared_2264_ == 0)
{
lean_ctor_set(v___x_2263_, 1, v___x_2281_);
lean_ctor_set(v___x_2263_, 0, v___x_2280_);
v___x_2283_ = v___x_2263_;
goto v_reusejp_2282_;
}
else
{
lean_object* v_reuseFailAlloc_2284_; 
v_reuseFailAlloc_2284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2284_, 0, v___x_2280_);
lean_ctor_set(v_reuseFailAlloc_2284_, 1, v___x_2281_);
v___x_2283_ = v_reuseFailAlloc_2284_;
goto v_reusejp_2282_;
}
v_reusejp_2282_:
{
return v___x_2283_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(lean_object* v_n_2286_, lean_object* v_k_2287_, lean_object* v_v_2288_){
_start:
{
lean_object* v___x_2289_; lean_object* v___x_2290_; 
v___x_2289_ = lean_unsigned_to_nat(0u);
v___x_2290_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_n_2286_, v___x_2289_, v_k_2287_, v_v_2288_);
return v___x_2290_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2291_; 
v___x_2291_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(lean_object* v_x_2292_, size_t v_x_2293_, size_t v_x_2294_, lean_object* v_x_2295_, lean_object* v_x_2296_){
_start:
{
if (lean_obj_tag(v_x_2292_) == 0)
{
lean_object* v_es_2297_; size_t v___x_2298_; size_t v___x_2299_; lean_object* v_j_2300_; lean_object* v___x_2301_; uint8_t v___x_2302_; 
v_es_2297_ = lean_ctor_get(v_x_2292_, 0);
v___x_2298_ = ((size_t)31ULL);
v___x_2299_ = lean_usize_land(v_x_2293_, v___x_2298_);
v_j_2300_ = lean_usize_to_nat(v___x_2299_);
v___x_2301_ = lean_array_get_size(v_es_2297_);
v___x_2302_ = lean_nat_dec_lt(v_j_2300_, v___x_2301_);
if (v___x_2302_ == 0)
{
lean_dec(v_j_2300_);
lean_dec(v_x_2296_);
lean_dec(v_x_2295_);
return v_x_2292_;
}
else
{
lean_object* v___x_2304_; uint8_t v_isShared_2305_; uint8_t v_isSharedCheck_2341_; 
lean_inc_ref(v_es_2297_);
v_isSharedCheck_2341_ = !lean_is_exclusive(v_x_2292_);
if (v_isSharedCheck_2341_ == 0)
{
lean_object* v_unused_2342_; 
v_unused_2342_ = lean_ctor_get(v_x_2292_, 0);
lean_dec(v_unused_2342_);
v___x_2304_ = v_x_2292_;
v_isShared_2305_ = v_isSharedCheck_2341_;
goto v_resetjp_2303_;
}
else
{
lean_dec(v_x_2292_);
v___x_2304_ = lean_box(0);
v_isShared_2305_ = v_isSharedCheck_2341_;
goto v_resetjp_2303_;
}
v_resetjp_2303_:
{
lean_object* v_v_2306_; lean_object* v___x_2307_; lean_object* v_xs_x27_2308_; lean_object* v___y_2310_; 
v_v_2306_ = lean_array_fget(v_es_2297_, v_j_2300_);
v___x_2307_ = lean_box(0);
v_xs_x27_2308_ = lean_array_fset(v_es_2297_, v_j_2300_, v___x_2307_);
switch(lean_obj_tag(v_v_2306_))
{
case 0:
{
lean_object* v_key_2315_; lean_object* v_val_2316_; lean_object* v___x_2318_; uint8_t v_isShared_2319_; uint8_t v_isSharedCheck_2326_; 
v_key_2315_ = lean_ctor_get(v_v_2306_, 0);
v_val_2316_ = lean_ctor_get(v_v_2306_, 1);
v_isSharedCheck_2326_ = !lean_is_exclusive(v_v_2306_);
if (v_isSharedCheck_2326_ == 0)
{
v___x_2318_ = v_v_2306_;
v_isShared_2319_ = v_isSharedCheck_2326_;
goto v_resetjp_2317_;
}
else
{
lean_inc(v_val_2316_);
lean_inc(v_key_2315_);
lean_dec(v_v_2306_);
v___x_2318_ = lean_box(0);
v_isShared_2319_ = v_isSharedCheck_2326_;
goto v_resetjp_2317_;
}
v_resetjp_2317_:
{
uint8_t v___x_2320_; 
v___x_2320_ = l_Lean_instBEqMVarId_beq(v_x_2295_, v_key_2315_);
if (v___x_2320_ == 0)
{
lean_object* v___x_2321_; lean_object* v___x_2322_; 
lean_del_object(v___x_2318_);
v___x_2321_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2315_, v_val_2316_, v_x_2295_, v_x_2296_);
v___x_2322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2322_, 0, v___x_2321_);
v___y_2310_ = v___x_2322_;
goto v___jp_2309_;
}
else
{
lean_object* v___x_2324_; 
lean_dec(v_val_2316_);
lean_dec(v_key_2315_);
if (v_isShared_2319_ == 0)
{
lean_ctor_set(v___x_2318_, 1, v_x_2296_);
lean_ctor_set(v___x_2318_, 0, v_x_2295_);
v___x_2324_ = v___x_2318_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v_x_2295_);
lean_ctor_set(v_reuseFailAlloc_2325_, 1, v_x_2296_);
v___x_2324_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
v___y_2310_ = v___x_2324_;
goto v___jp_2309_;
}
}
}
}
case 1:
{
lean_object* v_node_2327_; lean_object* v___x_2329_; uint8_t v_isShared_2330_; uint8_t v_isSharedCheck_2339_; 
v_node_2327_ = lean_ctor_get(v_v_2306_, 0);
v_isSharedCheck_2339_ = !lean_is_exclusive(v_v_2306_);
if (v_isSharedCheck_2339_ == 0)
{
v___x_2329_ = v_v_2306_;
v_isShared_2330_ = v_isSharedCheck_2339_;
goto v_resetjp_2328_;
}
else
{
lean_inc(v_node_2327_);
lean_dec(v_v_2306_);
v___x_2329_ = lean_box(0);
v_isShared_2330_ = v_isSharedCheck_2339_;
goto v_resetjp_2328_;
}
v_resetjp_2328_:
{
size_t v___x_2331_; size_t v___x_2332_; size_t v___x_2333_; size_t v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2337_; 
v___x_2331_ = ((size_t)5ULL);
v___x_2332_ = lean_usize_shift_right(v_x_2293_, v___x_2331_);
v___x_2333_ = ((size_t)1ULL);
v___x_2334_ = lean_usize_add(v_x_2294_, v___x_2333_);
v___x_2335_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_node_2327_, v___x_2332_, v___x_2334_, v_x_2295_, v_x_2296_);
if (v_isShared_2330_ == 0)
{
lean_ctor_set(v___x_2329_, 0, v___x_2335_);
v___x_2337_ = v___x_2329_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2338_; 
v_reuseFailAlloc_2338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2338_, 0, v___x_2335_);
v___x_2337_ = v_reuseFailAlloc_2338_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
v___y_2310_ = v___x_2337_;
goto v___jp_2309_;
}
}
}
default: 
{
lean_object* v___x_2340_; 
v___x_2340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2340_, 0, v_x_2295_);
lean_ctor_set(v___x_2340_, 1, v_x_2296_);
v___y_2310_ = v___x_2340_;
goto v___jp_2309_;
}
}
v___jp_2309_:
{
lean_object* v___x_2311_; lean_object* v___x_2313_; 
v___x_2311_ = lean_array_fset(v_xs_x27_2308_, v_j_2300_, v___y_2310_);
lean_dec(v_j_2300_);
if (v_isShared_2305_ == 0)
{
lean_ctor_set(v___x_2304_, 0, v___x_2311_);
v___x_2313_ = v___x_2304_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v___x_2311_);
v___x_2313_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
return v___x_2313_;
}
}
}
}
}
else
{
lean_object* v_ks_2343_; lean_object* v_vs_2344_; lean_object* v___x_2346_; uint8_t v_isShared_2347_; uint8_t v_isSharedCheck_2362_; 
v_ks_2343_ = lean_ctor_get(v_x_2292_, 0);
v_vs_2344_ = lean_ctor_get(v_x_2292_, 1);
v_isSharedCheck_2362_ = !lean_is_exclusive(v_x_2292_);
if (v_isSharedCheck_2362_ == 0)
{
v___x_2346_ = v_x_2292_;
v_isShared_2347_ = v_isSharedCheck_2362_;
goto v_resetjp_2345_;
}
else
{
lean_inc(v_vs_2344_);
lean_inc(v_ks_2343_);
lean_dec(v_x_2292_);
v___x_2346_ = lean_box(0);
v_isShared_2347_ = v_isSharedCheck_2362_;
goto v_resetjp_2345_;
}
v_resetjp_2345_:
{
lean_object* v___x_2349_; 
if (v_isShared_2347_ == 0)
{
v___x_2349_ = v___x_2346_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2361_; 
v_reuseFailAlloc_2361_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2361_, 0, v_ks_2343_);
lean_ctor_set(v_reuseFailAlloc_2361_, 1, v_vs_2344_);
v___x_2349_ = v_reuseFailAlloc_2361_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
lean_object* v_newNode_2350_; size_t v___x_2351_; uint8_t v___x_2352_; 
v_newNode_2350_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(v___x_2349_, v_x_2295_, v_x_2296_);
v___x_2351_ = ((size_t)7ULL);
v___x_2352_ = lean_usize_dec_le(v___x_2351_, v_x_2294_);
if (v___x_2352_ == 0)
{
lean_object* v___x_2353_; lean_object* v___x_2354_; uint8_t v___x_2355_; 
v___x_2353_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2350_);
v___x_2354_ = lean_unsigned_to_nat(4u);
v___x_2355_ = lean_nat_dec_lt(v___x_2353_, v___x_2354_);
lean_dec(v___x_2353_);
if (v___x_2355_ == 0)
{
lean_object* v_ks_2356_; lean_object* v_vs_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; 
v_ks_2356_ = lean_ctor_get(v_newNode_2350_, 0);
lean_inc_ref(v_ks_2356_);
v_vs_2357_ = lean_ctor_get(v_newNode_2350_, 1);
lean_inc_ref(v_vs_2357_);
lean_dec_ref(v_newNode_2350_);
v___x_2358_ = lean_unsigned_to_nat(0u);
v___x_2359_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_2360_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_x_2294_, v_ks_2356_, v_vs_2357_, v___x_2358_, v___x_2359_);
lean_dec_ref(v_vs_2357_);
lean_dec_ref(v_ks_2356_);
return v___x_2360_;
}
else
{
return v_newNode_2350_;
}
}
else
{
return v_newNode_2350_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(size_t v_depth_2363_, lean_object* v_keys_2364_, lean_object* v_vals_2365_, lean_object* v_i_2366_, lean_object* v_entries_2367_){
_start:
{
lean_object* v___x_2368_; uint8_t v___x_2369_; 
v___x_2368_ = lean_array_get_size(v_keys_2364_);
v___x_2369_ = lean_nat_dec_lt(v_i_2366_, v___x_2368_);
if (v___x_2369_ == 0)
{
lean_dec(v_i_2366_);
return v_entries_2367_;
}
else
{
lean_object* v_k_2370_; lean_object* v_v_2371_; uint64_t v___x_2372_; size_t v_h_2373_; size_t v___x_2374_; lean_object* v___x_2375_; size_t v___x_2376_; size_t v___x_2377_; size_t v___x_2378_; size_t v_h_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; 
v_k_2370_ = lean_array_fget_borrowed(v_keys_2364_, v_i_2366_);
v_v_2371_ = lean_array_fget_borrowed(v_vals_2365_, v_i_2366_);
v___x_2372_ = l_Lean_instHashableMVarId_hash(v_k_2370_);
v_h_2373_ = lean_uint64_to_usize(v___x_2372_);
v___x_2374_ = ((size_t)5ULL);
v___x_2375_ = lean_unsigned_to_nat(1u);
v___x_2376_ = ((size_t)1ULL);
v___x_2377_ = lean_usize_sub(v_depth_2363_, v___x_2376_);
v___x_2378_ = lean_usize_mul(v___x_2374_, v___x_2377_);
v_h_2379_ = lean_usize_shift_right(v_h_2373_, v___x_2378_);
v___x_2380_ = lean_nat_add(v_i_2366_, v___x_2375_);
lean_dec(v_i_2366_);
lean_inc(v_v_2371_);
lean_inc(v_k_2370_);
v___x_2381_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_entries_2367_, v_h_2379_, v_depth_2363_, v_k_2370_, v_v_2371_);
v_i_2366_ = v___x_2380_;
v_entries_2367_ = v___x_2381_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_depth_2383_, lean_object* v_keys_2384_, lean_object* v_vals_2385_, lean_object* v_i_2386_, lean_object* v_entries_2387_){
_start:
{
size_t v_depth_boxed_2388_; lean_object* v_res_2389_; 
v_depth_boxed_2388_ = lean_unbox_usize(v_depth_2383_);
lean_dec(v_depth_2383_);
v_res_2389_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_boxed_2388_, v_keys_2384_, v_vals_2385_, v_i_2386_, v_entries_2387_);
lean_dec_ref(v_vals_2385_);
lean_dec_ref(v_keys_2384_);
return v_res_2389_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_2390_, lean_object* v_x_2391_, lean_object* v_x_2392_, lean_object* v_x_2393_, lean_object* v_x_2394_){
_start:
{
size_t v_x_2776__boxed_2395_; size_t v_x_2777__boxed_2396_; lean_object* v_res_2397_; 
v_x_2776__boxed_2395_ = lean_unbox_usize(v_x_2391_);
lean_dec(v_x_2391_);
v_x_2777__boxed_2396_ = lean_unbox_usize(v_x_2392_);
lean_dec(v_x_2392_);
v_res_2397_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2390_, v_x_2776__boxed_2395_, v_x_2777__boxed_2396_, v_x_2393_, v_x_2394_);
return v_res_2397_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(lean_object* v_x_2398_, lean_object* v_x_2399_, lean_object* v_x_2400_){
_start:
{
uint64_t v___x_2401_; size_t v___x_2402_; size_t v___x_2403_; lean_object* v___x_2404_; 
v___x_2401_ = l_Lean_instHashableMVarId_hash(v_x_2399_);
v___x_2402_ = lean_uint64_to_usize(v___x_2401_);
v___x_2403_ = ((size_t)1ULL);
v___x_2404_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2398_, v___x_2402_, v___x_2403_, v_x_2399_, v_x_2400_);
return v___x_2404_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(lean_object* v_mvarId_2405_, lean_object* v_val_2406_, lean_object* v___y_2407_){
_start:
{
lean_object* v___x_2409_; lean_object* v_mctx_2410_; lean_object* v_cache_2411_; lean_object* v_zetaDeltaFVarIds_2412_; lean_object* v_postponed_2413_; lean_object* v_diag_2414_; lean_object* v___x_2416_; uint8_t v_isShared_2417_; uint8_t v_isSharedCheck_2443_; 
v___x_2409_ = lean_st_ref_take(v___y_2407_);
v_mctx_2410_ = lean_ctor_get(v___x_2409_, 0);
v_cache_2411_ = lean_ctor_get(v___x_2409_, 1);
v_zetaDeltaFVarIds_2412_ = lean_ctor_get(v___x_2409_, 2);
v_postponed_2413_ = lean_ctor_get(v___x_2409_, 3);
v_diag_2414_ = lean_ctor_get(v___x_2409_, 4);
v_isSharedCheck_2443_ = !lean_is_exclusive(v___x_2409_);
if (v_isSharedCheck_2443_ == 0)
{
v___x_2416_ = v___x_2409_;
v_isShared_2417_ = v_isSharedCheck_2443_;
goto v_resetjp_2415_;
}
else
{
lean_inc(v_diag_2414_);
lean_inc(v_postponed_2413_);
lean_inc(v_zetaDeltaFVarIds_2412_);
lean_inc(v_cache_2411_);
lean_inc(v_mctx_2410_);
lean_dec(v___x_2409_);
v___x_2416_ = lean_box(0);
v_isShared_2417_ = v_isSharedCheck_2443_;
goto v_resetjp_2415_;
}
v_resetjp_2415_:
{
lean_object* v_depth_2418_; lean_object* v_levelAssignDepth_2419_; lean_object* v_lmvarCounter_2420_; lean_object* v_mvarCounter_2421_; lean_object* v_lDecls_2422_; lean_object* v_decls_2423_; lean_object* v_userNames_2424_; lean_object* v_lAssignment_2425_; lean_object* v_eAssignment_2426_; lean_object* v_dAssignment_2427_; lean_object* v_instanceTypedMVars_2428_; lean_object* v___x_2430_; uint8_t v_isShared_2431_; uint8_t v_isSharedCheck_2442_; 
v_depth_2418_ = lean_ctor_get(v_mctx_2410_, 0);
v_levelAssignDepth_2419_ = lean_ctor_get(v_mctx_2410_, 1);
v_lmvarCounter_2420_ = lean_ctor_get(v_mctx_2410_, 2);
v_mvarCounter_2421_ = lean_ctor_get(v_mctx_2410_, 3);
v_lDecls_2422_ = lean_ctor_get(v_mctx_2410_, 4);
v_decls_2423_ = lean_ctor_get(v_mctx_2410_, 5);
v_userNames_2424_ = lean_ctor_get(v_mctx_2410_, 6);
v_lAssignment_2425_ = lean_ctor_get(v_mctx_2410_, 7);
v_eAssignment_2426_ = lean_ctor_get(v_mctx_2410_, 8);
v_dAssignment_2427_ = lean_ctor_get(v_mctx_2410_, 9);
v_instanceTypedMVars_2428_ = lean_ctor_get(v_mctx_2410_, 10);
v_isSharedCheck_2442_ = !lean_is_exclusive(v_mctx_2410_);
if (v_isSharedCheck_2442_ == 0)
{
v___x_2430_ = v_mctx_2410_;
v_isShared_2431_ = v_isSharedCheck_2442_;
goto v_resetjp_2429_;
}
else
{
lean_inc(v_instanceTypedMVars_2428_);
lean_inc(v_dAssignment_2427_);
lean_inc(v_eAssignment_2426_);
lean_inc(v_lAssignment_2425_);
lean_inc(v_userNames_2424_);
lean_inc(v_decls_2423_);
lean_inc(v_lDecls_2422_);
lean_inc(v_mvarCounter_2421_);
lean_inc(v_lmvarCounter_2420_);
lean_inc(v_levelAssignDepth_2419_);
lean_inc(v_depth_2418_);
lean_dec(v_mctx_2410_);
v___x_2430_ = lean_box(0);
v_isShared_2431_ = v_isSharedCheck_2442_;
goto v_resetjp_2429_;
}
v_resetjp_2429_:
{
lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2435_; 
v___x_2432_ = lean_box(0);
v___x_2433_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(v_eAssignment_2426_, v_mvarId_2405_, v_val_2406_);
if (v_isShared_2431_ == 0)
{
lean_ctor_set(v___x_2430_, 8, v___x_2433_);
v___x_2435_ = v___x_2430_;
goto v_reusejp_2434_;
}
else
{
lean_object* v_reuseFailAlloc_2441_; 
v_reuseFailAlloc_2441_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2441_, 0, v_depth_2418_);
lean_ctor_set(v_reuseFailAlloc_2441_, 1, v_levelAssignDepth_2419_);
lean_ctor_set(v_reuseFailAlloc_2441_, 2, v_lmvarCounter_2420_);
lean_ctor_set(v_reuseFailAlloc_2441_, 3, v_mvarCounter_2421_);
lean_ctor_set(v_reuseFailAlloc_2441_, 4, v_lDecls_2422_);
lean_ctor_set(v_reuseFailAlloc_2441_, 5, v_decls_2423_);
lean_ctor_set(v_reuseFailAlloc_2441_, 6, v_userNames_2424_);
lean_ctor_set(v_reuseFailAlloc_2441_, 7, v_lAssignment_2425_);
lean_ctor_set(v_reuseFailAlloc_2441_, 8, v___x_2433_);
lean_ctor_set(v_reuseFailAlloc_2441_, 9, v_dAssignment_2427_);
lean_ctor_set(v_reuseFailAlloc_2441_, 10, v_instanceTypedMVars_2428_);
v___x_2435_ = v_reuseFailAlloc_2441_;
goto v_reusejp_2434_;
}
v_reusejp_2434_:
{
lean_object* v___x_2437_; 
if (v_isShared_2417_ == 0)
{
lean_ctor_set(v___x_2416_, 0, v___x_2435_);
v___x_2437_ = v___x_2416_;
goto v_reusejp_2436_;
}
else
{
lean_object* v_reuseFailAlloc_2440_; 
v_reuseFailAlloc_2440_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2440_, 0, v___x_2435_);
lean_ctor_set(v_reuseFailAlloc_2440_, 1, v_cache_2411_);
lean_ctor_set(v_reuseFailAlloc_2440_, 2, v_zetaDeltaFVarIds_2412_);
lean_ctor_set(v_reuseFailAlloc_2440_, 3, v_postponed_2413_);
lean_ctor_set(v_reuseFailAlloc_2440_, 4, v_diag_2414_);
v___x_2437_ = v_reuseFailAlloc_2440_;
goto v_reusejp_2436_;
}
v_reusejp_2436_:
{
lean_object* v___x_2438_; lean_object* v___x_2439_; 
v___x_2438_ = lean_st_ref_put(v___y_2407_, v___x_2437_);
v___x_2439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2439_, 0, v___x_2432_);
return v___x_2439_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg___boxed(lean_object* v_mvarId_2444_, lean_object* v_val_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_){
_start:
{
lean_object* v_res_2448_; 
v_res_2448_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2444_, v_val_2445_, v___y_2446_);
lean_dec(v___y_2446_);
return v_res_2448_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(lean_object* v_as_2452_, size_t v_sz_2453_, size_t v_i_2454_, lean_object* v_b_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_){
_start:
{
lean_object* v_a_2462_; uint8_t v___x_2466_; 
v___x_2466_ = lean_usize_dec_lt(v_i_2454_, v_sz_2453_);
if (v___x_2466_ == 0)
{
lean_object* v___x_2467_; 
v___x_2467_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2467_, 0, v_b_2455_);
return v___x_2467_;
}
else
{
lean_object* v_a_2468_; lean_object* v_test_2469_; lean_object* v_v_2470_; lean_object* v_h_2471_; lean_object* v_fst_2472_; lean_object* v_fst_2473_; lean_object* v_snd_2474_; lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2515_; 
v_a_2468_ = lean_array_uget_borrowed(v_as_2452_, v_i_2454_);
v_test_2469_ = lean_ctor_get(v_a_2468_, 0);
v_v_2470_ = lean_ctor_get(v_a_2468_, 1);
v_h_2471_ = lean_ctor_get(v_a_2468_, 2);
v_fst_2472_ = lean_ctor_get(v_test_2469_, 0);
v_fst_2473_ = lean_ctor_get(v_b_2455_, 0);
v_snd_2474_ = lean_ctor_get(v_b_2455_, 1);
v_isSharedCheck_2515_ = !lean_is_exclusive(v_b_2455_);
if (v_isSharedCheck_2515_ == 0)
{
v___x_2476_ = v_b_2455_;
v_isShared_2477_ = v_isSharedCheck_2515_;
goto v_resetjp_2475_;
}
else
{
lean_inc(v_snd_2474_);
lean_inc(v_fst_2473_);
lean_dec(v_b_2455_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2515_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
uint8_t v___x_2478_; 
lean_inc(v_fst_2472_);
v___x_2478_ = l_Lean_Expr_containsFVar(v_snd_2474_, v_fst_2472_);
if (v___x_2478_ == 0)
{
lean_object* v___x_2480_; 
if (v_isShared_2477_ == 0)
{
v___x_2480_ = v___x_2476_;
goto v_reusejp_2479_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v_fst_2473_);
lean_ctor_set(v_reuseFailAlloc_2481_, 1, v_snd_2474_);
v___x_2480_ = v_reuseFailAlloc_2481_;
goto v_reusejp_2479_;
}
v_reusejp_2479_:
{
v_a_2462_ = v___x_2480_;
goto v___jp_2461_;
}
}
else
{
lean_object* v___x_2482_; 
lean_inc(v_fst_2472_);
v___x_2482_ = l_Lean_FVarId_getType___redArg(v_fst_2472_, v___y_2456_, v___y_2458_, v___y_2459_);
if (lean_obj_tag(v___x_2482_) == 0)
{
lean_object* v_a_2483_; lean_object* v___x_2484_; uint8_t v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; 
v_a_2483_ = lean_ctor_get(v___x_2482_, 0);
lean_inc(v_a_2483_);
lean_dec_ref_known(v___x_2482_, 1);
v___x_2484_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1));
v___x_2485_ = 0;
lean_inc(v_fst_2472_);
v___x_2486_ = l_Lean_mkFVar(v_fst_2472_);
v___x_2487_ = lean_unsigned_to_nat(1u);
v___x_2488_ = lean_mk_empty_array_with_capacity(v___x_2487_);
lean_inc_ref(v___x_2486_);
v___x_2489_ = lean_array_push(v___x_2488_, v___x_2486_);
v___x_2490_ = lean_expr_abstract(v_snd_2474_, v___x_2489_);
lean_dec_ref(v___x_2489_);
v___x_2491_ = l_Lean_mkLambda(v___x_2484_, v___x_2485_, v_a_2483_, v___x_2490_);
lean_inc(v_h_2471_);
v___x_2492_ = l_Lean_mkFVar(v_h_2471_);
v___x_2493_ = l_Lean_Meta_mkEqNDRec(v___x_2491_, v_fst_2473_, v___x_2492_, v___y_2456_, v___y_2457_, v___y_2458_, v___y_2459_);
if (lean_obj_tag(v___x_2493_) == 0)
{
lean_object* v_a_2494_; lean_object* v___x_2495_; lean_object* v___x_2497_; 
v_a_2494_ = lean_ctor_get(v___x_2493_, 0);
lean_inc(v_a_2494_);
lean_dec_ref_known(v___x_2493_, 1);
v___x_2495_ = l_Lean_Expr_replaceFVar(v_snd_2474_, v___x_2486_, v_v_2470_);
lean_dec(v_snd_2474_);
if (v_isShared_2477_ == 0)
{
lean_ctor_set(v___x_2476_, 1, v___x_2495_);
lean_ctor_set(v___x_2476_, 0, v_a_2494_);
v___x_2497_ = v___x_2476_;
goto v_reusejp_2496_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v_a_2494_);
lean_ctor_set(v_reuseFailAlloc_2498_, 1, v___x_2495_);
v___x_2497_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2496_;
}
v_reusejp_2496_:
{
v_a_2462_ = v___x_2497_;
goto v___jp_2461_;
}
}
else
{
lean_object* v_a_2499_; lean_object* v___x_2501_; uint8_t v_isShared_2502_; uint8_t v_isSharedCheck_2506_; 
lean_dec_ref(v___x_2486_);
lean_del_object(v___x_2476_);
lean_dec(v_snd_2474_);
v_a_2499_ = lean_ctor_get(v___x_2493_, 0);
v_isSharedCheck_2506_ = !lean_is_exclusive(v___x_2493_);
if (v_isSharedCheck_2506_ == 0)
{
v___x_2501_ = v___x_2493_;
v_isShared_2502_ = v_isSharedCheck_2506_;
goto v_resetjp_2500_;
}
else
{
lean_inc(v_a_2499_);
lean_dec(v___x_2493_);
v___x_2501_ = lean_box(0);
v_isShared_2502_ = v_isSharedCheck_2506_;
goto v_resetjp_2500_;
}
v_resetjp_2500_:
{
lean_object* v___x_2504_; 
if (v_isShared_2502_ == 0)
{
v___x_2504_ = v___x_2501_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v_a_2499_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
return v___x_2504_;
}
}
}
}
else
{
lean_object* v_a_2507_; lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2514_; 
lean_del_object(v___x_2476_);
lean_dec(v_snd_2474_);
lean_dec(v_fst_2473_);
v_a_2507_ = lean_ctor_get(v___x_2482_, 0);
v_isSharedCheck_2514_ = !lean_is_exclusive(v___x_2482_);
if (v_isSharedCheck_2514_ == 0)
{
v___x_2509_ = v___x_2482_;
v_isShared_2510_ = v_isSharedCheck_2514_;
goto v_resetjp_2508_;
}
else
{
lean_inc(v_a_2507_);
lean_dec(v___x_2482_);
v___x_2509_ = lean_box(0);
v_isShared_2510_ = v_isSharedCheck_2514_;
goto v_resetjp_2508_;
}
v_resetjp_2508_:
{
lean_object* v___x_2512_; 
if (v_isShared_2510_ == 0)
{
v___x_2512_ = v___x_2509_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v_a_2507_);
v___x_2512_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
return v___x_2512_;
}
}
}
}
}
}
v___jp_2461_:
{
size_t v___x_2463_; size_t v___x_2464_; 
v___x_2463_ = ((size_t)1ULL);
v___x_2464_ = lean_usize_add(v_i_2454_, v___x_2463_);
v_i_2454_ = v___x_2464_;
v_b_2455_ = v_a_2462_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___boxed(lean_object* v_as_2516_, lean_object* v_sz_2517_, lean_object* v_i_2518_, lean_object* v_b_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_){
_start:
{
size_t v_sz_boxed_2525_; size_t v_i_boxed_2526_; lean_object* v_res_2527_; 
v_sz_boxed_2525_ = lean_unbox_usize(v_sz_2517_);
lean_dec(v_sz_2517_);
v_i_boxed_2526_ = lean_unbox_usize(v_i_2518_);
lean_dec(v_i_2518_);
v_res_2527_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(v_as_2516_, v_sz_boxed_2525_, v_i_boxed_2526_, v_b_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_);
lean_dec(v___y_2523_);
lean_dec_ref(v___y_2522_);
lean_dec(v___y_2521_);
lean_dec_ref(v___y_2520_);
lean_dec_ref(v_as_2516_);
return v_res_2527_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0(lean_object* v_hyp_2528_, lean_object* v_proof_2529_, lean_object* v_kept_2530_, lean_object* v_mvarId_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_){
_start:
{
lean_object* v___x_2537_; 
v___x_2537_ = l_Lean_FVarId_getType___redArg(v_hyp_2528_, v___y_2532_, v___y_2534_, v___y_2535_);
if (lean_obj_tag(v___x_2537_) == 0)
{
lean_object* v_a_2538_; lean_object* v___x_2539_; lean_object* v_a_2540_; lean_object* v___x_2541_; size_t v_sz_2542_; size_t v___x_2543_; lean_object* v___x_2544_; 
v_a_2538_ = lean_ctor_get(v___x_2537_, 0);
lean_inc(v_a_2538_);
lean_dec_ref_known(v___x_2537_, 1);
v___x_2539_ = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex_spec__0___redArg(v_a_2538_, v___y_2533_);
v_a_2540_ = lean_ctor_get(v___x_2539_, 0);
lean_inc(v_a_2540_);
lean_dec_ref(v___x_2539_);
v___x_2541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2541_, 0, v_proof_2529_);
lean_ctor_set(v___x_2541_, 1, v_a_2540_);
v_sz_2542_ = lean_array_size(v_kept_2530_);
v___x_2543_ = ((size_t)0ULL);
v___x_2544_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0(v_kept_2530_, v_sz_2542_, v___x_2543_, v___x_2541_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
if (lean_obj_tag(v___x_2544_) == 0)
{
lean_object* v_a_2545_; lean_object* v_fst_2546_; lean_object* v_snd_2547_; lean_object* v___x_2548_; 
v_a_2545_ = lean_ctor_get(v___x_2544_, 0);
lean_inc(v_a_2545_);
lean_dec_ref_known(v___x_2544_, 1);
v_fst_2546_ = lean_ctor_get(v_a_2545_, 0);
lean_inc(v_fst_2546_);
v_snd_2547_ = lean_ctor_get(v_a_2545_, 1);
lean_inc(v_snd_2547_);
lean_dec(v_a_2545_);
v___x_2548_ = l_Lean_Meta_mkGenDiseqFalseProof_x3f(v_fst_2546_, v_snd_2547_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
if (lean_obj_tag(v___x_2548_) == 0)
{
lean_object* v_a_2549_; lean_object* v___x_2551_; uint8_t v_isShared_2552_; uint8_t v_isSharedCheck_2590_; 
v_a_2549_ = lean_ctor_get(v___x_2548_, 0);
v_isSharedCheck_2590_ = !lean_is_exclusive(v___x_2548_);
if (v_isSharedCheck_2590_ == 0)
{
v___x_2551_ = v___x_2548_;
v_isShared_2552_ = v_isSharedCheck_2590_;
goto v_resetjp_2550_;
}
else
{
lean_inc(v_a_2549_);
lean_dec(v___x_2548_);
v___x_2551_ = lean_box(0);
v_isShared_2552_ = v_isSharedCheck_2590_;
goto v_resetjp_2550_;
}
v_resetjp_2550_:
{
if (lean_obj_tag(v_a_2549_) == 1)
{
lean_object* v_val_2553_; lean_object* v___x_2554_; 
lean_del_object(v___x_2551_);
v_val_2553_ = lean_ctor_get(v_a_2549_, 0);
lean_inc(v_val_2553_);
lean_dec_ref_known(v_a_2549_, 1);
lean_inc(v_mvarId_2531_);
v___x_2554_ = l_Lean_MVarId_getType(v_mvarId_2531_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
if (lean_obj_tag(v___x_2554_) == 0)
{
lean_object* v_a_2555_; lean_object* v___x_2556_; 
v_a_2555_ = lean_ctor_get(v___x_2554_, 0);
lean_inc(v_a_2555_);
lean_dec_ref_known(v___x_2554_, 1);
v___x_2556_ = l_Lean_Meta_mkFalseElim(v_a_2555_, v_val_2553_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
if (lean_obj_tag(v___x_2556_) == 0)
{
lean_object* v_a_2557_; lean_object* v___x_2558_; lean_object* v___x_2560_; uint8_t v_isShared_2561_; uint8_t v_isSharedCheck_2567_; 
v_a_2557_ = lean_ctor_get(v___x_2556_, 0);
lean_inc(v_a_2557_);
lean_dec_ref_known(v___x_2556_, 1);
v___x_2558_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2531_, v_a_2557_, v___y_2533_);
v_isSharedCheck_2567_ = !lean_is_exclusive(v___x_2558_);
if (v_isSharedCheck_2567_ == 0)
{
lean_object* v_unused_2568_; 
v_unused_2568_ = lean_ctor_get(v___x_2558_, 0);
lean_dec(v_unused_2568_);
v___x_2560_ = v___x_2558_;
v_isShared_2561_ = v_isSharedCheck_2567_;
goto v_resetjp_2559_;
}
else
{
lean_dec(v___x_2558_);
v___x_2560_ = lean_box(0);
v_isShared_2561_ = v_isSharedCheck_2567_;
goto v_resetjp_2559_;
}
v_resetjp_2559_:
{
uint8_t v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2565_; 
v___x_2562_ = 1;
v___x_2563_ = lean_box(v___x_2562_);
if (v_isShared_2561_ == 0)
{
lean_ctor_set(v___x_2560_, 0, v___x_2563_);
v___x_2565_ = v___x_2560_;
goto v_reusejp_2564_;
}
else
{
lean_object* v_reuseFailAlloc_2566_; 
v_reuseFailAlloc_2566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2566_, 0, v___x_2563_);
v___x_2565_ = v_reuseFailAlloc_2566_;
goto v_reusejp_2564_;
}
v_reusejp_2564_:
{
return v___x_2565_;
}
}
}
else
{
lean_object* v_a_2569_; lean_object* v___x_2571_; uint8_t v_isShared_2572_; uint8_t v_isSharedCheck_2576_; 
lean_dec(v_mvarId_2531_);
v_a_2569_ = lean_ctor_get(v___x_2556_, 0);
v_isSharedCheck_2576_ = !lean_is_exclusive(v___x_2556_);
if (v_isSharedCheck_2576_ == 0)
{
v___x_2571_ = v___x_2556_;
v_isShared_2572_ = v_isSharedCheck_2576_;
goto v_resetjp_2570_;
}
else
{
lean_inc(v_a_2569_);
lean_dec(v___x_2556_);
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
lean_dec(v_val_2553_);
lean_dec(v_mvarId_2531_);
v_a_2577_ = lean_ctor_get(v___x_2554_, 0);
v_isSharedCheck_2584_ = !lean_is_exclusive(v___x_2554_);
if (v_isSharedCheck_2584_ == 0)
{
v___x_2579_ = v___x_2554_;
v_isShared_2580_ = v_isSharedCheck_2584_;
goto v_resetjp_2578_;
}
else
{
lean_inc(v_a_2577_);
lean_dec(v___x_2554_);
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
uint8_t v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2588_; 
lean_dec(v_a_2549_);
lean_dec(v_mvarId_2531_);
v___x_2585_ = 0;
v___x_2586_ = lean_box(v___x_2585_);
if (v_isShared_2552_ == 0)
{
lean_ctor_set(v___x_2551_, 0, v___x_2586_);
v___x_2588_ = v___x_2551_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2589_; 
v_reuseFailAlloc_2589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2589_, 0, v___x_2586_);
v___x_2588_ = v_reuseFailAlloc_2589_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
return v___x_2588_;
}
}
}
}
else
{
lean_object* v_a_2591_; lean_object* v___x_2593_; uint8_t v_isShared_2594_; uint8_t v_isSharedCheck_2598_; 
lean_dec(v_mvarId_2531_);
v_a_2591_ = lean_ctor_get(v___x_2548_, 0);
v_isSharedCheck_2598_ = !lean_is_exclusive(v___x_2548_);
if (v_isSharedCheck_2598_ == 0)
{
v___x_2593_ = v___x_2548_;
v_isShared_2594_ = v_isSharedCheck_2598_;
goto v_resetjp_2592_;
}
else
{
lean_inc(v_a_2591_);
lean_dec(v___x_2548_);
v___x_2593_ = lean_box(0);
v_isShared_2594_ = v_isSharedCheck_2598_;
goto v_resetjp_2592_;
}
v_resetjp_2592_:
{
lean_object* v___x_2596_; 
if (v_isShared_2594_ == 0)
{
v___x_2596_ = v___x_2593_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2597_; 
v_reuseFailAlloc_2597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2597_, 0, v_a_2591_);
v___x_2596_ = v_reuseFailAlloc_2597_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
return v___x_2596_;
}
}
}
}
else
{
lean_object* v_a_2599_; lean_object* v___x_2601_; uint8_t v_isShared_2602_; uint8_t v_isSharedCheck_2606_; 
lean_dec(v_mvarId_2531_);
v_a_2599_ = lean_ctor_get(v___x_2544_, 0);
v_isSharedCheck_2606_ = !lean_is_exclusive(v___x_2544_);
if (v_isSharedCheck_2606_ == 0)
{
v___x_2601_ = v___x_2544_;
v_isShared_2602_ = v_isSharedCheck_2606_;
goto v_resetjp_2600_;
}
else
{
lean_inc(v_a_2599_);
lean_dec(v___x_2544_);
v___x_2601_ = lean_box(0);
v_isShared_2602_ = v_isSharedCheck_2606_;
goto v_resetjp_2600_;
}
v_resetjp_2600_:
{
lean_object* v___x_2604_; 
if (v_isShared_2602_ == 0)
{
v___x_2604_ = v___x_2601_;
goto v_reusejp_2603_;
}
else
{
lean_object* v_reuseFailAlloc_2605_; 
v_reuseFailAlloc_2605_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2605_, 0, v_a_2599_);
v___x_2604_ = v_reuseFailAlloc_2605_;
goto v_reusejp_2603_;
}
v_reusejp_2603_:
{
return v___x_2604_;
}
}
}
}
else
{
lean_object* v_a_2607_; lean_object* v___x_2609_; uint8_t v_isShared_2610_; uint8_t v_isSharedCheck_2614_; 
lean_dec(v_mvarId_2531_);
lean_dec_ref(v_proof_2529_);
v_a_2607_ = lean_ctor_get(v___x_2537_, 0);
v_isSharedCheck_2614_ = !lean_is_exclusive(v___x_2537_);
if (v_isSharedCheck_2614_ == 0)
{
v___x_2609_ = v___x_2537_;
v_isShared_2610_ = v_isSharedCheck_2614_;
goto v_resetjp_2608_;
}
else
{
lean_inc(v_a_2607_);
lean_dec(v___x_2537_);
v___x_2609_ = lean_box(0);
v_isShared_2610_ = v_isSharedCheck_2614_;
goto v_resetjp_2608_;
}
v_resetjp_2608_:
{
lean_object* v___x_2612_; 
if (v_isShared_2610_ == 0)
{
v___x_2612_ = v___x_2609_;
goto v_reusejp_2611_;
}
else
{
lean_object* v_reuseFailAlloc_2613_; 
v_reuseFailAlloc_2613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2613_, 0, v_a_2607_);
v___x_2612_ = v_reuseFailAlloc_2613_;
goto v_reusejp_2611_;
}
v_reusejp_2611_:
{
return v___x_2612_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0___boxed(lean_object* v_hyp_2615_, lean_object* v_proof_2616_, lean_object* v_kept_2617_, lean_object* v_mvarId_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_){
_start:
{
lean_object* v_res_2624_; 
v_res_2624_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0(v_hyp_2615_, v_proof_2616_, v_kept_2617_, v_mvarId_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_);
lean_dec(v___y_2622_);
lean_dec_ref(v___y_2621_);
lean_dec(v___y_2620_);
lean_dec_ref(v___y_2619_);
lean_dec_ref(v_kept_2617_);
return v_res_2624_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(lean_object* v_mvarId_2625_, lean_object* v_kept_2626_, lean_object* v_hyp_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_){
_start:
{
lean_object* v_proof_2633_; lean_object* v___f_2634_; lean_object* v___x_2635_; 
lean_inc(v_hyp_2627_);
v_proof_2633_ = l_Lean_mkFVar(v_hyp_2627_);
lean_inc(v_mvarId_2625_);
v___f_2634_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2634_, 0, v_hyp_2627_);
lean_closure_set(v___f_2634_, 1, v_proof_2633_);
lean_closure_set(v___f_2634_, 2, v_kept_2626_);
lean_closure_set(v___f_2634_, 3, v_mvarId_2625_);
v___x_2635_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_2625_, v___f_2634_, v_a_2628_, v_a_2629_, v_a_2630_, v_a_2631_);
return v___x_2635_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing___boxed(lean_object* v_mvarId_2636_, lean_object* v_kept_2637_, lean_object* v_hyp_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_){
_start:
{
lean_object* v_res_2644_; 
v_res_2644_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(v_mvarId_2636_, v_kept_2637_, v_hyp_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_);
lean_dec(v_a_2642_);
lean_dec_ref(v_a_2641_);
lean_dec(v_a_2640_);
lean_dec_ref(v_a_2639_);
return v_res_2644_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1(lean_object* v_mvarId_2645_, lean_object* v_val_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_){
_start:
{
lean_object* v___x_2652_; 
v___x_2652_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2645_, v_val_2646_, v___y_2648_);
return v___x_2652_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___boxed(lean_object* v_mvarId_2653_, lean_object* v_val_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_){
_start:
{
lean_object* v_res_2660_; 
v_res_2660_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1(v_mvarId_2653_, v_val_2654_, v___y_2655_, v___y_2656_, v___y_2657_, v___y_2658_);
lean_dec(v___y_2658_);
lean_dec_ref(v___y_2657_);
lean_dec(v___y_2656_);
lean_dec_ref(v___y_2655_);
return v_res_2660_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1(lean_object* v_00_u03b2_2661_, lean_object* v_x_2662_, lean_object* v_x_2663_, lean_object* v_x_2664_){
_start:
{
lean_object* v___x_2665_; 
v___x_2665_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1___redArg(v_x_2662_, v_x_2663_, v_x_2664_);
return v___x_2665_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_2666_, lean_object* v_x_2667_, size_t v_x_2668_, size_t v_x_2669_, lean_object* v_x_2670_, lean_object* v_x_2671_){
_start:
{
lean_object* v___x_2672_; 
v___x_2672_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___redArg(v_x_2667_, v_x_2668_, v_x_2669_, v_x_2670_, v_x_2671_);
return v___x_2672_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2673_, lean_object* v_x_2674_, lean_object* v_x_2675_, lean_object* v_x_2676_, lean_object* v_x_2677_, lean_object* v_x_2678_){
_start:
{
size_t v_x_3314__boxed_2679_; size_t v_x_3315__boxed_2680_; lean_object* v_res_2681_; 
v_x_3314__boxed_2679_ = lean_unbox_usize(v_x_2675_);
lean_dec(v_x_2675_);
v_x_3315__boxed_2680_ = lean_unbox_usize(v_x_2676_);
lean_dec(v_x_2676_);
v_res_2681_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3(v_00_u03b2_2673_, v_x_2674_, v_x_3314__boxed_2679_, v_x_3315__boxed_2680_, v_x_2677_, v_x_2678_);
return v_res_2681_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_2682_, lean_object* v_n_2683_, lean_object* v_k_2684_, lean_object* v_v_2685_){
_start:
{
lean_object* v___x_2686_; 
v___x_2686_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4___redArg(v_n_2683_, v_k_2684_, v_v_2685_);
return v___x_2686_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_2687_, size_t v_depth_2688_, lean_object* v_keys_2689_, lean_object* v_vals_2690_, lean_object* v_heq_2691_, lean_object* v_i_2692_, lean_object* v_entries_2693_){
_start:
{
lean_object* v___x_2694_; 
v___x_2694_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___redArg(v_depth_2688_, v_keys_2689_, v_vals_2690_, v_i_2692_, v_entries_2693_);
return v___x_2694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b2_2695_, lean_object* v_depth_2696_, lean_object* v_keys_2697_, lean_object* v_vals_2698_, lean_object* v_heq_2699_, lean_object* v_i_2700_, lean_object* v_entries_2701_){
_start:
{
size_t v_depth_boxed_2702_; lean_object* v_res_2703_; 
v_depth_boxed_2702_ = lean_unbox_usize(v_depth_2696_);
lean_dec(v_depth_2696_);
v_res_2703_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__5(v_00_u03b2_2695_, v_depth_boxed_2702_, v_keys_2697_, v_vals_2698_, v_heq_2699_, v_i_2700_, v_entries_2701_);
lean_dec_ref(v_vals_2698_);
lean_dec_ref(v_keys_2697_);
return v_res_2703_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_2704_, lean_object* v_x_2705_, lean_object* v_x_2706_, lean_object* v_x_2707_, lean_object* v_x_2708_){
_start:
{
lean_object* v___x_2709_; 
v___x_2709_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1_spec__1_spec__3_spec__4_spec__5___redArg(v_x_2705_, v_x_2706_, v_x_2707_, v_x_2708_);
return v___x_2709_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(lean_object* v___x_2710_, lean_object* v___x_2711_, lean_object* v_lhs_2712_, lean_object* v_rhs_2713_, lean_object* v_type_2714_){
_start:
{
lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2715_ = l_Lean_mkConst(v___x_2710_, v___x_2711_);
v___x_2716_ = l_Lean_mkApp3(v___x_2715_, v_type_2714_, v_lhs_2712_, v_rhs_2713_);
return v___x_2716_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2(void){
_start:
{
lean_object* v___x_2721_; lean_object* v___x_2722_; 
v___x_2721_ = lean_unsigned_to_nat(0u);
v___x_2722_ = l_Lean_mkBVar(v___x_2721_);
return v___x_2722_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; 
v___x_2723_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__2);
v___x_2724_ = lean_unsigned_to_nat(1u);
v___x_2725_ = lean_mk_empty_array_with_capacity(v___x_2724_);
v___x_2726_ = lean_array_push(v___x_2725_, v___x_2723_);
return v___x_2726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1(lean_object* v_mvarId_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_){
_start:
{
lean_object* v___x_2748_; 
lean_inc(v_mvarId_2733_);
v___x_2748_ = l_Lean_MVarId_getType(v_mvarId_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
if (lean_obj_tag(v___x_2748_) == 0)
{
lean_object* v_a_2749_; lean_object* v___x_2751_; uint8_t v_isShared_2752_; uint8_t v_isSharedCheck_2998_; 
v_a_2749_ = lean_ctor_get(v___x_2748_, 0);
v_isSharedCheck_2998_ = !lean_is_exclusive(v___x_2748_);
if (v_isSharedCheck_2998_ == 0)
{
v___x_2751_ = v___x_2748_;
v_isShared_2752_ = v_isSharedCheck_2998_;
goto v_resetjp_2750_;
}
else
{
lean_inc(v_a_2749_);
lean_dec(v___x_2748_);
v___x_2751_ = lean_box(0);
v_isShared_2752_ = v_isSharedCheck_2998_;
goto v_resetjp_2750_;
}
v_resetjp_2750_:
{
lean_object* v___x_2758_; lean_object* v___x_2759_; uint8_t v___x_2760_; 
v___x_2758_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_2759_ = lean_unsigned_to_nat(3u);
v___x_2760_ = l_Lean_Expr_isAppOfArity(v_a_2749_, v___x_2758_, v___x_2759_);
if (v___x_2760_ == 0)
{
lean_object* v___x_2761_; lean_object* v___x_2762_; 
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
v___x_2761_ = lean_box(0);
v___x_2762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2762_, 0, v___x_2761_);
return v___x_2762_;
}
else
{
lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; uint8_t v___x_2766_; 
v___x_2763_ = l_Lean_Expr_appFn_x21(v_a_2749_);
v___x_2764_ = l_Lean_Expr_appArg_x21(v___x_2763_);
lean_dec_ref(v___x_2763_);
v___x_2765_ = l_Lean_Expr_cleanupAnnotations(v___x_2764_);
lean_dec_ref(v___x_2764_);
v___x_2766_ = l_Lean_Expr_isApp(v___x_2765_);
if (v___x_2766_ == 0)
{
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2745_;
}
else
{
lean_object* v___x_2767_; uint8_t v___x_2768_; 
v___x_2767_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2765_);
v___x_2768_ = l_Lean_Expr_isApp(v___x_2767_);
if (v___x_2768_ == 0)
{
lean_dec_ref(v___x_2767_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2745_;
}
else
{
lean_object* v___x_2769_; uint8_t v___x_2770_; 
v___x_2769_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2767_);
v___x_2770_ = l_Lean_Expr_isApp(v___x_2769_);
if (v___x_2770_ == 0)
{
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2767_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2745_;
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
lean_dec_ref(v___x_2767_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2745_;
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
lean_dec_ref(v___x_2767_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2745_;
}
else
{
lean_object* v___x_2775_; lean_object* v___x_2776_; uint8_t v___x_2777_; 
v___x_2775_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2773_);
v___x_2776_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__1));
v___x_2777_ = l_Lean_Expr_isConstOf(v___x_2775_, v___x_2776_);
if (v___x_2777_ == 0)
{
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2771_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2767_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2745_;
}
else
{
lean_object* v_arg_2778_; lean_object* v___x_2779_; uint8_t v___x_2780_; 
v_arg_2778_ = lean_ctor_get(v___x_2771_, 1);
lean_inc_ref(v_arg_2778_);
lean_dec_ref(v___x_2771_);
v___x_2779_ = l_Lean_Expr_cleanupAnnotations(v_arg_2778_);
v___x_2780_ = l_Lean_Expr_isApp(v___x_2779_);
if (v___x_2780_ == 0)
{
lean_dec_ref(v___x_2779_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2767_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2742_;
}
else
{
lean_object* v___x_2781_; uint8_t v___x_2782_; 
v___x_2781_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2779_);
v___x_2782_ = l_Lean_Expr_isApp(v___x_2781_);
if (v___x_2782_ == 0)
{
lean_dec_ref(v___x_2781_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2767_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2742_;
}
else
{
lean_object* v___x_2783_; uint8_t v___x_2784_; 
v___x_2783_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2781_);
v___x_2784_ = l_Lean_Expr_isApp(v___x_2783_);
if (v___x_2784_ == 0)
{
lean_dec_ref(v___x_2783_);
lean_dec_ref(v___x_2781_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2767_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2742_;
}
else
{
lean_object* v___x_2785_; uint8_t v___x_2786_; 
v___x_2785_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2783_);
v___x_2786_ = l_Lean_Expr_isConstOf(v___x_2785_, v___x_2758_);
if (v___x_2786_ == 0)
{
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v___x_2781_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2767_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2742_;
}
else
{
lean_object* v_arg_2787_; 
v_arg_2787_ = lean_ctor_get(v___x_2781_, 1);
lean_inc_ref(v_arg_2787_);
lean_dec_ref(v___x_2781_);
if (lean_obj_tag(v_arg_2787_) == 1)
{
lean_object* v_fvarId_2788_; lean_object* v_arg_2789_; uint8_t v___x_2790_; 
v_fvarId_2788_ = lean_ctor_get(v_arg_2787_, 0);
lean_inc(v_fvarId_2788_);
v_arg_2789_ = lean_ctor_get(v___x_2779_, 1);
lean_inc_ref(v_arg_2789_);
lean_dec_ref(v___x_2779_);
v___x_2790_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_isValue(v_arg_2789_);
if (v___x_2790_ == 0)
{
lean_object* v___x_2791_; lean_object* v___x_2792_; 
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2767_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
v___x_2791_ = lean_box(0);
v___x_2792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2792_, 0, v___x_2791_);
return v___x_2792_;
}
else
{
lean_object* v_arg_2793_; lean_object* v___x_2794_; uint8_t v___x_2795_; 
v_arg_2793_ = lean_ctor_get(v___x_2767_, 1);
lean_inc_ref(v_arg_2793_);
lean_dec_ref(v___x_2767_);
v___x_2794_ = l_Lean_Expr_cleanupAnnotations(v_arg_2793_);
lean_dec_ref(v_arg_2793_);
v___x_2795_ = l_Lean_Expr_isApp(v___x_2794_);
if (v___x_2795_ == 0)
{
lean_dec_ref(v___x_2794_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec(v_fvarId_2788_);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2739_;
}
else
{
lean_object* v___x_2796_; uint8_t v___x_2797_; 
v___x_2796_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2794_);
v___x_2797_ = l_Lean_Expr_isApp(v___x_2796_);
if (v___x_2797_ == 0)
{
lean_dec_ref(v___x_2796_);
lean_dec_ref(v___x_2794_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2739_;
}
else
{
lean_object* v___x_2798_; uint8_t v___x_2799_; 
v___x_2798_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2796_);
v___x_2799_ = l_Lean_Expr_isApp(v___x_2798_);
if (v___x_2799_ == 0)
{
lean_dec_ref(v___x_2798_);
lean_dec_ref(v___x_2796_);
lean_dec_ref(v___x_2794_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2739_;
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
lean_dec_ref(v___x_2796_);
lean_dec_ref(v___x_2794_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec(v_fvarId_2788_);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2739_;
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
lean_dec_ref(v___x_2796_);
lean_dec_ref(v___x_2794_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec(v_fvarId_2788_);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2739_;
}
else
{
lean_object* v___x_2804_; lean_object* v___x_2805_; uint8_t v___x_2806_; 
v___x_2804_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2802_);
lean_dec_ref(v___x_2802_);
v___x_2805_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__1));
v___x_2806_ = l_Lean_Expr_isConstOf(v___x_2804_, v___x_2805_);
lean_dec_ref(v___x_2804_);
if (v___x_2806_ == 0)
{
lean_dec_ref(v___x_2800_);
lean_dec_ref(v___x_2798_);
lean_dec_ref(v___x_2796_);
lean_dec_ref(v___x_2794_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec(v_fvarId_2788_);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2739_;
}
else
{
lean_object* v_arg_2807_; uint8_t v___x_2808_; 
v_arg_2807_ = lean_ctor_get(v___x_2800_, 1);
lean_inc_ref(v_arg_2807_);
lean_dec_ref(v___x_2800_);
v___x_2808_ = lean_expr_eqv(v_arg_2807_, v_arg_2789_);
lean_dec_ref(v_arg_2807_);
if (v___x_2808_ == 0)
{
lean_dec_ref(v___x_2798_);
lean_dec_ref(v___x_2796_);
lean_dec_ref(v___x_2794_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec(v_fvarId_2788_);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2765_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2753_;
}
else
{
lean_object* v_arg_2809_; uint8_t v___x_2810_; 
v_arg_2809_ = lean_ctor_get(v___x_2794_, 1);
lean_inc_ref(v_arg_2809_);
lean_dec_ref(v___x_2794_);
v___x_2810_ = lean_expr_eqv(v_arg_2809_, v_arg_2787_);
lean_dec_ref(v_arg_2809_);
if (v___x_2810_ == 0)
{
lean_dec_ref(v___x_2798_);
lean_dec_ref(v___x_2796_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec(v_fvarId_2788_);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2765_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
goto v___jp_2753_;
}
else
{
lean_object* v_arg_2811_; lean_object* v_arg_2812_; lean_object* v_arg_2813_; lean_object* v_arg_2814_; lean_object* v_arg_2815_; lean_object* v_arg_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; uint8_t v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; 
lean_del_object(v___x_2751_);
v_arg_2811_ = lean_ctor_get(v___x_2765_, 1);
lean_inc_ref(v_arg_2811_);
lean_dec_ref(v___x_2765_);
v_arg_2812_ = lean_ctor_get(v___x_2769_, 1);
lean_inc_ref(v_arg_2812_);
lean_dec_ref(v___x_2769_);
v_arg_2813_ = lean_ctor_get(v___x_2773_, 1);
lean_inc_ref(v_arg_2813_);
lean_dec_ref(v___x_2773_);
v_arg_2814_ = lean_ctor_get(v___x_2783_, 1);
lean_inc_ref_n(v_arg_2814_, 2);
lean_dec_ref(v___x_2783_);
v_arg_2815_ = lean_ctor_get(v___x_2796_, 1);
lean_inc_ref(v_arg_2815_);
lean_dec_ref(v___x_2796_);
v_arg_2816_ = lean_ctor_get(v___x_2798_, 1);
lean_inc_ref(v_arg_2816_);
lean_dec_ref(v___x_2798_);
v___x_2817_ = l_Lean_Expr_appArg_x21(v_a_2749_);
lean_dec(v_a_2749_);
v___x_2818_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__0___closed__1));
v___x_2819_ = 0;
v___x_2820_ = lean_unsigned_to_nat(1u);
v___x_2821_ = lean_mk_empty_array_with_capacity(v___x_2820_);
lean_inc_ref(v_arg_2787_);
lean_inc_ref(v___x_2821_);
v___x_2822_ = lean_array_push(v___x_2821_, v_arg_2787_);
v___x_2823_ = lean_expr_abstract(v___x_2817_, v___x_2822_);
lean_dec_ref(v___x_2822_);
v___x_2824_ = l_Lean_mkLambda(v___x_2818_, v___x_2819_, v_arg_2814_, v___x_2823_);
lean_inc_ref(v___x_2824_);
v___x_2825_ = l_Lean_Meta_isTypeCorrect(v___x_2824_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
if (lean_obj_tag(v___x_2825_) == 0)
{
lean_object* v_a_2826_; lean_object* v___x_2828_; uint8_t v_isShared_2829_; uint8_t v_isSharedCheck_2987_; 
v_a_2826_ = lean_ctor_get(v___x_2825_, 0);
v_isSharedCheck_2987_ = !lean_is_exclusive(v___x_2825_);
if (v_isSharedCheck_2987_ == 0)
{
v___x_2828_ = v___x_2825_;
v_isShared_2829_ = v_isSharedCheck_2987_;
goto v_resetjp_2827_;
}
else
{
lean_inc(v_a_2826_);
lean_dec(v___x_2825_);
v___x_2828_ = lean_box(0);
v_isShared_2829_ = v_isSharedCheck_2987_;
goto v_resetjp_2827_;
}
v_resetjp_2827_:
{
uint8_t v___x_2830_; 
v___x_2830_ = lean_unbox(v_a_2826_);
lean_dec(v_a_2826_);
if (v___x_2830_ == 0)
{
lean_object* v___x_2831_; lean_object* v___x_2833_; 
lean_dec_ref(v___x_2824_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v___x_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2814_);
lean_dec_ref(v_arg_2813_);
lean_dec_ref(v_arg_2812_);
lean_dec_ref(v_arg_2811_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec(v_mvarId_2733_);
v___x_2831_ = lean_box(0);
if (v_isShared_2829_ == 0)
{
lean_ctor_set(v___x_2828_, 0, v___x_2831_);
v___x_2833_ = v___x_2828_;
goto v_reusejp_2832_;
}
else
{
lean_object* v_reuseFailAlloc_2834_; 
v_reuseFailAlloc_2834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2834_, 0, v___x_2831_);
v___x_2833_ = v_reuseFailAlloc_2834_;
goto v_reusejp_2832_;
}
v_reusejp_2832_:
{
return v___x_2833_;
}
}
else
{
lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; 
lean_del_object(v___x_2828_);
v___x_2835_ = lean_obj_once(&l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3, &l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3_once, _init_l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__3);
lean_inc_ref(v_arg_2816_);
v___x_2836_ = l_Lean_Expr_beta(v_arg_2816_, v___x_2835_);
lean_inc_ref(v_arg_2814_);
v___x_2837_ = l_Lean_mkForall(v___x_2818_, v___x_2819_, v_arg_2814_, v___x_2836_);
lean_inc_ref(v___x_2824_);
v___x_2838_ = lean_infer_type(v___x_2824_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
if (lean_obj_tag(v___x_2838_) == 0)
{
lean_object* v_a_2839_; lean_object* v___x_2840_; 
v_a_2839_ = lean_ctor_get(v___x_2838_, 0);
lean_inc(v_a_2839_);
lean_dec_ref_known(v___x_2838_, 1);
v___x_2840_ = l_Lean_Meta_isExprDefEq(v_a_2839_, v___x_2837_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
if (lean_obj_tag(v___x_2840_) == 0)
{
lean_object* v_a_2841_; lean_object* v___x_2843_; uint8_t v_isShared_2844_; uint8_t v_isSharedCheck_2970_; 
v_a_2841_ = lean_ctor_get(v___x_2840_, 0);
v_isSharedCheck_2970_ = !lean_is_exclusive(v___x_2840_);
if (v_isSharedCheck_2970_ == 0)
{
v___x_2843_ = v___x_2840_;
v_isShared_2844_ = v_isSharedCheck_2970_;
goto v_resetjp_2842_;
}
else
{
lean_inc(v_a_2841_);
lean_dec(v___x_2840_);
v___x_2843_ = lean_box(0);
v_isShared_2844_ = v_isSharedCheck_2970_;
goto v_resetjp_2842_;
}
v_resetjp_2842_:
{
uint8_t v___x_2845_; 
v___x_2845_ = lean_unbox(v_a_2841_);
lean_dec(v_a_2841_);
if (v___x_2845_ == 0)
{
lean_object* v___x_2846_; lean_object* v___x_2848_; 
lean_dec_ref(v___x_2824_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v___x_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2814_);
lean_dec_ref(v_arg_2813_);
lean_dec_ref(v_arg_2812_);
lean_dec_ref(v_arg_2811_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec(v_mvarId_2733_);
v___x_2846_ = lean_box(0);
if (v_isShared_2844_ == 0)
{
lean_ctor_set(v___x_2843_, 0, v___x_2846_);
v___x_2848_ = v___x_2843_;
goto v_reusejp_2847_;
}
else
{
lean_object* v_reuseFailAlloc_2849_; 
v_reuseFailAlloc_2849_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2849_, 0, v___x_2846_);
v___x_2848_ = v_reuseFailAlloc_2849_;
goto v_reusejp_2847_;
}
v_reusejp_2847_:
{
return v___x_2848_;
}
}
else
{
lean_object* v___x_2850_; lean_object* v___x_2851_; 
lean_del_object(v___x_2843_);
v___x_2850_ = l_Lean_Expr_constLevels_x21(v___x_2775_);
lean_dec_ref(v___x_2775_);
lean_inc(v_mvarId_2733_);
v___x_2851_ = l_Lean_MVarId_getTag(v_mvarId_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
if (lean_obj_tag(v___x_2851_) == 0)
{
lean_object* v_a_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; 
v_a_2852_ = lean_ctor_get(v___x_2851_, 0);
lean_inc(v_a_2852_);
lean_dec_ref_known(v___x_2851_, 1);
lean_inc_ref(v_arg_2787_);
v___x_2853_ = l_Lean_Expr_replaceFVar(v___x_2817_, v_arg_2787_, v_arg_2789_);
lean_inc_ref(v_arg_2789_);
v___x_2854_ = lean_array_push(v___x_2821_, v_arg_2789_);
lean_inc_ref(v_arg_2816_);
v___x_2855_ = l_Lean_Expr_beta(v_arg_2816_, v___x_2854_);
lean_inc_ref(v_arg_2815_);
lean_inc(v___x_2850_);
v___x_2856_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(v___x_2758_, v___x_2850_, v_arg_2815_, v___x_2853_, v___x_2855_);
lean_inc_ref(v_arg_2778_);
v___x_2857_ = l_Lean_mkArrow(v_arg_2778_, v___x_2856_, v___y_2736_, v___y_2737_);
if (lean_obj_tag(v___x_2857_) == 0)
{
lean_object* v_a_2858_; lean_object* v___x_2859_; 
v_a_2858_ = lean_ctor_get(v___x_2857_, 0);
lean_inc(v_a_2858_);
lean_dec_ref_known(v___x_2857_, 1);
lean_inc(v_a_2852_);
v___x_2859_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_2858_, v_a_2852_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
if (lean_obj_tag(v___x_2859_) == 0)
{
lean_object* v_a_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; 
v_a_2860_ = lean_ctor_get(v___x_2859_, 0);
lean_inc(v_a_2860_);
lean_dec_ref_known(v___x_2859_, 1);
v___x_2861_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__5));
v___x_2862_ = l_Lean_mkNot(v_arg_2778_);
lean_inc_ref(v_arg_2811_);
v___x_2863_ = l_Lean_Expr_beta(v_arg_2811_, v___x_2835_);
lean_inc(v___x_2850_);
v___x_2864_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__0(v___x_2758_, v___x_2850_, v___x_2863_, v___x_2817_, v_arg_2813_);
v___x_2865_ = l_Lean_mkForall(v___x_2861_, v___x_2819_, v___x_2862_, v___x_2864_);
v___x_2866_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_2865_, v_a_2852_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
if (lean_obj_tag(v___x_2866_) == 0)
{
lean_object* v_a_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2887_; uint8_t v_isShared_2888_; uint8_t v_isSharedCheck_2936_; 
v_a_2867_ = lean_ctor_get(v___x_2866_, 0);
lean_inc_n(v_a_2867_, 2);
lean_dec_ref_known(v___x_2866_, 1);
v___x_2868_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___closed__7));
v___x_2869_ = l_Lean_Expr_constLevels_x21(v___x_2785_);
lean_dec_ref(v___x_2785_);
v___x_2870_ = l_List_appendTR___redArg(v___x_2869_, v___x_2850_);
v___x_2871_ = l_Lean_mkConst(v___x_2868_, v___x_2870_);
v___x_2872_ = lean_unsigned_to_nat(10u);
v___x_2873_ = lean_mk_empty_array_with_capacity(v___x_2872_);
v___x_2874_ = lean_array_push(v___x_2873_, v_arg_2814_);
lean_inc_ref(v_arg_2789_);
v___x_2875_ = lean_array_push(v___x_2874_, v_arg_2789_);
v___x_2876_ = lean_array_push(v___x_2875_, v_arg_2787_);
v___x_2877_ = lean_array_push(v___x_2876_, v_arg_2812_);
v___x_2878_ = lean_array_push(v___x_2877_, v_arg_2816_);
v___x_2879_ = lean_array_push(v___x_2878_, v_arg_2815_);
v___x_2880_ = lean_array_push(v___x_2879_, v_arg_2811_);
v___x_2881_ = lean_array_push(v___x_2880_, v___x_2824_);
lean_inc(v_a_2860_);
v___x_2882_ = lean_array_push(v___x_2881_, v_a_2860_);
v___x_2883_ = lean_array_push(v___x_2882_, v_a_2867_);
v___x_2884_ = l_Lean_mkAppN(v___x_2871_, v___x_2883_);
lean_dec_ref(v___x_2883_);
v___x_2885_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__1___redArg(v_mvarId_2733_, v___x_2884_, v___y_2735_);
v_isSharedCheck_2936_ = !lean_is_exclusive(v___x_2885_);
if (v_isSharedCheck_2936_ == 0)
{
lean_object* v_unused_2937_; 
v_unused_2937_ = lean_ctor_get(v___x_2885_, 0);
lean_dec(v_unused_2937_);
v___x_2887_ = v___x_2885_;
v_isShared_2888_ = v_isSharedCheck_2936_;
goto v_resetjp_2886_;
}
else
{
lean_dec(v___x_2885_);
v___x_2887_ = lean_box(0);
v_isShared_2888_ = v_isSharedCheck_2936_;
goto v_resetjp_2886_;
}
v_resetjp_2886_:
{
lean_object* v___x_2889_; uint8_t v___x_2890_; lean_object* v___x_2891_; 
v___x_2889_ = l_Lean_Expr_mvarId_x21(v_a_2860_);
lean_dec(v_a_2860_);
v___x_2890_ = 0;
v___x_2891_ = l_Lean_Meta_intro1Core(v___x_2889_, v___x_2890_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
if (lean_obj_tag(v___x_2891_) == 0)
{
lean_object* v_a_2892_; lean_object* v_fst_2893_; lean_object* v_snd_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; 
v_a_2892_ = lean_ctor_get(v___x_2891_, 0);
lean_inc(v_a_2892_);
lean_dec_ref_known(v___x_2891_, 1);
v_fst_2893_ = lean_ctor_get(v_a_2892_, 0);
lean_inc(v_fst_2893_);
v_snd_2894_ = lean_ctor_get(v_a_2892_, 1);
lean_inc(v_snd_2894_);
lean_dec(v_a_2892_);
v___x_2895_ = l_Lean_Expr_mvarId_x21(v_a_2867_);
lean_dec(v_a_2867_);
v___x_2896_ = l_Lean_Meta_intro1Core(v___x_2895_, v___x_2890_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
if (lean_obj_tag(v___x_2896_) == 0)
{
lean_object* v_a_2897_; lean_object* v_snd_2898_; lean_object* v___x_2899_; 
v_a_2897_ = lean_ctor_get(v___x_2896_, 0);
lean_inc(v_a_2897_);
lean_dec_ref_known(v___x_2896_, 1);
v_snd_2898_ = lean_ctor_get(v_a_2897_, 1);
lean_inc(v_snd_2898_);
lean_dec(v_a_2897_);
lean_inc_ref(v_arg_2789_);
v___x_2899_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkTest(v_fvarId_2788_, v_arg_2789_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
if (lean_obj_tag(v___x_2899_) == 0)
{
lean_object* v_a_2900_; lean_object* v___x_2902_; uint8_t v_isShared_2903_; uint8_t v_isSharedCheck_2911_; 
v_a_2900_ = lean_ctor_get(v___x_2899_, 0);
v_isSharedCheck_2911_ = !lean_is_exclusive(v___x_2899_);
if (v_isSharedCheck_2911_ == 0)
{
v___x_2902_ = v___x_2899_;
v_isShared_2903_ = v_isSharedCheck_2911_;
goto v_resetjp_2901_;
}
else
{
lean_inc(v_a_2900_);
lean_dec(v___x_2899_);
v___x_2902_ = lean_box(0);
v_isShared_2903_ = v_isSharedCheck_2911_;
goto v_resetjp_2901_;
}
v_resetjp_2901_:
{
lean_object* v___x_2904_; lean_object* v___x_2906_; 
v___x_2904_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2904_, 0, v_a_2900_);
lean_ctor_set(v___x_2904_, 1, v_arg_2789_);
lean_ctor_set(v___x_2904_, 2, v_snd_2894_);
lean_ctor_set(v___x_2904_, 3, v_fst_2893_);
lean_ctor_set(v___x_2904_, 4, v_snd_2898_);
if (v_isShared_2888_ == 0)
{
lean_ctor_set_tag(v___x_2887_, 1);
lean_ctor_set(v___x_2887_, 0, v___x_2904_);
v___x_2906_ = v___x_2887_;
goto v_reusejp_2905_;
}
else
{
lean_object* v_reuseFailAlloc_2910_; 
v_reuseFailAlloc_2910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2910_, 0, v___x_2904_);
v___x_2906_ = v_reuseFailAlloc_2910_;
goto v_reusejp_2905_;
}
v_reusejp_2905_:
{
lean_object* v___x_2908_; 
if (v_isShared_2903_ == 0)
{
lean_ctor_set(v___x_2902_, 0, v___x_2906_);
v___x_2908_ = v___x_2902_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2909_; 
v_reuseFailAlloc_2909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2909_, 0, v___x_2906_);
v___x_2908_ = v_reuseFailAlloc_2909_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
return v___x_2908_;
}
}
}
}
else
{
lean_object* v_a_2912_; lean_object* v___x_2914_; uint8_t v_isShared_2915_; uint8_t v_isSharedCheck_2919_; 
lean_dec(v_snd_2898_);
lean_dec(v_snd_2894_);
lean_dec(v_fst_2893_);
lean_del_object(v___x_2887_);
lean_dec_ref(v_arg_2789_);
v_a_2912_ = lean_ctor_get(v___x_2899_, 0);
v_isSharedCheck_2919_ = !lean_is_exclusive(v___x_2899_);
if (v_isSharedCheck_2919_ == 0)
{
v___x_2914_ = v___x_2899_;
v_isShared_2915_ = v_isSharedCheck_2919_;
goto v_resetjp_2913_;
}
else
{
lean_inc(v_a_2912_);
lean_dec(v___x_2899_);
v___x_2914_ = lean_box(0);
v_isShared_2915_ = v_isSharedCheck_2919_;
goto v_resetjp_2913_;
}
v_resetjp_2913_:
{
lean_object* v___x_2917_; 
if (v_isShared_2915_ == 0)
{
v___x_2917_ = v___x_2914_;
goto v_reusejp_2916_;
}
else
{
lean_object* v_reuseFailAlloc_2918_; 
v_reuseFailAlloc_2918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2918_, 0, v_a_2912_);
v___x_2917_ = v_reuseFailAlloc_2918_;
goto v_reusejp_2916_;
}
v_reusejp_2916_:
{
return v___x_2917_;
}
}
}
}
else
{
lean_object* v_a_2920_; lean_object* v___x_2922_; uint8_t v_isShared_2923_; uint8_t v_isSharedCheck_2927_; 
lean_dec(v_snd_2894_);
lean_dec(v_fst_2893_);
lean_del_object(v___x_2887_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
v_a_2920_ = lean_ctor_get(v___x_2896_, 0);
v_isSharedCheck_2927_ = !lean_is_exclusive(v___x_2896_);
if (v_isSharedCheck_2927_ == 0)
{
v___x_2922_ = v___x_2896_;
v_isShared_2923_ = v_isSharedCheck_2927_;
goto v_resetjp_2921_;
}
else
{
lean_inc(v_a_2920_);
lean_dec(v___x_2896_);
v___x_2922_ = lean_box(0);
v_isShared_2923_ = v_isSharedCheck_2927_;
goto v_resetjp_2921_;
}
v_resetjp_2921_:
{
lean_object* v___x_2925_; 
if (v_isShared_2923_ == 0)
{
v___x_2925_ = v___x_2922_;
goto v_reusejp_2924_;
}
else
{
lean_object* v_reuseFailAlloc_2926_; 
v_reuseFailAlloc_2926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2926_, 0, v_a_2920_);
v___x_2925_ = v_reuseFailAlloc_2926_;
goto v_reusejp_2924_;
}
v_reusejp_2924_:
{
return v___x_2925_;
}
}
}
}
else
{
lean_object* v_a_2928_; lean_object* v___x_2930_; uint8_t v_isShared_2931_; uint8_t v_isSharedCheck_2935_; 
lean_del_object(v___x_2887_);
lean_dec(v_a_2867_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
v_a_2928_ = lean_ctor_get(v___x_2891_, 0);
v_isSharedCheck_2935_ = !lean_is_exclusive(v___x_2891_);
if (v_isSharedCheck_2935_ == 0)
{
v___x_2930_ = v___x_2891_;
v_isShared_2931_ = v_isSharedCheck_2935_;
goto v_resetjp_2929_;
}
else
{
lean_inc(v_a_2928_);
lean_dec(v___x_2891_);
v___x_2930_ = lean_box(0);
v_isShared_2931_ = v_isSharedCheck_2935_;
goto v_resetjp_2929_;
}
v_resetjp_2929_:
{
lean_object* v___x_2933_; 
if (v_isShared_2931_ == 0)
{
v___x_2933_ = v___x_2930_;
goto v_reusejp_2932_;
}
else
{
lean_object* v_reuseFailAlloc_2934_; 
v_reuseFailAlloc_2934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2934_, 0, v_a_2928_);
v___x_2933_ = v_reuseFailAlloc_2934_;
goto v_reusejp_2932_;
}
v_reusejp_2932_:
{
return v___x_2933_;
}
}
}
}
}
else
{
lean_object* v_a_2938_; lean_object* v___x_2940_; uint8_t v_isShared_2941_; uint8_t v_isSharedCheck_2945_; 
lean_dec(v_a_2860_);
lean_dec(v___x_2850_);
lean_dec_ref(v___x_2824_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2814_);
lean_dec_ref(v_arg_2812_);
lean_dec_ref(v_arg_2811_);
lean_dec_ref(v_arg_2789_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec(v_fvarId_2788_);
lean_dec_ref(v___x_2785_);
lean_dec(v_mvarId_2733_);
v_a_2938_ = lean_ctor_get(v___x_2866_, 0);
v_isSharedCheck_2945_ = !lean_is_exclusive(v___x_2866_);
if (v_isSharedCheck_2945_ == 0)
{
v___x_2940_ = v___x_2866_;
v_isShared_2941_ = v_isSharedCheck_2945_;
goto v_resetjp_2939_;
}
else
{
lean_inc(v_a_2938_);
lean_dec(v___x_2866_);
v___x_2940_ = lean_box(0);
v_isShared_2941_ = v_isSharedCheck_2945_;
goto v_resetjp_2939_;
}
v_resetjp_2939_:
{
lean_object* v___x_2943_; 
if (v_isShared_2941_ == 0)
{
v___x_2943_ = v___x_2940_;
goto v_reusejp_2942_;
}
else
{
lean_object* v_reuseFailAlloc_2944_; 
v_reuseFailAlloc_2944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2944_, 0, v_a_2938_);
v___x_2943_ = v_reuseFailAlloc_2944_;
goto v_reusejp_2942_;
}
v_reusejp_2942_:
{
return v___x_2943_;
}
}
}
}
else
{
lean_object* v_a_2946_; lean_object* v___x_2948_; uint8_t v_isShared_2949_; uint8_t v_isSharedCheck_2953_; 
lean_dec(v_a_2852_);
lean_dec(v___x_2850_);
lean_dec_ref(v___x_2824_);
lean_dec_ref(v___x_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2814_);
lean_dec_ref(v_arg_2813_);
lean_dec_ref(v_arg_2812_);
lean_dec_ref(v_arg_2811_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v_arg_2778_);
lean_dec(v_mvarId_2733_);
v_a_2946_ = lean_ctor_get(v___x_2859_, 0);
v_isSharedCheck_2953_ = !lean_is_exclusive(v___x_2859_);
if (v_isSharedCheck_2953_ == 0)
{
v___x_2948_ = v___x_2859_;
v_isShared_2949_ = v_isSharedCheck_2953_;
goto v_resetjp_2947_;
}
else
{
lean_inc(v_a_2946_);
lean_dec(v___x_2859_);
v___x_2948_ = lean_box(0);
v_isShared_2949_ = v_isSharedCheck_2953_;
goto v_resetjp_2947_;
}
v_resetjp_2947_:
{
lean_object* v___x_2951_; 
if (v_isShared_2949_ == 0)
{
v___x_2951_ = v___x_2948_;
goto v_reusejp_2950_;
}
else
{
lean_object* v_reuseFailAlloc_2952_; 
v_reuseFailAlloc_2952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2952_, 0, v_a_2946_);
v___x_2951_ = v_reuseFailAlloc_2952_;
goto v_reusejp_2950_;
}
v_reusejp_2950_:
{
return v___x_2951_;
}
}
}
}
else
{
lean_object* v_a_2954_; lean_object* v___x_2956_; uint8_t v_isShared_2957_; uint8_t v_isSharedCheck_2961_; 
lean_dec(v_a_2852_);
lean_dec(v___x_2850_);
lean_dec_ref(v___x_2824_);
lean_dec_ref(v___x_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2814_);
lean_dec_ref(v_arg_2813_);
lean_dec_ref(v_arg_2812_);
lean_dec_ref(v_arg_2811_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v_arg_2778_);
lean_dec(v_mvarId_2733_);
v_a_2954_ = lean_ctor_get(v___x_2857_, 0);
v_isSharedCheck_2961_ = !lean_is_exclusive(v___x_2857_);
if (v_isSharedCheck_2961_ == 0)
{
v___x_2956_ = v___x_2857_;
v_isShared_2957_ = v_isSharedCheck_2961_;
goto v_resetjp_2955_;
}
else
{
lean_inc(v_a_2954_);
lean_dec(v___x_2857_);
v___x_2956_ = lean_box(0);
v_isShared_2957_ = v_isSharedCheck_2961_;
goto v_resetjp_2955_;
}
v_resetjp_2955_:
{
lean_object* v___x_2959_; 
if (v_isShared_2957_ == 0)
{
v___x_2959_ = v___x_2956_;
goto v_reusejp_2958_;
}
else
{
lean_object* v_reuseFailAlloc_2960_; 
v_reuseFailAlloc_2960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2960_, 0, v_a_2954_);
v___x_2959_ = v_reuseFailAlloc_2960_;
goto v_reusejp_2958_;
}
v_reusejp_2958_:
{
return v___x_2959_;
}
}
}
}
else
{
lean_object* v_a_2962_; lean_object* v___x_2964_; uint8_t v_isShared_2965_; uint8_t v_isSharedCheck_2969_; 
lean_dec(v___x_2850_);
lean_dec_ref(v___x_2824_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v___x_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2814_);
lean_dec_ref(v_arg_2813_);
lean_dec_ref(v_arg_2812_);
lean_dec_ref(v_arg_2811_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v_arg_2778_);
lean_dec(v_mvarId_2733_);
v_a_2962_ = lean_ctor_get(v___x_2851_, 0);
v_isSharedCheck_2969_ = !lean_is_exclusive(v___x_2851_);
if (v_isSharedCheck_2969_ == 0)
{
v___x_2964_ = v___x_2851_;
v_isShared_2965_ = v_isSharedCheck_2969_;
goto v_resetjp_2963_;
}
else
{
lean_inc(v_a_2962_);
lean_dec(v___x_2851_);
v___x_2964_ = lean_box(0);
v_isShared_2965_ = v_isSharedCheck_2969_;
goto v_resetjp_2963_;
}
v_resetjp_2963_:
{
lean_object* v___x_2967_; 
if (v_isShared_2965_ == 0)
{
v___x_2967_ = v___x_2964_;
goto v_reusejp_2966_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v_a_2962_);
v___x_2967_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2966_;
}
v_reusejp_2966_:
{
return v___x_2967_;
}
}
}
}
}
}
else
{
lean_object* v_a_2971_; lean_object* v___x_2973_; uint8_t v_isShared_2974_; uint8_t v_isSharedCheck_2978_; 
lean_dec_ref(v___x_2824_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v___x_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2814_);
lean_dec_ref(v_arg_2813_);
lean_dec_ref(v_arg_2812_);
lean_dec_ref(v_arg_2811_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec(v_mvarId_2733_);
v_a_2971_ = lean_ctor_get(v___x_2840_, 0);
v_isSharedCheck_2978_ = !lean_is_exclusive(v___x_2840_);
if (v_isSharedCheck_2978_ == 0)
{
v___x_2973_ = v___x_2840_;
v_isShared_2974_ = v_isSharedCheck_2978_;
goto v_resetjp_2972_;
}
else
{
lean_inc(v_a_2971_);
lean_dec(v___x_2840_);
v___x_2973_ = lean_box(0);
v_isShared_2974_ = v_isSharedCheck_2978_;
goto v_resetjp_2972_;
}
v_resetjp_2972_:
{
lean_object* v___x_2976_; 
if (v_isShared_2974_ == 0)
{
v___x_2976_ = v___x_2973_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2977_; 
v_reuseFailAlloc_2977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2977_, 0, v_a_2971_);
v___x_2976_ = v_reuseFailAlloc_2977_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
return v___x_2976_;
}
}
}
}
else
{
lean_object* v_a_2979_; lean_object* v___x_2981_; uint8_t v_isShared_2982_; uint8_t v_isSharedCheck_2986_; 
lean_dec_ref(v___x_2837_);
lean_dec_ref(v___x_2824_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v___x_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2814_);
lean_dec_ref(v_arg_2813_);
lean_dec_ref(v_arg_2812_);
lean_dec_ref(v_arg_2811_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec(v_mvarId_2733_);
v_a_2979_ = lean_ctor_get(v___x_2838_, 0);
v_isSharedCheck_2986_ = !lean_is_exclusive(v___x_2838_);
if (v_isSharedCheck_2986_ == 0)
{
v___x_2981_ = v___x_2838_;
v_isShared_2982_ = v_isSharedCheck_2986_;
goto v_resetjp_2980_;
}
else
{
lean_inc(v_a_2979_);
lean_dec(v___x_2838_);
v___x_2981_ = lean_box(0);
v_isShared_2982_ = v_isSharedCheck_2986_;
goto v_resetjp_2980_;
}
v_resetjp_2980_:
{
lean_object* v___x_2984_; 
if (v_isShared_2982_ == 0)
{
v___x_2984_ = v___x_2981_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v_a_2979_);
v___x_2984_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
return v___x_2984_;
}
}
}
}
}
}
else
{
lean_object* v_a_2988_; lean_object* v___x_2990_; uint8_t v_isShared_2991_; uint8_t v_isSharedCheck_2995_; 
lean_dec_ref(v___x_2824_);
lean_dec_ref(v___x_2821_);
lean_dec_ref(v___x_2817_);
lean_dec_ref(v_arg_2816_);
lean_dec_ref(v_arg_2815_);
lean_dec_ref(v_arg_2814_);
lean_dec_ref(v_arg_2813_);
lean_dec_ref(v_arg_2812_);
lean_dec_ref(v_arg_2811_);
lean_dec_ref(v_arg_2789_);
lean_dec(v_fvarId_2788_);
lean_dec_ref_known(v_arg_2787_, 1);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec(v_mvarId_2733_);
v_a_2988_ = lean_ctor_get(v___x_2825_, 0);
v_isSharedCheck_2995_ = !lean_is_exclusive(v___x_2825_);
if (v_isSharedCheck_2995_ == 0)
{
v___x_2990_ = v___x_2825_;
v_isShared_2991_ = v_isSharedCheck_2995_;
goto v_resetjp_2989_;
}
else
{
lean_inc(v_a_2988_);
lean_dec(v___x_2825_);
v___x_2990_ = lean_box(0);
v_isShared_2991_ = v_isSharedCheck_2995_;
goto v_resetjp_2989_;
}
v_resetjp_2989_:
{
lean_object* v___x_2993_; 
if (v_isShared_2991_ == 0)
{
v___x_2993_ = v___x_2990_;
goto v_reusejp_2992_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v_a_2988_);
v___x_2993_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2992_;
}
v_reusejp_2992_:
{
return v___x_2993_;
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
lean_object* v___x_2996_; lean_object* v___x_2997_; 
lean_dec_ref(v_arg_2787_);
lean_dec_ref(v___x_2785_);
lean_dec_ref(v___x_2783_);
lean_dec_ref(v___x_2779_);
lean_dec_ref(v_arg_2778_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v___x_2773_);
lean_dec_ref(v___x_2769_);
lean_dec_ref(v___x_2767_);
lean_dec_ref(v___x_2765_);
lean_del_object(v___x_2751_);
lean_dec(v_a_2749_);
lean_dec(v_mvarId_2733_);
v___x_2996_ = lean_box(0);
v___x_2997_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2997_, 0, v___x_2996_);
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
v___jp_2753_:
{
lean_object* v___x_2754_; lean_object* v___x_2756_; 
v___x_2754_ = lean_box(0);
if (v_isShared_2752_ == 0)
{
lean_ctor_set(v___x_2751_, 0, v___x_2754_);
v___x_2756_ = v___x_2751_;
goto v_reusejp_2755_;
}
else
{
lean_object* v_reuseFailAlloc_2757_; 
v_reuseFailAlloc_2757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2757_, 0, v___x_2754_);
v___x_2756_ = v_reuseFailAlloc_2757_;
goto v_reusejp_2755_;
}
v_reusejp_2755_:
{
return v___x_2756_;
}
}
}
}
else
{
lean_object* v_a_2999_; lean_object* v___x_3001_; uint8_t v_isShared_3002_; uint8_t v_isSharedCheck_3006_; 
lean_dec(v_mvarId_2733_);
v_a_2999_ = lean_ctor_get(v___x_2748_, 0);
v_isSharedCheck_3006_ = !lean_is_exclusive(v___x_2748_);
if (v_isSharedCheck_3006_ == 0)
{
v___x_3001_ = v___x_2748_;
v_isShared_3002_ = v_isSharedCheck_3006_;
goto v_resetjp_3000_;
}
else
{
lean_inc(v_a_2999_);
lean_dec(v___x_2748_);
v___x_3001_ = lean_box(0);
v_isShared_3002_ = v_isSharedCheck_3006_;
goto v_resetjp_3000_;
}
v_resetjp_3000_:
{
lean_object* v___x_3004_; 
if (v_isShared_3002_ == 0)
{
v___x_3004_ = v___x_3001_;
goto v_reusejp_3003_;
}
else
{
lean_object* v_reuseFailAlloc_3005_; 
v_reuseFailAlloc_3005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3005_, 0, v_a_2999_);
v___x_3004_ = v_reuseFailAlloc_3005_;
goto v_reusejp_3003_;
}
v_reusejp_3003_:
{
return v___x_3004_;
}
}
}
v___jp_2739_:
{
lean_object* v___x_2740_; lean_object* v___x_2741_; 
v___x_2740_ = lean_box(0);
v___x_2741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2741_, 0, v___x_2740_);
return v___x_2741_;
}
v___jp_2742_:
{
lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2743_ = lean_box(0);
v___x_2744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2744_, 0, v___x_2743_);
return v___x_2744_;
}
v___jp_2745_:
{
lean_object* v___x_2746_; lean_object* v___x_2747_; 
v___x_2746_ = lean_box(0);
v___x_2747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2747_, 0, v___x_2746_);
return v___x_2747_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___boxed(lean_object* v_mvarId_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_){
_start:
{
lean_object* v_res_3013_; 
v_res_3013_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1(v_mvarId_3007_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_);
lean_dec(v___y_3011_);
lean_dec_ref(v___y_3010_);
lean_dec(v___y_3009_);
lean_dec_ref(v___y_3008_);
return v_res_3013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(lean_object* v_mvarId_3014_, lean_object* v_a_3015_, lean_object* v_a_3016_, lean_object* v_a_3017_, lean_object* v_a_3018_){
_start:
{
lean_object* v___f_3020_; lean_object* v___x_3021_; 
lean_inc(v_mvarId_3014_);
v___f_3020_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___lam__1___boxed), 6, 1);
lean_closure_set(v___f_3020_, 0, v_mvarId_3014_);
v___x_3021_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_3014_, v___f_3020_, v_a_3015_, v_a_3016_, v_a_3017_, v_a_3018_);
return v___x_3021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f___boxed(lean_object* v_mvarId_3022_, lean_object* v_a_3023_, lean_object* v_a_3024_, lean_object* v_a_3025_, lean_object* v_a_3026_, lean_object* v_a_3027_){
_start:
{
lean_object* v_res_3028_; 
v_res_3028_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v_mvarId_3022_, v_a_3023_, v_a_3024_, v_a_3025_, v_a_3026_);
lean_dec(v_a_3026_);
lean_dec_ref(v_a_3025_);
lean_dec(v_a_3024_);
lean_dec_ref(v_a_3023_);
return v_res_3028_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(lean_object* v_as_3029_, size_t v_sz_3030_, size_t v_i_3031_, lean_object* v_b_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_){
_start:
{
uint8_t v___x_3038_; 
v___x_3038_ = lean_usize_dec_lt(v_i_3031_, v_sz_3030_);
if (v___x_3038_ == 0)
{
lean_object* v___x_3039_; 
v___x_3039_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3039_, 0, v_b_3032_);
return v___x_3039_;
}
else
{
lean_object* v_a_3040_; lean_object* v_h_3041_; lean_object* v_fst_3042_; lean_object* v_snd_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; uint8_t v___x_3046_; lean_object* v___x_3047_; 
v_a_3040_ = lean_array_uget_borrowed(v_as_3029_, v_i_3031_);
v_h_3041_ = lean_ctor_get(v_a_3040_, 2);
v_fst_3042_ = lean_ctor_get(v_b_3032_, 0);
lean_inc(v_fst_3042_);
v_snd_3043_ = lean_ctor_get(v_b_3032_, 1);
lean_inc(v_snd_3043_);
lean_dec_ref(v_b_3032_);
lean_inc(v_h_3041_);
v___x_3044_ = l_Lean_Meta_FVarSubst_get(v_snd_3043_, v_h_3041_);
v___x_3045_ = l_Lean_Expr_fvarId_x21(v___x_3044_);
lean_dec_ref(v___x_3044_);
v___x_3046_ = 0;
v___x_3047_ = l_Lean_Meta_substCore(v_fst_3042_, v___x_3045_, v___x_3046_, v_snd_3043_, v___x_3038_, v___x_3046_, v___y_3033_, v___y_3034_, v___y_3035_, v___y_3036_);
if (lean_obj_tag(v___x_3047_) == 0)
{
lean_object* v_a_3048_; lean_object* v_fst_3049_; lean_object* v_snd_3050_; lean_object* v___x_3052_; uint8_t v_isShared_3053_; uint8_t v_isSharedCheck_3060_; 
v_a_3048_ = lean_ctor_get(v___x_3047_, 0);
lean_inc(v_a_3048_);
lean_dec_ref_known(v___x_3047_, 1);
v_fst_3049_ = lean_ctor_get(v_a_3048_, 0);
v_snd_3050_ = lean_ctor_get(v_a_3048_, 1);
v_isSharedCheck_3060_ = !lean_is_exclusive(v_a_3048_);
if (v_isSharedCheck_3060_ == 0)
{
v___x_3052_ = v_a_3048_;
v_isShared_3053_ = v_isSharedCheck_3060_;
goto v_resetjp_3051_;
}
else
{
lean_inc(v_snd_3050_);
lean_inc(v_fst_3049_);
lean_dec(v_a_3048_);
v___x_3052_ = lean_box(0);
v_isShared_3053_ = v_isSharedCheck_3060_;
goto v_resetjp_3051_;
}
v_resetjp_3051_:
{
lean_object* v___x_3055_; 
if (v_isShared_3053_ == 0)
{
lean_ctor_set(v___x_3052_, 1, v_fst_3049_);
lean_ctor_set(v___x_3052_, 0, v_snd_3050_);
v___x_3055_ = v___x_3052_;
goto v_reusejp_3054_;
}
else
{
lean_object* v_reuseFailAlloc_3059_; 
v_reuseFailAlloc_3059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3059_, 0, v_snd_3050_);
lean_ctor_set(v_reuseFailAlloc_3059_, 1, v_fst_3049_);
v___x_3055_ = v_reuseFailAlloc_3059_;
goto v_reusejp_3054_;
}
v_reusejp_3054_:
{
size_t v___x_3056_; size_t v___x_3057_; 
v___x_3056_ = ((size_t)1ULL);
v___x_3057_ = lean_usize_add(v_i_3031_, v___x_3056_);
v_i_3031_ = v___x_3057_;
v_b_3032_ = v___x_3055_;
goto _start;
}
}
}
else
{
lean_object* v_a_3061_; lean_object* v___x_3063_; uint8_t v_isShared_3064_; uint8_t v_isSharedCheck_3068_; 
v_a_3061_ = lean_ctor_get(v___x_3047_, 0);
v_isSharedCheck_3068_ = !lean_is_exclusive(v___x_3047_);
if (v_isSharedCheck_3068_ == 0)
{
v___x_3063_ = v___x_3047_;
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
else
{
lean_inc(v_a_3061_);
lean_dec(v___x_3047_);
v___x_3063_ = lean_box(0);
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
v_resetjp_3062_:
{
lean_object* v___x_3066_; 
if (v_isShared_3064_ == 0)
{
v___x_3066_ = v___x_3063_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v_a_3061_);
v___x_3066_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
return v___x_3066_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0___boxed(lean_object* v_as_3069_, lean_object* v_sz_3070_, lean_object* v_i_3071_, lean_object* v_b_3072_, lean_object* v___y_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_){
_start:
{
size_t v_sz_boxed_3078_; size_t v_i_boxed_3079_; lean_object* v_res_3080_; 
v_sz_boxed_3078_ = lean_unbox_usize(v_sz_3070_);
lean_dec(v_sz_3070_);
v_i_boxed_3079_ = lean_unbox_usize(v_i_3071_);
lean_dec(v_i_3071_);
v_res_3080_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(v_as_3069_, v_sz_boxed_3078_, v_i_boxed_3079_, v_b_3072_, v___y_3073_, v___y_3074_, v___y_3075_, v___y_3076_);
lean_dec(v___y_3076_);
lean_dec_ref(v___y_3075_);
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec_ref(v_as_3069_);
return v_res_3080_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(lean_object* v_mvarId_3081_, lean_object* v_kept_3082_, lean_object* v_a_3083_, lean_object* v_a_3084_, lean_object* v_a_3085_, lean_object* v_a_3086_){
_start:
{
lean_object* v_fvarSubst_3088_; lean_object* v___x_3089_; size_t v_sz_3090_; size_t v___x_3091_; lean_object* v___x_3092_; 
v_fvarSubst_3088_ = lean_box(0);
v___x_3089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3089_, 0, v_mvarId_3081_);
lean_ctor_set(v___x_3089_, 1, v_fvarSubst_3088_);
v_sz_3090_ = lean_array_size(v_kept_3082_);
v___x_3091_ = ((size_t)0ULL);
v___x_3092_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept_spec__0(v_kept_3082_, v_sz_3090_, v___x_3091_, v___x_3089_, v_a_3083_, v_a_3084_, v_a_3085_, v_a_3086_);
if (lean_obj_tag(v___x_3092_) == 0)
{
lean_object* v_a_3093_; lean_object* v___x_3095_; uint8_t v_isShared_3096_; uint8_t v_isSharedCheck_3101_; 
v_a_3093_ = lean_ctor_get(v___x_3092_, 0);
v_isSharedCheck_3101_ = !lean_is_exclusive(v___x_3092_);
if (v_isSharedCheck_3101_ == 0)
{
v___x_3095_ = v___x_3092_;
v_isShared_3096_ = v_isSharedCheck_3101_;
goto v_resetjp_3094_;
}
else
{
lean_inc(v_a_3093_);
lean_dec(v___x_3092_);
v___x_3095_ = lean_box(0);
v_isShared_3096_ = v_isSharedCheck_3101_;
goto v_resetjp_3094_;
}
v_resetjp_3094_:
{
lean_object* v_fst_3097_; lean_object* v___x_3099_; 
v_fst_3097_ = lean_ctor_get(v_a_3093_, 0);
lean_inc(v_fst_3097_);
lean_dec(v_a_3093_);
if (v_isShared_3096_ == 0)
{
lean_ctor_set(v___x_3095_, 0, v_fst_3097_);
v___x_3099_ = v___x_3095_;
goto v_reusejp_3098_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v_fst_3097_);
v___x_3099_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3098_;
}
v_reusejp_3098_:
{
return v___x_3099_;
}
}
}
else
{
lean_object* v_a_3102_; lean_object* v___x_3104_; uint8_t v_isShared_3105_; uint8_t v_isSharedCheck_3109_; 
v_a_3102_ = lean_ctor_get(v___x_3092_, 0);
v_isSharedCheck_3109_ = !lean_is_exclusive(v___x_3092_);
if (v_isSharedCheck_3109_ == 0)
{
v___x_3104_ = v___x_3092_;
v_isShared_3105_ = v_isSharedCheck_3109_;
goto v_resetjp_3103_;
}
else
{
lean_inc(v_a_3102_);
lean_dec(v___x_3092_);
v___x_3104_ = lean_box(0);
v_isShared_3105_ = v_isSharedCheck_3109_;
goto v_resetjp_3103_;
}
v_resetjp_3103_:
{
lean_object* v___x_3107_; 
if (v_isShared_3105_ == 0)
{
v___x_3107_ = v___x_3104_;
goto v_reusejp_3106_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v_a_3102_);
v___x_3107_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3106_;
}
v_reusejp_3106_:
{
return v___x_3107_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept___boxed(lean_object* v_mvarId_3110_, lean_object* v_kept_3111_, lean_object* v_a_3112_, lean_object* v_a_3113_, lean_object* v_a_3114_, lean_object* v_a_3115_, lean_object* v_a_3116_){
_start:
{
lean_object* v_res_3117_; 
v_res_3117_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(v_mvarId_3110_, v_kept_3111_, v_a_3112_, v_a_3113_, v_a_3114_, v_a_3115_);
lean_dec(v_a_3115_);
lean_dec_ref(v_a_3114_);
lean_dec(v_a_3113_);
lean_dec_ref(v_a_3112_);
lean_dec_ref(v_kept_3111_);
return v_res_3117_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(lean_object* v_s_3118_, lean_object* v_keptTrue_3119_, lean_object* v_as_3120_, size_t v_i_3121_, size_t v_stop_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_){
_start:
{
uint8_t v___x_3128_; 
v___x_3128_ = lean_usize_dec_eq(v_i_3121_, v_stop_3122_);
if (v___x_3128_ == 0)
{
lean_object* v_mvarIdTrue_3129_; uint8_t v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; 
v_mvarIdTrue_3129_ = lean_ctor_get(v_s_3118_, 2);
v___x_3130_ = 1;
v___x_3131_ = lean_array_uget_borrowed(v_as_3120_, v_i_3121_);
lean_inc(v___x_3131_);
lean_inc_ref(v_keptTrue_3119_);
lean_inc(v_mvarIdTrue_3129_);
v___x_3132_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing(v_mvarIdTrue_3129_, v_keptTrue_3119_, v___x_3131_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_);
if (lean_obj_tag(v___x_3132_) == 0)
{
lean_object* v_a_3133_; lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3145_; 
v_a_3133_ = lean_ctor_get(v___x_3132_, 0);
v_isSharedCheck_3145_ = !lean_is_exclusive(v___x_3132_);
if (v_isSharedCheck_3145_ == 0)
{
v___x_3135_ = v___x_3132_;
v_isShared_3136_ = v_isSharedCheck_3145_;
goto v_resetjp_3134_;
}
else
{
lean_inc(v_a_3133_);
lean_dec(v___x_3132_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3145_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
uint8_t v___x_3137_; 
v___x_3137_ = lean_unbox(v_a_3133_);
lean_dec(v_a_3133_);
if (v___x_3137_ == 0)
{
size_t v___x_3138_; size_t v___x_3139_; 
lean_del_object(v___x_3135_);
v___x_3138_ = ((size_t)1ULL);
v___x_3139_ = lean_usize_add(v_i_3121_, v___x_3138_);
v_i_3121_ = v___x_3139_;
goto _start;
}
else
{
lean_object* v___x_3141_; lean_object* v___x_3143_; 
lean_dec_ref(v_keptTrue_3119_);
lean_dec_ref(v_s_3118_);
v___x_3141_ = lean_box(v___x_3130_);
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 0, v___x_3141_);
v___x_3143_ = v___x_3135_;
goto v_reusejp_3142_;
}
else
{
lean_object* v_reuseFailAlloc_3144_; 
v_reuseFailAlloc_3144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3144_, 0, v___x_3141_);
v___x_3143_ = v_reuseFailAlloc_3144_;
goto v_reusejp_3142_;
}
v_reusejp_3142_:
{
return v___x_3143_;
}
}
}
}
else
{
lean_dec_ref(v_keptTrue_3119_);
lean_dec_ref(v_s_3118_);
return v___x_3132_;
}
}
else
{
uint8_t v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; 
lean_dec_ref(v_keptTrue_3119_);
lean_dec_ref(v_s_3118_);
v___x_3146_ = 0;
v___x_3147_ = lean_box(v___x_3146_);
v___x_3148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3148_, 0, v___x_3147_);
return v___x_3148_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg___boxed(lean_object* v_s_3149_, lean_object* v_keptTrue_3150_, lean_object* v_as_3151_, lean_object* v_i_3152_, lean_object* v_stop_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_){
_start:
{
size_t v_i_boxed_3159_; size_t v_stop_boxed_3160_; lean_object* v_res_3161_; 
v_i_boxed_3159_ = lean_unbox_usize(v_i_3152_);
lean_dec(v_i_3152_);
v_stop_boxed_3160_ = lean_unbox_usize(v_stop_3153_);
lean_dec(v_stop_3153_);
v_res_3161_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_3149_, v_keptTrue_3150_, v_as_3151_, v_i_boxed_3159_, v_stop_boxed_3160_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_);
lean_dec(v___y_3157_);
lean_dec_ref(v___y_3156_);
lean_dec(v___y_3155_);
lean_dec_ref(v___y_3154_);
lean_dec_ref(v_as_3151_);
return v_res_3161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(lean_object* v_index_3163_, lean_object* v_mvarId_3164_, lean_object* v_kept_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_){
_start:
{
lean_object* v___x_3172_; lean_object* v___x_3173_; 
v___x_3172_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___closed__0));
v___x_3173_ = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_3164_, v___x_3172_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_);
if (lean_obj_tag(v___x_3173_) == 0)
{
lean_object* v_a_3174_; lean_object* v___x_3175_; 
v_a_3174_ = lean_ctor_get(v___x_3173_, 0);
lean_inc_n(v_a_3174_, 2);
lean_dec_ref_known(v___x_3173_, 1);
v___x_3175_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v_a_3174_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_);
if (lean_obj_tag(v___x_3175_) == 0)
{
lean_object* v_a_3176_; 
v_a_3176_ = lean_ctor_get(v___x_3175_, 0);
lean_inc(v_a_3176_);
lean_dec_ref_known(v___x_3175_, 1);
if (lean_obj_tag(v_a_3176_) == 1)
{
lean_object* v_val_3177_; lean_object* v___x_3178_; 
lean_dec(v_a_3174_);
v_val_3177_ = lean_ctor_get(v_a_3176_, 0);
lean_inc(v_val_3177_);
lean_dec_ref_known(v_a_3176_, 1);
v___x_3178_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v_index_3163_, v_val_3177_, v_kept_3165_, v_a_3166_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_);
return v___x_3178_;
}
else
{
uint8_t v___x_3179_; lean_object* v___x_3180_; 
lean_dec(v_a_3176_);
v___x_3179_ = 1;
v___x_3180_ = l_Lean_Meta_saveState___redArg(v_a_3168_, v_a_3170_);
if (lean_obj_tag(v___x_3180_) == 0)
{
lean_object* v_a_3181_; lean_object* v___x_3182_; 
v_a_3181_ = lean_ctor_get(v___x_3180_, 0);
lean_inc(v_a_3181_);
lean_dec_ref_known(v___x_3180_, 1);
lean_inc(v_a_3174_);
v___x_3182_ = l_Lean_MVarId_refl(v_a_3174_, v___x_3179_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_);
if (lean_obj_tag(v___x_3182_) == 0)
{
lean_object* v___x_3184_; uint8_t v_isShared_3185_; uint8_t v_isSharedCheck_3190_; 
lean_dec(v_a_3181_);
lean_dec(v_a_3174_);
lean_dec_ref(v_kept_3165_);
v_isSharedCheck_3190_ = !lean_is_exclusive(v___x_3182_);
if (v_isSharedCheck_3190_ == 0)
{
lean_object* v_unused_3191_; 
v_unused_3191_ = lean_ctor_get(v___x_3182_, 0);
lean_dec(v_unused_3191_);
v___x_3184_ = v___x_3182_;
v_isShared_3185_ = v_isSharedCheck_3190_;
goto v_resetjp_3183_;
}
else
{
lean_dec(v___x_3182_);
v___x_3184_ = lean_box(0);
v_isShared_3185_ = v_isSharedCheck_3190_;
goto v_resetjp_3183_;
}
v_resetjp_3183_:
{
lean_object* v___x_3186_; lean_object* v___x_3188_; 
v___x_3186_ = lean_box(0);
if (v_isShared_3185_ == 0)
{
lean_ctor_set(v___x_3184_, 0, v___x_3186_);
v___x_3188_ = v___x_3184_;
goto v_reusejp_3187_;
}
else
{
lean_object* v_reuseFailAlloc_3189_; 
v_reuseFailAlloc_3189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3189_, 0, v___x_3186_);
v___x_3188_ = v_reuseFailAlloc_3189_;
goto v_reusejp_3187_;
}
v_reusejp_3187_:
{
return v___x_3188_;
}
}
}
else
{
lean_object* v_a_3192_; uint8_t v___x_3193_; 
v_a_3192_ = lean_ctor_get(v___x_3182_, 0);
v___x_3193_ = l_Lean_Exception_isInterrupt(v_a_3192_);
if (v___x_3193_ == 0)
{
uint8_t v___x_3194_; 
lean_inc(v_a_3192_);
v___x_3194_ = l_Lean_Exception_isRuntime(v_a_3192_);
if (v___x_3194_ == 0)
{
lean_object* v___x_3195_; 
lean_dec_ref_known(v___x_3182_, 1);
v___x_3195_ = l_Lean_Meta_SavedState_restore___redArg(v_a_3181_, v_a_3168_, v_a_3170_);
if (lean_obj_tag(v___x_3195_) == 0)
{
lean_object* v___x_3196_; 
lean_dec_ref_known(v___x_3195_, 1);
v___x_3196_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_substKept(v_a_3174_, v_kept_3165_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_);
lean_dec_ref(v_kept_3165_);
if (lean_obj_tag(v___x_3196_) == 0)
{
lean_object* v_a_3197_; lean_object* v___x_3199_; uint8_t v_isShared_3200_; uint8_t v_isSharedCheck_3208_; 
v_a_3197_ = lean_ctor_get(v___x_3196_, 0);
v_isSharedCheck_3208_ = !lean_is_exclusive(v___x_3196_);
if (v_isSharedCheck_3208_ == 0)
{
v___x_3199_ = v___x_3196_;
v_isShared_3200_ = v_isSharedCheck_3208_;
goto v_resetjp_3198_;
}
else
{
lean_inc(v_a_3197_);
lean_dec(v___x_3196_);
v___x_3199_ = lean_box(0);
v_isShared_3200_ = v_isSharedCheck_3208_;
goto v_resetjp_3198_;
}
v_resetjp_3198_:
{
lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3206_; 
v___x_3201_ = lean_st_ref_take(v_a_3166_);
v___x_3202_ = lean_box(0);
v___x_3203_ = lean_array_push(v___x_3201_, v_a_3197_);
v___x_3204_ = lean_st_ref_put(v_a_3166_, v___x_3203_);
if (v_isShared_3200_ == 0)
{
lean_ctor_set(v___x_3199_, 0, v___x_3202_);
v___x_3206_ = v___x_3199_;
goto v_reusejp_3205_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v___x_3202_);
v___x_3206_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3205_;
}
v_reusejp_3205_:
{
return v___x_3206_;
}
}
}
else
{
lean_object* v_a_3209_; lean_object* v___x_3211_; uint8_t v_isShared_3212_; uint8_t v_isSharedCheck_3216_; 
v_a_3209_ = lean_ctor_get(v___x_3196_, 0);
v_isSharedCheck_3216_ = !lean_is_exclusive(v___x_3196_);
if (v_isSharedCheck_3216_ == 0)
{
v___x_3211_ = v___x_3196_;
v_isShared_3212_ = v_isSharedCheck_3216_;
goto v_resetjp_3210_;
}
else
{
lean_inc(v_a_3209_);
lean_dec(v___x_3196_);
v___x_3211_ = lean_box(0);
v_isShared_3212_ = v_isSharedCheck_3216_;
goto v_resetjp_3210_;
}
v_resetjp_3210_:
{
lean_object* v___x_3214_; 
if (v_isShared_3212_ == 0)
{
v___x_3214_ = v___x_3211_;
goto v_reusejp_3213_;
}
else
{
lean_object* v_reuseFailAlloc_3215_; 
v_reuseFailAlloc_3215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3215_, 0, v_a_3209_);
v___x_3214_ = v_reuseFailAlloc_3215_;
goto v_reusejp_3213_;
}
v_reusejp_3213_:
{
return v___x_3214_;
}
}
}
}
else
{
lean_dec(v_a_3174_);
lean_dec_ref(v_kept_3165_);
return v___x_3195_;
}
}
else
{
lean_dec(v_a_3181_);
lean_dec(v_a_3174_);
lean_dec_ref(v_kept_3165_);
return v___x_3182_;
}
}
else
{
lean_dec(v_a_3181_);
lean_dec(v_a_3174_);
lean_dec_ref(v_kept_3165_);
return v___x_3182_;
}
}
}
else
{
lean_object* v_a_3217_; lean_object* v___x_3219_; uint8_t v_isShared_3220_; uint8_t v_isSharedCheck_3224_; 
lean_dec(v_a_3174_);
lean_dec_ref(v_kept_3165_);
v_a_3217_ = lean_ctor_get(v___x_3180_, 0);
v_isSharedCheck_3224_ = !lean_is_exclusive(v___x_3180_);
if (v_isSharedCheck_3224_ == 0)
{
v___x_3219_ = v___x_3180_;
v_isShared_3220_ = v_isSharedCheck_3224_;
goto v_resetjp_3218_;
}
else
{
lean_inc(v_a_3217_);
lean_dec(v___x_3180_);
v___x_3219_ = lean_box(0);
v_isShared_3220_ = v_isSharedCheck_3224_;
goto v_resetjp_3218_;
}
v_resetjp_3218_:
{
lean_object* v___x_3222_; 
if (v_isShared_3220_ == 0)
{
v___x_3222_ = v___x_3219_;
goto v_reusejp_3221_;
}
else
{
lean_object* v_reuseFailAlloc_3223_; 
v_reuseFailAlloc_3223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3223_, 0, v_a_3217_);
v___x_3222_ = v_reuseFailAlloc_3223_;
goto v_reusejp_3221_;
}
v_reusejp_3221_:
{
return v___x_3222_;
}
}
}
}
}
else
{
lean_object* v_a_3225_; lean_object* v___x_3227_; uint8_t v_isShared_3228_; uint8_t v_isSharedCheck_3232_; 
lean_dec(v_a_3174_);
lean_dec_ref(v_kept_3165_);
v_a_3225_ = lean_ctor_get(v___x_3175_, 0);
v_isSharedCheck_3232_ = !lean_is_exclusive(v___x_3175_);
if (v_isSharedCheck_3232_ == 0)
{
v___x_3227_ = v___x_3175_;
v_isShared_3228_ = v_isSharedCheck_3232_;
goto v_resetjp_3226_;
}
else
{
lean_inc(v_a_3225_);
lean_dec(v___x_3175_);
v___x_3227_ = lean_box(0);
v_isShared_3228_ = v_isSharedCheck_3232_;
goto v_resetjp_3226_;
}
v_resetjp_3226_:
{
lean_object* v___x_3230_; 
if (v_isShared_3228_ == 0)
{
v___x_3230_ = v___x_3227_;
goto v_reusejp_3229_;
}
else
{
lean_object* v_reuseFailAlloc_3231_; 
v_reuseFailAlloc_3231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3231_, 0, v_a_3225_);
v___x_3230_ = v_reuseFailAlloc_3231_;
goto v_reusejp_3229_;
}
v_reusejp_3229_:
{
return v___x_3230_;
}
}
}
}
else
{
lean_object* v_a_3233_; lean_object* v___x_3235_; uint8_t v_isShared_3236_; uint8_t v_isSharedCheck_3240_; 
lean_dec_ref(v_kept_3165_);
v_a_3233_ = lean_ctor_get(v___x_3173_, 0);
v_isSharedCheck_3240_ = !lean_is_exclusive(v___x_3173_);
if (v_isSharedCheck_3240_ == 0)
{
v___x_3235_ = v___x_3173_;
v_isShared_3236_ = v_isSharedCheck_3240_;
goto v_resetjp_3234_;
}
else
{
lean_inc(v_a_3233_);
lean_dec(v___x_3173_);
v___x_3235_ = lean_box(0);
v_isShared_3236_ = v_isSharedCheck_3240_;
goto v_resetjp_3234_;
}
v_resetjp_3234_:
{
lean_object* v___x_3238_; 
if (v_isShared_3236_ == 0)
{
v___x_3238_ = v___x_3235_;
goto v_reusejp_3237_;
}
else
{
lean_object* v_reuseFailAlloc_3239_; 
v_reuseFailAlloc_3239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3239_, 0, v_a_3233_);
v___x_3238_ = v_reuseFailAlloc_3239_;
goto v_reusejp_3237_;
}
v_reusejp_3237_:
{
return v___x_3238_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(lean_object* v_index_3241_, lean_object* v_s_3242_, lean_object* v_kept_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_, lean_object* v_a_3247_, lean_object* v_a_3248_){
_start:
{
lean_object* v_test_3250_; lean_object* v_v_3251_; lean_object* v_mvarIdTrue_3252_; lean_object* v_h_3253_; lean_object* v_mvarIdFalse_3254_; lean_object* v___x_3255_; lean_object* v_keptTrue_3256_; lean_object* v_hyps_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; uint8_t v___x_3263_; 
v_test_3250_ = lean_ctor_get(v_s_3242_, 0);
v_v_3251_ = lean_ctor_get(v_s_3242_, 1);
v_mvarIdTrue_3252_ = lean_ctor_get(v_s_3242_, 2);
lean_inc(v_mvarIdTrue_3252_);
v_h_3253_ = lean_ctor_get(v_s_3242_, 3);
v_mvarIdFalse_3254_ = lean_ctor_get(v_s_3242_, 4);
lean_inc(v_mvarIdFalse_3254_);
lean_inc(v_h_3253_);
lean_inc_ref(v_v_3251_);
lean_inc_ref(v_test_3250_);
v___x_3255_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3255_, 0, v_test_3250_);
lean_ctor_set(v___x_3255_, 1, v_v_3251_);
lean_ctor_set(v___x_3255_, 2, v_h_3253_);
lean_inc_ref(v_kept_3243_);
v_keptTrue_3256_ = lean_array_push(v_kept_3243_, v___x_3255_);
v_hyps_3260_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_Index_retrieve(v_index_3241_, v_keptTrue_3256_, v_test_3250_);
v___x_3261_ = lean_unsigned_to_nat(0u);
v___x_3262_ = lean_array_get_size(v_hyps_3260_);
v___x_3263_ = lean_nat_dec_lt(v___x_3261_, v___x_3262_);
if (v___x_3263_ == 0)
{
lean_dec_ref(v_hyps_3260_);
lean_dec_ref(v_s_3242_);
goto v___jp_3257_;
}
else
{
if (v___x_3263_ == 0)
{
lean_dec_ref(v_hyps_3260_);
lean_dec_ref(v_s_3242_);
goto v___jp_3257_;
}
else
{
size_t v___x_3264_; size_t v___x_3265_; lean_object* v___x_3266_; 
v___x_3264_ = ((size_t)0ULL);
v___x_3265_ = lean_usize_of_nat(v___x_3262_);
lean_inc_ref(v_keptTrue_3256_);
v___x_3266_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_3242_, v_keptTrue_3256_, v_hyps_3260_, v___x_3264_, v___x_3265_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_);
lean_dec_ref(v_hyps_3260_);
if (lean_obj_tag(v___x_3266_) == 0)
{
lean_object* v_a_3267_; uint8_t v___x_3268_; 
v_a_3267_ = lean_ctor_get(v___x_3266_, 0);
lean_inc(v_a_3267_);
lean_dec_ref_known(v___x_3266_, 1);
v___x_3268_ = lean_unbox(v_a_3267_);
lean_dec(v_a_3267_);
if (v___x_3268_ == 0)
{
goto v___jp_3257_;
}
else
{
lean_object* v___x_3269_; 
lean_dec_ref(v_keptTrue_3256_);
lean_dec(v_mvarIdTrue_3252_);
v___x_3269_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3241_, v_mvarIdFalse_3254_, v_kept_3243_, v_a_3244_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_);
return v___x_3269_;
}
}
else
{
lean_object* v_a_3270_; lean_object* v___x_3272_; uint8_t v_isShared_3273_; uint8_t v_isSharedCheck_3277_; 
lean_dec_ref(v_keptTrue_3256_);
lean_dec(v_mvarIdFalse_3254_);
lean_dec(v_mvarIdTrue_3252_);
lean_dec_ref(v_kept_3243_);
v_a_3270_ = lean_ctor_get(v___x_3266_, 0);
v_isSharedCheck_3277_ = !lean_is_exclusive(v___x_3266_);
if (v_isSharedCheck_3277_ == 0)
{
v___x_3272_ = v___x_3266_;
v_isShared_3273_ = v_isSharedCheck_3277_;
goto v_resetjp_3271_;
}
else
{
lean_inc(v_a_3270_);
lean_dec(v___x_3266_);
v___x_3272_ = lean_box(0);
v_isShared_3273_ = v_isSharedCheck_3277_;
goto v_resetjp_3271_;
}
v_resetjp_3271_:
{
lean_object* v___x_3275_; 
if (v_isShared_3273_ == 0)
{
v___x_3275_ = v___x_3272_;
goto v_reusejp_3274_;
}
else
{
lean_object* v_reuseFailAlloc_3276_; 
v_reuseFailAlloc_3276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3276_, 0, v_a_3270_);
v___x_3275_ = v_reuseFailAlloc_3276_;
goto v_reusejp_3274_;
}
v_reusejp_3274_:
{
return v___x_3275_;
}
}
}
}
}
v___jp_3257_:
{
lean_object* v___x_3258_; 
v___x_3258_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3241_, v_mvarIdTrue_3252_, v_keptTrue_3256_, v_a_3244_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_);
if (lean_obj_tag(v___x_3258_) == 0)
{
lean_object* v___x_3259_; 
lean_dec_ref_known(v___x_3258_, 1);
v___x_3259_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3241_, v_mvarIdFalse_3254_, v_kept_3243_, v_a_3244_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_);
return v___x_3259_;
}
else
{
lean_dec(v_mvarIdFalse_3254_);
lean_dec_ref(v_kept_3243_);
return v___x_3258_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit___boxed(lean_object* v_index_3278_, lean_object* v_s_3279_, lean_object* v_kept_3280_, lean_object* v_a_3281_, lean_object* v_a_3282_, lean_object* v_a_3283_, lean_object* v_a_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_){
_start:
{
lean_object* v_res_3287_; 
v_res_3287_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v_index_3278_, v_s_3279_, v_kept_3280_, v_a_3281_, v_a_3282_, v_a_3283_, v_a_3284_, v_a_3285_);
lean_dec(v_a_3285_);
lean_dec_ref(v_a_3284_);
lean_dec(v_a_3283_);
lean_dec_ref(v_a_3282_);
lean_dec(v_a_3281_);
lean_dec_ref(v_index_3278_);
return v_res_3287_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit___boxed(lean_object* v_index_3288_, lean_object* v_mvarId_3289_, lean_object* v_kept_3290_, lean_object* v_a_3291_, lean_object* v_a_3292_, lean_object* v_a_3293_, lean_object* v_a_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_){
_start:
{
lean_object* v_res_3297_; 
v_res_3297_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visit(v_index_3288_, v_mvarId_3289_, v_kept_3290_, v_a_3291_, v_a_3292_, v_a_3293_, v_a_3294_, v_a_3295_);
lean_dec(v_a_3295_);
lean_dec_ref(v_a_3294_);
lean_dec(v_a_3293_);
lean_dec_ref(v_a_3292_);
lean_dec(v_a_3291_);
lean_dec_ref(v_index_3288_);
return v_res_3297_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1(lean_object* v_s_3298_, lean_object* v_keptTrue_3299_, lean_object* v_as_3300_, size_t v_i_3301_, size_t v_stop_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_){
_start:
{
lean_object* v___x_3309_; 
v___x_3309_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___redArg(v_s_3298_, v_keptTrue_3299_, v_as_3300_, v_i_3301_, v_stop_3302_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_);
return v___x_3309_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1___boxed(lean_object* v_s_3310_, lean_object* v_keptTrue_3311_, lean_object* v_as_3312_, lean_object* v_i_3313_, lean_object* v_stop_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_){
_start:
{
size_t v_i_boxed_3321_; size_t v_stop_boxed_3322_; lean_object* v_res_3323_; 
v_i_boxed_3321_ = lean_unbox_usize(v_i_3313_);
lean_dec(v_i_3313_);
v_stop_boxed_3322_ = lean_unbox_usize(v_stop_3314_);
lean_dec(v_stop_3314_);
v_res_3323_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit_spec__1(v_s_3310_, v_keptTrue_3311_, v_as_3312_, v_i_boxed_3321_, v_stop_boxed_3322_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_, v___y_3319_);
lean_dec(v___y_3319_);
lean_dec_ref(v___y_3318_);
lean_dec(v___y_3317_);
lean_dec_ref(v___y_3316_);
lean_dec(v___y_3315_);
lean_dec_ref(v_as_3312_);
return v_res_3323_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(lean_object* v_msgData_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_){
_start:
{
lean_object* v___x_3330_; lean_object* v_env_3331_; uint8_t v___x_3332_; lean_object* v_env_3333_; lean_object* v___x_3334_; lean_object* v_toCold_3335_; lean_object* v_mctx_3336_; lean_object* v_lctx_3337_; lean_object* v_options_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; 
v___x_3330_ = lean_st_ref_get(v___y_3328_);
v_env_3331_ = lean_ctor_get(v___x_3330_, 0);
lean_inc_ref(v_env_3331_);
lean_dec(v___x_3330_);
v___x_3332_ = 0;
v_env_3333_ = l_Lean_Environment_setRecordingDeps(v_env_3331_, v___x_3332_);
v___x_3334_ = lean_st_ref_get(v___y_3326_);
v_toCold_3335_ = lean_ctor_get(v___y_3327_, 0);
v_mctx_3336_ = lean_ctor_get(v___x_3334_, 0);
lean_inc_ref(v_mctx_3336_);
lean_dec(v___x_3334_);
v_lctx_3337_ = lean_ctor_get(v___y_3325_, 2);
v_options_3338_ = lean_ctor_get(v_toCold_3335_, 2);
lean_inc_ref(v_options_3338_);
lean_inc_ref(v_lctx_3337_);
v___x_3339_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3339_, 0, v_env_3333_);
lean_ctor_set(v___x_3339_, 1, v_mctx_3336_);
lean_ctor_set(v___x_3339_, 2, v_lctx_3337_);
lean_ctor_set(v___x_3339_, 3, v_options_3338_);
v___x_3340_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3340_, 0, v___x_3339_);
lean_ctor_set(v___x_3340_, 1, v_msgData_3324_);
v___x_3341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3341_, 0, v___x_3340_);
return v___x_3341_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0___boxed(lean_object* v_msgData_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_){
_start:
{
lean_object* v_res_3348_; 
v_res_3348_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(v_msgData_3342_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_);
lean_dec(v___y_3346_);
lean_dec_ref(v___y_3345_);
lean_dec(v___y_3344_);
lean_dec_ref(v___y_3343_);
return v_res_3348_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(lean_object* v_msg_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_){
_start:
{
lean_object* v_ref_3355_; lean_object* v___x_3356_; lean_object* v_a_3357_; lean_object* v___x_3359_; uint8_t v_isShared_3360_; uint8_t v_isSharedCheck_3365_; 
v_ref_3355_ = lean_ctor_get(v___y_3352_, 2);
v___x_3356_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0_spec__0(v_msg_3349_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_);
v_a_3357_ = lean_ctor_get(v___x_3356_, 0);
v_isSharedCheck_3365_ = !lean_is_exclusive(v___x_3356_);
if (v_isSharedCheck_3365_ == 0)
{
v___x_3359_ = v___x_3356_;
v_isShared_3360_ = v_isSharedCheck_3365_;
goto v_resetjp_3358_;
}
else
{
lean_inc(v_a_3357_);
lean_dec(v___x_3356_);
v___x_3359_ = lean_box(0);
v_isShared_3360_ = v_isSharedCheck_3365_;
goto v_resetjp_3358_;
}
v_resetjp_3358_:
{
lean_object* v___x_3361_; lean_object* v___x_3363_; 
lean_inc(v_ref_3355_);
v___x_3361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3361_, 0, v_ref_3355_);
lean_ctor_set(v___x_3361_, 1, v_a_3357_);
if (v_isShared_3360_ == 0)
{
lean_ctor_set_tag(v___x_3359_, 1);
lean_ctor_set(v___x_3359_, 0, v___x_3361_);
v___x_3363_ = v___x_3359_;
goto v_reusejp_3362_;
}
else
{
lean_object* v_reuseFailAlloc_3364_; 
v_reuseFailAlloc_3364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3364_, 0, v___x_3361_);
v___x_3363_ = v_reuseFailAlloc_3364_;
goto v_reusejp_3362_;
}
v_reusejp_3362_:
{
return v___x_3363_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg___boxed(lean_object* v_msg_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_){
_start:
{
lean_object* v_res_3372_; 
v_res_3372_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v_msg_3366_, v___y_3367_, v___y_3368_, v___y_3369_, v___y_3370_);
lean_dec(v___y_3370_);
lean_dec_ref(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec_ref(v___y_3367_);
return v_res_3372_;
}
}
static lean_object* _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3374_; lean_object* v___x_3375_; 
v___x_3374_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__0));
v___x_3375_ = l_Lean_stringToMessageData(v___x_3374_);
return v___x_3375_;
}
}
static lean_object* _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4(void){
_start:
{
lean_object* v___x_3379_; lean_object* v___x_3380_; 
v___x_3379_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__3));
v___x_3380_ = l_Lean_stringToMessageData(v___x_3379_);
return v___x_3380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0(lean_object* v_mvarId_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_){
_start:
{
lean_object* v___x_3387_; 
lean_inc(v_mvarId_3381_);
v___x_3387_ = l_Lean_MVarId_getType(v_mvarId_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
if (lean_obj_tag(v___x_3387_) == 0)
{
lean_object* v_a_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; uint8_t v___x_3391_; 
v_a_3388_ = lean_ctor_get(v___x_3387_, 0);
lean_inc(v_a_3388_);
lean_dec_ref_known(v___x_3387_, 1);
v___x_3389_ = ((lean_object*)(l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_collectVars_visit___redArg___closed__3));
v___x_3390_ = lean_unsigned_to_nat(3u);
v___x_3391_ = l_Lean_Expr_isAppOfArity(v_a_3388_, v___x_3389_, v___x_3390_);
if (v___x_3391_ == 0)
{
lean_object* v___x_3392_; lean_object* v___x_3393_; 
lean_dec(v_a_3388_);
lean_dec(v_mvarId_3381_);
v___x_3392_ = lean_obj_once(&l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1, &l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1_once, _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__1);
v___x_3393_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v___x_3392_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
return v___x_3393_;
}
else
{
lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; 
v___x_3394_ = l_Lean_Expr_appFn_x21(v_a_3388_);
lean_dec(v_a_3388_);
v___x_3395_ = l_Lean_Expr_appArg_x21(v___x_3394_);
lean_dec_ref(v___x_3394_);
v___x_3396_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_split_x3f(v_mvarId_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
if (lean_obj_tag(v___x_3396_) == 0)
{
lean_object* v_a_3397_; 
v_a_3397_ = lean_ctor_get(v___x_3396_, 0);
lean_inc(v_a_3397_);
lean_dec_ref_known(v___x_3396_, 1);
if (lean_obj_tag(v_a_3397_) == 1)
{
lean_object* v_val_3398_; lean_object* v___x_3399_; 
v_val_3398_ = lean_ctor_get(v_a_3397_, 0);
lean_inc(v_val_3398_);
lean_dec_ref_known(v_a_3397_, 1);
v___x_3399_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_mkIndex(v___x_3395_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
if (lean_obj_tag(v___x_3399_) == 0)
{
lean_object* v_a_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; 
v_a_3400_ = lean_ctor_get(v___x_3399_, 0);
lean_inc(v_a_3400_);
lean_dec_ref_known(v___x_3399_, 1);
v___x_3401_ = ((lean_object*)(l_Lean_Meta_Match_splitDiteTree___lam__0___closed__2));
v___x_3402_ = lean_st_mk_ref(v___x_3401_);
v___x_3403_ = l___private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_visitSplit(v_a_3400_, v_val_3398_, v___x_3401_, v___x_3402_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
lean_dec(v_a_3400_);
if (lean_obj_tag(v___x_3403_) == 0)
{
lean_object* v___x_3405_; uint8_t v_isShared_3406_; uint8_t v_isSharedCheck_3411_; 
v_isSharedCheck_3411_ = !lean_is_exclusive(v___x_3403_);
if (v_isSharedCheck_3411_ == 0)
{
lean_object* v_unused_3412_; 
v_unused_3412_ = lean_ctor_get(v___x_3403_, 0);
lean_dec(v_unused_3412_);
v___x_3405_ = v___x_3403_;
v_isShared_3406_ = v_isSharedCheck_3411_;
goto v_resetjp_3404_;
}
else
{
lean_dec(v___x_3403_);
v___x_3405_ = lean_box(0);
v_isShared_3406_ = v_isSharedCheck_3411_;
goto v_resetjp_3404_;
}
v_resetjp_3404_:
{
lean_object* v___x_3407_; lean_object* v___x_3409_; 
v___x_3407_ = lean_st_ref_get(v___x_3402_);
lean_dec(v___x_3402_);
if (v_isShared_3406_ == 0)
{
lean_ctor_set(v___x_3405_, 0, v___x_3407_);
v___x_3409_ = v___x_3405_;
goto v_reusejp_3408_;
}
else
{
lean_object* v_reuseFailAlloc_3410_; 
v_reuseFailAlloc_3410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3410_, 0, v___x_3407_);
v___x_3409_ = v_reuseFailAlloc_3410_;
goto v_reusejp_3408_;
}
v_reusejp_3408_:
{
return v___x_3409_;
}
}
}
else
{
lean_object* v_a_3413_; lean_object* v___x_3415_; uint8_t v_isShared_3416_; uint8_t v_isSharedCheck_3420_; 
lean_dec(v___x_3402_);
v_a_3413_ = lean_ctor_get(v___x_3403_, 0);
v_isSharedCheck_3420_ = !lean_is_exclusive(v___x_3403_);
if (v_isSharedCheck_3420_ == 0)
{
v___x_3415_ = v___x_3403_;
v_isShared_3416_ = v_isSharedCheck_3420_;
goto v_resetjp_3414_;
}
else
{
lean_inc(v_a_3413_);
lean_dec(v___x_3403_);
v___x_3415_ = lean_box(0);
v_isShared_3416_ = v_isSharedCheck_3420_;
goto v_resetjp_3414_;
}
v_resetjp_3414_:
{
lean_object* v___x_3418_; 
if (v_isShared_3416_ == 0)
{
v___x_3418_ = v___x_3415_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v_a_3413_);
v___x_3418_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
return v___x_3418_;
}
}
}
}
else
{
lean_object* v_a_3421_; lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3428_; 
lean_dec(v_val_3398_);
v_a_3421_ = lean_ctor_get(v___x_3399_, 0);
v_isSharedCheck_3428_ = !lean_is_exclusive(v___x_3399_);
if (v_isSharedCheck_3428_ == 0)
{
v___x_3423_ = v___x_3399_;
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
else
{
lean_inc(v_a_3421_);
lean_dec(v___x_3399_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v___x_3426_; 
if (v_isShared_3424_ == 0)
{
v___x_3426_ = v___x_3423_;
goto v_reusejp_3425_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v_a_3421_);
v___x_3426_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3425_;
}
v_reusejp_3425_:
{
return v___x_3426_;
}
}
}
}
else
{
lean_object* v___x_3429_; lean_object* v___x_3430_; 
lean_dec(v_a_3397_);
lean_dec_ref(v___x_3395_);
v___x_3429_ = lean_obj_once(&l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4, &l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4_once, _init_l_Lean_Meta_Match_splitDiteTree___lam__0___closed__4);
v___x_3430_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v___x_3429_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
return v___x_3430_;
}
}
else
{
lean_object* v_a_3431_; lean_object* v___x_3433_; uint8_t v_isShared_3434_; uint8_t v_isSharedCheck_3438_; 
lean_dec_ref(v___x_3395_);
v_a_3431_ = lean_ctor_get(v___x_3396_, 0);
v_isSharedCheck_3438_ = !lean_is_exclusive(v___x_3396_);
if (v_isSharedCheck_3438_ == 0)
{
v___x_3433_ = v___x_3396_;
v_isShared_3434_ = v_isSharedCheck_3438_;
goto v_resetjp_3432_;
}
else
{
lean_inc(v_a_3431_);
lean_dec(v___x_3396_);
v___x_3433_ = lean_box(0);
v_isShared_3434_ = v_isSharedCheck_3438_;
goto v_resetjp_3432_;
}
v_resetjp_3432_:
{
lean_object* v___x_3436_; 
if (v_isShared_3434_ == 0)
{
v___x_3436_ = v___x_3433_;
goto v_reusejp_3435_;
}
else
{
lean_object* v_reuseFailAlloc_3437_; 
v_reuseFailAlloc_3437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3437_, 0, v_a_3431_);
v___x_3436_ = v_reuseFailAlloc_3437_;
goto v_reusejp_3435_;
}
v_reusejp_3435_:
{
return v___x_3436_;
}
}
}
}
}
else
{
lean_object* v_a_3439_; lean_object* v___x_3441_; uint8_t v_isShared_3442_; uint8_t v_isSharedCheck_3446_; 
lean_dec(v_mvarId_3381_);
v_a_3439_ = lean_ctor_get(v___x_3387_, 0);
v_isSharedCheck_3446_ = !lean_is_exclusive(v___x_3387_);
if (v_isSharedCheck_3446_ == 0)
{
v___x_3441_ = v___x_3387_;
v_isShared_3442_ = v_isSharedCheck_3446_;
goto v_resetjp_3440_;
}
else
{
lean_inc(v_a_3439_);
lean_dec(v___x_3387_);
v___x_3441_ = lean_box(0);
v_isShared_3442_ = v_isSharedCheck_3446_;
goto v_resetjp_3440_;
}
v_resetjp_3440_:
{
lean_object* v___x_3444_; 
if (v_isShared_3442_ == 0)
{
v___x_3444_ = v___x_3441_;
goto v_reusejp_3443_;
}
else
{
lean_object* v_reuseFailAlloc_3445_; 
v_reuseFailAlloc_3445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3445_, 0, v_a_3439_);
v___x_3444_ = v_reuseFailAlloc_3445_;
goto v_reusejp_3443_;
}
v_reusejp_3443_:
{
return v___x_3444_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___lam__0___boxed(lean_object* v_mvarId_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_){
_start:
{
lean_object* v_res_3453_; 
v_res_3453_ = l_Lean_Meta_Match_splitDiteTree___lam__0(v_mvarId_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_);
lean_dec(v___y_3451_);
lean_dec_ref(v___y_3450_);
lean_dec(v___y_3449_);
lean_dec_ref(v___y_3448_);
return v_res_3453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree(lean_object* v_mvarId_3454_, lean_object* v_a_3455_, lean_object* v_a_3456_, lean_object* v_a_3457_, lean_object* v_a_3458_){
_start:
{
lean_object* v___f_3460_; lean_object* v___x_3461_; 
lean_inc(v_mvarId_3454_);
v___f_3460_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_splitDiteTree___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3460_, 0, v_mvarId_3454_);
v___x_3461_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Match_DiteTree_0__Lean_Meta_Match_DiteTree_closeUsing_spec__2___redArg(v_mvarId_3454_, v___f_3460_, v_a_3455_, v_a_3456_, v_a_3457_, v_a_3458_);
return v___x_3461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_splitDiteTree___boxed(lean_object* v_mvarId_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_, lean_object* v_a_3467_){
_start:
{
lean_object* v_res_3468_; 
v_res_3468_ = l_Lean_Meta_Match_splitDiteTree(v_mvarId_3462_, v_a_3463_, v_a_3464_, v_a_3465_, v_a_3466_);
lean_dec(v_a_3466_);
lean_dec_ref(v_a_3465_);
lean_dec(v_a_3464_);
lean_dec_ref(v_a_3463_);
return v_res_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0(lean_object* v_00_u03b1_3469_, lean_object* v_msg_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_){
_start:
{
lean_object* v___x_3476_; 
v___x_3476_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___redArg(v_msg_3470_, v___y_3471_, v___y_3472_, v___y_3473_, v___y_3474_);
return v___x_3476_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0___boxed(lean_object* v_00_u03b1_3477_, lean_object* v_msg_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_){
_start:
{
lean_object* v_res_3484_; 
v_res_3484_ = l_Lean_throwError___at___00Lean_Meta_Match_splitDiteTree_spec__0(v_00_u03b1_3477_, v_msg_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_);
lean_dec(v___y_3482_);
lean_dec_ref(v___y_3481_);
lean_dec(v___y_3480_);
lean_dec_ref(v___y_3479_);
return v_res_3484_;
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
